"""Replay inline reads, barriers and memory updates at instruction entry in a linked ELF."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import groupby
from multiprocessing.pool import ThreadPool
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "solver/isa"))
import discharge
import linked
import linked_array
import translated
import instructions
import ssa
from extract import lean_site


def read_family(site):
    """Register allocation is recovered from the linked instruction in Lean."""
    if (not site["triple"].startswith("x86_64-") or site["callbr"] or site["successors"]
            or not site["result"]):
        return None
    cc = ["dirflag", "fpsr", "flags"]
    tail = ",~{dirflag},~{fpsr},~{flags}"
    args = site["operands"]
    text = site["text"]
    if re.fullmatch(r"[ \t]*btq[ \t]+\$2,[ \t]*\$1[ \t]*", text):
        if (site["flags"] == ["sideeffect"] and site["signature"] == "i8"
                and site["constraints"] == "={@ccc},*m,Ir,~{memory}" + tail
                and site["clobbers"] == ["memory", *cc] and len(args) == 2
                and args[0].startswith("ptr ") and args[1].startswith("i64 ")):
            return "bt", "q"
        return None
    if site["flags"] or site["clobbers"] != cc:
        return None
    ty = site["signature"]
    if text == "lea 0(%rip), $0" and not args and ty == "i64" and site["constraints"] == "=r" + tail:
        return "lea", "q"
    match = re.fullmatch(r"(bsr|bsf|tzcnt|lzcnt|popcnt)([wlq]?) \$1,(\$0|\$\{0:q\})", text)
    if not match or not args:
        return None
    op, suffix, dst = match.groups()
    width = suffix or {"i16": "w", "i32": "l", "i64": "q"}.get(ty)
    if not width or not args[0].startswith(f"i{discharge.SIZES[width]} "):
        return None
    narrow = width == "q" and ty == "i32"
    if (ty != f"i{discharge.SIZES[width]}" and not narrow) or dst != ("${0:q}" if narrow else "$0"):
        return None
    if len(args) == 1 and not narrow and site["constraints"] == "=r,r" + tail:
        return op, width
    if (suffix and len(args) == 2 and args[1].startswith(ty + " ")
            and site["constraints"] == "=r,r,0" + tail):
        return op, width


def write_family(site):
    """Only a tied byte location with a constant mask, or a named segment store."""
    if (not site["triple"].startswith("x86_64-") or site["callbr"] or site["successors"]
            or site["signature"] != "void" or site["result"] is not None):
        return None
    args = site["operands"]
    cc = ["dirflag", "fpsr", "flags"]
    tail = ",~{dirflag},~{fpsr},~{flags}"
    if m := re.fullmatch(r"movq \$1, %(fs|gs):\$0", site["text"]):
        if (site["flags"] in ([], ["sideeffect"]) and site["clobbers"] == cc
                and site["constraints"] == "=*m,re" + tail and len(args) == 2
                and re.fullmatch(r"i64 %[\w.$-]+", args[1])
                and (obj := re.fullmatch(r"ptr nonnull elementtype\(i64\) @([\w.$]+)", args[0]))):
            return discharge.SegmentFamily("store", "q", m[1], obj[1])
        return None
    m = re.fullmatch(r"lock (or|and)b \$\{1:b\},\$0", site["text"])
    if not m or site["kind"] != "x86LockRmw" or site["flags"] != ["sideeffect"]:
        return None
    if m[1] == "or":
        cc.insert(0, "memory")
        tail = ",~{memory}" + tail
    if (site["constraints"] == "=*m,iq,*m" + tail and site["clobbers"] == cc
            and len(args) == 3 and args[0] == args[2]
            and re.fullmatch(r"ptr (?:nonnull )?elementtype\(i8\) %[\w.$-]+", args[0])
            and re.fullmatch(r"i32 -?[0-9]+", args[1])):
        mask = int(args[1][4:])
        if -(1 << 31) <= mask < 1 << 31 and args[1] == f"i32 {mask}":
            return "lock_" + m[1], mask


def atomic_family(site):
    """Group tied SSA addresses by operation and machine width, never by IR order."""
    args = site["operands"]
    if (not site["triple"].startswith("x86_64-") or site["flags"] != ["sideeffect"]
            or site["callbr"] or site["successors"] or not args):
        return None
    text = site["text"]
    m = re.fullmatch(r"lock (inc|dec|cmpxchg|xadd)([lq]) (.+)", text)
    bit = re.fullmatch(r"lock  (bts|btr)q  \$2, \$0", text)
    if not m and not bit:
        return None
    op, width = m.groups()[:2] if m else (bit[1], "q")
    ty = "i" + str(discharge.SIZES[width])
    if not re.fullmatch(r"ptr (?:nonnull )?elementtype\(" + ty + r"\) %[-\w.$]+", args[0]):
        return None
    if bit:
        if (len(args) != 3 or args[2] != args[0] or not re.fullmatch(r"i64 (0|[1-9]\d*)", args[1])
                or int(args[1][4:]) >= 64):
            return None
        return "lock_" + op, width, int(args[1][4:])
    tied = 3 if op == "cmpxchg" and m[3] == "$2, $1" else 2 if op in ("xadd", "cmpxchg") else 1
    if (len(args) != {"inc": 2, "dec": 2, "xadd": 3, "cmpxchg": 4}[op]
            or args[tied] != args[0]):
        return None
    return "lock_" + op, width


def candidates(work):
    """Group by machine operands within one unambiguous source definition."""
    extract = json.loads((work / "extract.json").read_text())
    units = defaultdict(list)
    for key in extract["function_hashes"]:
        name, source = key.split("@", 1)
        units[unquote(name)].append(source)
    groups = defaultdict(list)
    with (work / "sites.jsonl").open() as raw, (work / "asm-index.jsonl").open() as index:
        for line, mapped in zip(raw, index, strict=True):
            site, row = json.loads(line), json.loads(mapped)
            if any(row[k] != site[k] for k in ("source", "function", "block", "index")):
                raise ValueError("assembly identity mismatch")
            name = site["function"]
            family = (discharge.BARRIER if ssa.linked_barrier(site) else
                      discharge.segment_family(site) or read_family(site) or write_family(site)
                      or atomic_family(site))
            if family and units[name] == [site["source"]] and instructions.direct(site, row):
                groups[name, family].append((site, row["site_sha256"]))
    for key, group in groups.items():
        # Reject inconsistent extraction and mixed contracts. Block order
        # and SSA numbering have no relationship to linked address order.
        sites = [s for s, _ in group]
        if len({(s["block"], s["index"]) for s in sites}) != len(group):
            continue
        results = [s["result"] for s in sites if s["result"]]
        if len(set(results)) != len(results):
            continue
        # A register or pointer input may have a different SSA name at
        # each occurrence. The theorem covers every key at every PC.
        allocated = isinstance(key[1], tuple) or getattr(key[1], "op", None) == "store"
        # Each atomic allocation checks every complete contract in the group.
        if isinstance(key[1], tuple) and key[1][0].startswith("lock_") and key[1][1] in ("l", "q"):
            yield key, group
            continue
        if all(s == dict(sites[0], block=s["block"], index=s["index"], result=s["result"],
                         operands=s["operands"] if allocated else sites[0]["operands"])
               for s in sites):
            yield key, group


def registers():
    for names in ("al ax eax rax", "bl bx ebx rbx", "cl cx ecx rcx", "dl dx edx rdx",
                  "sil si esi rsi", "dil di edi rdi", "bpl bp ebp rbp"):
        for suffix, name in zip("bwlq", names.split()):
            yield name, (suffix, names.split()[-1])
    for i in range(8, 16):
        for suffix, extension in zip("bwlq", ("b", "w", "d", "")):
            yield f"r{i}{extension}", (suffix, f"r{i}")


def instructions_by_operand(path):
    """Disassembly proposes allocations. Lean reconstructs the full instruction."""
    regs = dict(registers())
    hits = defaultdict(list)
    pattern = re.compile(r"(mov|inc[wlq]|dec[wlq])\s+%(fs|gs):(-?0x[0-9a-f]+)(\(%rip\))?(?:,%(\w+))?")
    mask = re.compile(r"lock (or|and)b\s+\$(0x[0-9a-f]+),(-?0x[0-9a-f]+)?"
                      r"\(%(\w+)(?:,%(\w+),([1248]))?\)")
    atomic = re.compile(r"lock (?:(inc|dec)([lq])\s+|(xadd|cmpxchg)\s+%(\w+),|"
                        r"(bts|btr)q\s+\$(0x[0-9a-f]+),)(?:-?0x[0-9a-f]+)?"
                        r"\(%(\w+)(?:,%(\w+),[1248])?\)")
    store = re.compile(r"mov\s+%(\w+),%(fs|gs):(-?0x[0-9a-f]+)(\(%rip\))?")
    scan = re.compile(r"(bsr|bsf|tzcnt|lzcnt|popcnt)\s+%(\w+),%(\w+)")
    bt = re.compile(r"bt\s+%(\w+),[^%]*\(.*\)")
    lea = re.compile(r"lea\s+0x0\(%rip\),%(\w+)")
    with subprocess.Popen(["objdump", "-dw", path], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            parts = line.split("\t")
            if len(parts) < 3 or not parts[0].endswith(":"):
                continue
            text = parts[2].partition("#")[0].strip()
            if m := atomic.fullmatch(text):
                unary, width, exchange, src, bit, imm, base, index = m.groups()
                if base == "rip":
                    continue
                if exchange:
                    if src not in regs or (exchange == "xadd" and regs[src][1] in (base, index)):
                        continue
                    key = ("lock_" + exchange, regs[src][0])
                elif bit:
                    key = ("lock_" + bit, "q", int(imm, 16))
                else:
                    key = ("lock_" + unary, width)
                hits[key].append((int(parts[0][:-1], 16), list(bytes.fromhex(parts[1]))))
                continue
            if m := mask.fullmatch(text):
                op, imm, disp, base, index, scale = m.groups()
                if base in regs and (index is None or index in regs):
                    ea = dict(base=base, index_reg=index, scale=int(scale or 1),
                              disp=int(disp or "0", 16) % (1 << 64))
                    hits["lock_" + op, int(imm, 16)].append(
                        (int(parts[0][:-1], 16), list(bytes.fromhex(parts[1])), ea))
                continue
            if m := store.fullmatch(text):
                src, seg, disp, relative = m.groups()
                if src in regs and regs[src][0] == "q":
                    pc, raw = int(parts[0][:-1], 16), list(bytes.fromhex(parts[1]))
                    addr = (int(disp, 16) + (pc + len(raw) if relative else 0)) % (1 << 64)
                    hits["store", "q", seg, addr].append((pc, raw, src, bool(relative)))
                continue
            if m := scan.fullmatch(text):
                op, src, dst = m.groups()
                if src in regs and dst in regs and regs[src][0] == regs[dst][0]:
                    hits[op, regs[dst][0]].append((int(parts[0][:-1], 16), list(bytes.fromhex(parts[1]))))
                continue
            if (m := bt.fullmatch(text)) or (m := lea.fullmatch(text)):
                if m[1] in regs and regs[m[1]][0] == "q":
                    hits[text.split()[0], "q"].append((int(parts[0][:-1], 16), list(bytes.fromhex(parts[1]))))
                continue
            match = pattern.fullmatch(text)
            if not match:
                continue
            op, seg, disp, relative, dst = match.groups()
            if op == "mov":
                if dst not in regs:
                    continue
                suffix, dst = regs[dst]
            else:
                op, suffix = op[:-1], op[-1]
            pc, raw = int(parts[0][:-1], 16), list(bytes.fromhex(parts[1]))
            addr = (int(disp, 16) + (pc + len(raw) if relative else 0)) % (1 << 64)
            hits[op, suffix, seg, addr].append((pc, raw, dst, bool(relative)))
        if proc.wait():
            raise ValueError("disassembly failed")
    return hits


def proposals(elf, selected):
    wanted = {name: 2 for name, _ in selected}
    wanted.update({family.symbol: 1 for _, family in selected if isinstance(family, discharge.SegmentFamily)})
    symbols = linked_array.symbols(elf, wanted, strict=False)
    hits = instructions_by_operand(elf.path)
    for (name, family), group in selected.items():
        fn = symbols.get(name)
        if not fn:
            continue
        if family == discharge.BARRIER:
            # All zero-width cuts may coincide, including with real instructions.
            for site, digest in group:
                yield dict(site_sha256=digest, pc=fn["addr"], function=fn, instruction="barrier",
                           width=0, bytes=[], multiplicity=len(group), block=site["block"],
                           index=site["index"]), [s for s, _ in group]
            continue
        if isinstance(family, tuple) and family[0] in ("lock_or", "lock_and"):
            op, mask = family
            pool = hits[op, mask % 256]
            matches = [(pc, raw, ea) for pc, raw, ea in pool
                       if fn["addr"] <= pc and pc + len(raw) <= fn["addr"] + fn["size"]]
            if len(matches) == len(group) and len({pc for pc, _, _ in matches}) == len(group):
                for (pc, raw, ea), (site, digest) in zip(matches, group, strict=True):
                    yield dict(site_sha256=digest, pc=pc, function=fn, instruction=op,
                               width=8, bytes=raw, multiplicity=len(group), mask=mask, **ea,
                               block=site["block"], index=site["index"]), [s for s, _ in group]
            continue
        if isinstance(family, tuple):
            start = fn["addr"]
            matches = [(pc, raw) for pc, raw in hits[family]
                       if start <= pc and pc + len(raw) <= start + fn["size"]]
            if len(matches) == len(group) and len({pc for pc, _ in matches}) == len(group):
                for (pc, raw), (site, digest) in zip(matches, group, strict=True):
                    yield dict(site_sha256=digest, pc=pc, function=fn, instruction=family[0],
                               width=discharge.SIZES[family[1]], bytes=raw, multiplicity=len(group),
                               block=site["block"], index=site["index"]), [s for s, _ in group]
            continue
        obj = symbols.get(family.symbol)
        bits = discharge.SIZES[family.suffix]
        if not obj or obj["size"] * 8 != bits:
            continue
        start = fn["addr"]
        pool = hits[family.op, family.suffix, family.segment, obj["addr"]]
        matches = [(pc, raw, dst, rel) for pc, raw, dst, rel in pool
                   if start <= pc and pc + len(raw) <= start + fn["size"]]
        if len(matches) != len(group) or len({m[0] for m in matches}) != len(matches):
            continue
        if "${1:a}" in group[0][0]["text"] and any(m[3] for m in matches):
            continue
        # Zip only chooses a receipt ordering. Each theorem covers all keys.
        keys = [s for s, _ in group]
        for (pc, raw, dst, rel), (site, digest) in zip(matches, group, strict=True):
            yield dict(site_sha256=digest, pc=pc, function=fn, operand=obj, segment=family.segment,
                       instruction=family.op, width=bits, register=dst, relative=rel, bytes=raw,
                       multiplicity=len(keys), block=site["block"], index=site["index"]), keys


def key_literal(site):
    fields = lean_site({k: v for k, v in site.items() if k not in ("source", "function")})
    return f"⟨{json.dumps(site['source'])}, {json.dumps(site['function'])}, {fields}⟩"


def literal(row, keys):
    if "mask" in row:
        idx = "some ." + row["index_reg"] if row["index_reg"] else "none"
        return (f"⟨{keys}, {linked_array.literal(row['function'])}, ⟨{row['pc']}, {row['bytes']}⟩, "
                f".{row['base']}, {idx}, .s{row['scale']}, {row['disp']}, "
                f"{str(row['instruction'] == 'lock_or').lower()}, {row['mask']}⟩")
    if "operand" not in row:
        return f"⟨{keys}, {linked_array.literal(row['function'])}, ⟨{row['pc']}, {row['bytes']}⟩⟩"
    family = "." + row["instruction"]
    if row["register"]:
        family += " ." + row["register"]
    size = {8: "b", 16: "w", 32: "d", 64: "q"}[row["width"]]
    return (f"⟨{keys}, {linked_array.literal(row['function'])}, {linked_array.literal(row['operand'])}, "
            f"{json.dumps(row['operand']['name'])}, .{row['segment']}, .{size}, {family}, "
            f"{str(row['relative']).lower()}, ⟨{row['pc']}, {row['bytes']}⟩⟩")


def replay(work, binary):
    elf = linked_array.Elf(binary)
    if elf.kind != 2:
        raise ValueError("expected an x86-64 executable")
    layout = translated.layout(elf.data)
    if layout is None:
        raise ValueError("unsupported ELF load map")
    header, segments, _ = layout
    proposed = list(proposals(elf, dict(candidates(work))))
    counts = Counter(row["pc"] for row, _ in proposed if row["bytes"])
    image = translated.compile_image(binary, work, header, segments)
    rows, closed, proofs = [], set(), []
    # Keep all keys for one family together. Address uniqueness is global,
    # including across proof files. Avoid retaining the full environment in Lean.
    groups = []
    size = 0

    def emit():
        suffix = str(len(proofs)) if proofs else ""
        proof = work / f"InlineReplay{suffix}.lean"
        emit_groups(proof, groups, header, segments, counts, rows, closed)
        proofs.append(proof)

    for sites, group in groupby(proposed, key=lambda pair: pair[1]):
        if size >= 512:
            emit()
            groups.clear()
            size = 0
        groups.append((sites, list(group)))
        size += len(sites)
    emit()
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(work), env.get("LEAN_PATH"))))

    def check(path):
        subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "-M3200", path],
                       cwd=ROOT, env=env, check=True)

    with ThreadPool(min(2, len(proofs))) as pool:
        pool.map(check, proofs, chunksize=1)
    digests = [linked.digest(p) for p in proofs]
    if len(closed) != len(rows) or binary.read_bytes() != elf.data:
        raise ValueError("duplicate site or changed executable")
    receipts = work / "inline-linked.jsonl"
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    return dict(elf_sha256=sha256(elf.data).hexdigest(), image_sha256=linked.digest(image),
                replay_sha256=digests[0] if len(digests) == 1 else sha256("".join(digests).encode()).hexdigest(),
                proof_files=digests, receipts_sha256=linked.digest(receipts),
                by_instruction=Counter(row["instruction"] for row in rows), sites=len(rows)), closed


def emit_groups(proof, groups, header, segments, counts, rows, closed):
    first = len(rows)
    with proof.open("w") as out:
        print("import ElfData\nimport Solver.EndToEnd.AsmReadOnly\nimport Solver.AxiomGate",
              "open Solver.EndToEnd.LinkedInline", "set_option maxHeartbeats 4000000",
              "set_option maxRecDepth 8192", sep="\n", file=out)
        batches = defaultdict(list)
        for sites, items in groups:
            barrier = items[0][0]["instruction"] == "barrier"
            mapped = [(row, translated.executable(segments, row["pc"],
                       row["function"]["size"] if barrier else len(row["bytes"]))) for row, _ in items]
            if any(j is None or (not barrier and counts[row["pc"]] != 1) for row, j in mapped):
                continue
            name = f"sites{len(rows)}"
            print(f"def {name} : List EnvSpec.Asm.Key := [",
                  ",\n".join(map(key_literal, sites)), "]", sep="\n", file=out)
            for n, ((row, j), site) in enumerate(zip(mapped, sites, strict=True)):
                if not barrier or n == 0:
                    slot = len(rows)
                    ns = ("Solver.EndToEnd.LinkedBarrier." if barrier else
                          "Solver.EndToEnd.LinkedMask." if "mask" in row else
                          "Solver.EndToEnd.LinkedAtomic." if row["instruction"].startswith("lock_") else
                          "" if "operand" in row else "Solver.EndToEnd.LinkedReadTemplate.")
                    print(f"def binding{slot} : {ns}Binding := {literal(row, name)}", file=out)
                    batches[j, ns].append(slot)
                row["proof"] = proof.name
                row["binding"] = f"binding{slot}"
                rows.append(row)
                closed.add(json.dumps(site, sort_keys=True))
        theorems = {}
        for (j, ns), slots in batches.items():
            for offset in range(0, len(slots), 8):
                batch = slots[offset:offset+8]
                name = f"batch{batch[0]}"
                members = ", ".join(f"binding{i}" for i in batch)
                print(f"def {name} : List {ns}Binding := [{members}]",
                      f"theorem {name}Ok : ∀ x ∈ {name}, {ns}Closed binary ⟨{header[0]}, virt⟩ x :=",
                      f"  {ns}replayAll virtParsed virt{j}Valid virt{j}Mem (by decide +kernel)",
                      f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name}Ok do "
                      'throwError "inline audit failed"', sep="\n", file=out)
                for i in batch:
                    theorems[f"binding{i}"] = name + "Ok"
        for row in rows[first:]:
            row["theorem"] = theorems[row["binding"]]


def scalar_family(site):
    """Canonical operands only. Metadata directives have no instruction bytes."""
    if (not site["triple"].startswith("x86_64-") or site["callbr"] or site["successors"]
            or not site["result"] or site["kind"] != "unknown"):
        return None
    cc = ["dirflag", "fpsr", "flags"]
    tail = ",~{dirflag},~{fpsr},~{flags}"
    text = discharge.asm_text(site)
    args, ty, form = site["operands"], site["signature"], site["constraints"]
    name = r"%[-\w.$]+"
    if text == "test $3, $3\n\trepe cmpsb":
        if (site["flags"] == ["sideeffect"] and site["clobbers"] == ["memory", *cc]
                and form == "={@ccnz},={di},={si},={cx},1,2,3,~{memory}" + tail
                and ty == "{ i8, ptr, ptr, i64 }" and len(args) == 3
                and all(re.fullmatch(t + " " + name, v) for t, v in zip(("ptr", "ptr", "i64"), args))):
            return "compare", [("testq %rcx, %rcx", ".testCount")]
        return None
    if site["flags"] or site["clobbers"] != cc:
        return None
    if (ty in ("i32", "i64") and form == "=r,0" + tail and len(args) == 1
            and re.fullmatch(ty + " " + name, args[0])):
        # A leading zero is octal to the assembler; keep it residual.
        m = re.fullmatch(r'(shrl|and) \$\$(0x[0-9a-f]+|[1-9][0-9]*),\s*\$\{0:k\}\n1:\n'
                         r'\.pushsection runtime_(shift|mask)_\w+,"a"\n\t'
                         r'\.long 1b - ([14]) - \.\n\.popsection', text)
        if m:
            value = int(m[2], 16 if m[2].startswith("0x") else 10)
            if m[1] == "shrl" and m.groups()[2:] == ("shift", "1") and 1 < value < 32:
                return "shift", [(f"shrl ${value}, %eax", f".shr .rax {value}")]
            if m[1] == "and" and m.groups()[2:] == ("mask", "4") and 128 <= value < 2**31:
                return "mask", [(f"andl ${value}, %eax", f".mask .rax {value}")]
    if ty != "i64" or not args or not re.fullmatch("i64 " + name, args[-1]):
        return None
    # ADD, a sequence of ADCs, then fold the final carry into the sum.
    lines = text.split("\n\t")
    n = len(lines) - 1
    regs = ["rdi", "rsi", "rcx", "rdx", "rbx"]
    if not 1 <= n <= len(regs) or lines[-1] != "adcq $$0,$0":
        return None
    if (form == "=r" + ",*m" * n + ",0" + tail and len(args) == n + 1
            and all(re.fullmatch(r"ptr (?:readonly )?elementtype\(i64\) " + name, v) for v in args[:-1])):
        sources = [(f"${i+1}", regs[i], 0) for i in range(n)]
    elif (form == "=r,r,*m,0" + tail and len(args) == 3 and re.fullmatch("ptr " + name, args[0])
          and args[1] == f"ptr elementtype([{8*n} x i8]) {args[0][4:]}"):
        sources = [(f"{i}*8($1)", regs[0], i*8) for i in range(n)]
    else:
        return None
    parts = []
    for i, (token, reg, disp) in enumerate(sources):
        op = "adcq" if i else "addq"
        if lines[i] != f"{op} {token},$0":
            return None
        parts.append((f"{op} {disp or ''}(%{reg}), %rax",
                      f".sum {str(bool(i)).lower()} .rax (.mem {{ base := some .{reg}, disp := {disp} }})"))
    return "carry", [*parts, ("adcq $0, %rax", ".sum true .rax (.imm 0)")]


def check_scalar(work, cases):
    """Check exact canonical bytes and sequential effects before issuing local credit."""
    proof = work / "ScalarReplay.lean"
    with proof.open("w") as out:
        print("import Solver.Isa.ScalarTemplate\nimport Solver.Binary.Decode\nimport Solver.AxiomGate",
              "open Solver.Isa.ScalarTemplate Solver.Binary Klean.Isa.IsaDischarge X86", sep="\n", file=out)
        for (family, parts), name in cases.items():
            code, raw = [], []
            for asm, op in parts:
                data = discharge.encode(discharge.Case("x86_64", asm), "llvm-mc")
                raw.append(list(data))
                code.append(f"({op}, {len(data)})")
            decoded, claims, terms = f"({name}.map instr)", [], []
            if family == "compare":
                # The receipt's one declaration covers the repeat as well as TEST.
                raw.append(list(discharge.encode(
                    discharge.Case("x86_64", "rep cmpsb %es:(%rdi), (%rsi)"), "llvm-mc")))
                decoded = f"({name}.map instr ++ [repeatCmp])"
                claims = ["x86 [repeatCmp] compareByte",
                          "(∀ s : Cpu, s.stopped = false → ∃ n,\n"
                          f"    let t := run ({name}.map instr ++ List.replicate n repeatCmp) s\n"
                          "    t.rip = s.rip + 5 ∧ t.stopped = false ∧ t.mem = s.mem)"]
                terms = ["compare_checked", "compare_finishes"]
            statement = " ∧\n  ".join([
                f"({raw} : List (List UInt8)).map decode = {decoded}.map (some ∘ Insn.user)",
                f"x86 ({name}.map instr) (result {name})", *claims])
            proofs = ", ".join(["by decide +kernel", "checked _ (by decide +kernel)", *terms])
            print(f"def {name} : Code := [{', '.join(code)}]",
                  f"theorem {name}Ok : {statement} :=",
                  f"  ⟨{proofs}⟩",
                  f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name}Ok do "
                  'throwError "scalar proof failed"', sep="\n", file=out)
    translated.check_proof(work, proof)
    return linked.digest(proof)


# First matching responsibility. Check exception records before their
# payloads and indirect transfers before ordinary control flow.
RESPONSIBILITIES = (
    ("exception-fixup", r"__ex_table"),
    ("indirect-transfer", r"\b(?:call|ljmp|lcall)\w*\s+\*"),
    ("stack-switch", r"movq\s+\S+,\s*%rsp"),
    ("alternative-exchange", r"\bxchg[lq]\b"),
    ("string-transfer", r"\b(?:movs[bwlq]|stos[bwlq]|cmps[bwlq])\b"),
    ("cache-tlb", r"\b(?:wbinvd|clflush\w*|prefetch\w*|invpcid|movnti)\b"),
    ("interrupt-flags", r"\b(?:cli|sti|pushfq?|popfq?|iretq?|int3)\b"),
    ("control-msr", r"\b(?:rdmsr|wrmsr|cpuid|xsetbv)\b|%cr\d"),
    ("io-port", r"\b(?:in|out)s?[bwl]\b"),
    ("segment-descriptor", r"%(?:fs|gs|ds|es|ss|cs)\b|\b(?:verw|lar|lsl|l[ig]dtl|ltr|lldt|sldt)\b"),
    ("fp-vector-state", r"\b(?:fn\w+|fxsaveq?|ldmxcsr|xrstor\w*)\b|0xc4, 0xe2, 0x78, 0x49"),
    ("power-wait", r"\b(?:monitorx?|mwaitx?|pause)\b|0x66, 0x0f, 0xae, 0xf1"),
    ("call-branch", r"\b(?:callq?|jmp|jz|je)\b"),
    ("text-layout", r"^\.p2align\b"),
    ("runtime-immediate", r"\.pushsection runtime_"),
    ("integer-arithmetic", r"\b(?:mull|divl|addq|adcq|btsl)\b"),
    ("register-transfer", r"^(?:mov|lea)\s"),
    ("operand-tie", r"^$"),
    ("crypto-instruction", r"0xf3,0x0f,0xa6,0xd0"),
)


def responsibility(site):
    text = discharge.asm_text(site).strip().lower()
    return next((label for label, pattern in RESPONSIBILITIES if re.search(pattern, text)),
                "unclassified")


def refine_local(work, assembly, units):
    """Refine the checked sweep in memory. Keep the input mapping intact."""
    cases, proved, residual = {}, [], []
    after = set()
    with (work / "sites.jsonl").open() as raw, (work / "asm-index.jsonl").open() as index:
        for line, mapped in zip(raw, index, strict=True):
            site, row = json.loads(line), json.loads(mapped)
            fn = site["source"], site["function"]
            later = fn in after
            if site["callbr"]:
                after.add(fn)
            if row["category"] != discharge.TCB:
                continue
            key = json.dumps(site, sort_keys=True, separators=(",", ":")).encode()
            if sha256(key).hexdigest() != row["site_sha256"]:
                raise ValueError("local contract changed since extraction")
            scope = units[site["source"]]
            if case := scalar_family(site):
                family, parts = case
                name = cases.setdefault((family, tuple(parts)), f"localCode{len(cases)}")
                proved.append((row, scope, later, family, name))
            else:
                label = responsibility(site)
                scope.setdefault("responsibilities", Counter())[label] += 1
                residual.append(dict(row, responsibility=label))
    if len(residual) + len(proved) != assembly["counts"][discharge.TCB]:
        raise ValueError("inconsistent local inventory")
    if cases:
        assembly["scalar_replay_sha256"] = check_scalar(work, cases)
    receipts = []
    for row, scope, later, family, name in proved:
        categories = [assembly["counts"], scope["assembly"]]
        debts = [assembly["primary_debt"], scope["debt"]]
        if row["compiler_barrier"]:
            categories.append(scope["clobbers"])
        if later:
            categories.extend([assembly["after_first_callbr_counts"], scope["later"]])
            debts.extend([assembly["callbr_partition"]["after_first_debt"], scope["later_debt"]])
        else:
            categories.append(assembly["through_first_callbr_counts"])
        for counts in categories:
            counts[discharge.TCB] -= 1
            counts["x86lean"] += 1
        for debt in debts:
            debt[row["debt"]] -= 1
        part = "after_first" if later else "through_first"
        assembly["callbr_partition"][part]["LocallyCertified"] += 1
        assembly["tiers"]["LocallyCertified"] += 1
        receipts.append(dict(site_sha256=row["site_sha256"], family=family, theorem=name + "Ok"))
    assembly["scalar_receipts"] = receipts
    if (assembly["counts"][discharge.TCB] != len(residual)
            or assembly["primary_debt"].total() != len(residual)
            or assembly["tiers"]["LocallyCertified"] + len(residual) != assembly["sites"]):
        raise ValueError("local certificates and remaining contracts do not partition the inputs")
    assembly["responsibilities"] = Counter(row["responsibility"] for row in residual)
    (work / "inline-residual.jsonl").write_text("".join(json.dumps(row) + "\n" for row in residual))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    import sweep

    work, binary = args.work.resolve(), args.binary.resolve()
    groups, units = sweep.partition((binary.parent / "source").resolve(), binary.parent,
                                    ROOT / "usecases/linux/packs/sweep.toml")
    extract = json.loads((work / "extract.json").read_text())
    asm = json.loads((work / "asm.json").read_text())
    assembly = sweep.ledger(work, extract, asm, units, None, binary)
    refine_local(work, assembly, units)
    report = dict(assembly=assembly, scopes=sweep.scoped_tiers(groups, extract))
    for name, group in groups.items():
        taxonomy = group.get("responsibilities", Counter())
        if taxonomy.total() != group["assembly"][discharge.TCB]:
            raise ValueError(f"inconsistent residual inventory in {name}")
        report["scopes"][name]["responsibilities"] = taxonomy
    sweep.check_partitions(report)
    sweep.check_locked(report, extract)
    (work / "inline-summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(assembly["tiers"]))
