"""Replay memory, stack and port properties in linked ELF64 files."""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

if __package__:
    from . import pointers, translated
else:
    import pointers
    import translated

ROOT = Path(__file__).resolve().parents[2]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inventory(elf):
    ranges = defaultdict(set)
    symbols = subprocess.check_output(["readelf", "-Ws", elf], text=True)
    for line in symbols.splitlines():
        cols = line.split(maxsplit=7)
        if len(cols) == 8 and cols[3] == "FUNC" and cols[6].isdigit():
            pc, size = int(cols[1], 16), int(cols[2], 0)
            if size:
                ranges[pc, size].add(cols[7])
    if not ranges:
        raise ValueError("no sized function symbols")
    return ranges


def disassemble(elf, *, entries_only=False):
    # Disassembly only selects candidate spans and entry operands. Lean rechecks them.
    insns = {}
    calls, stops = set(), set()
    ports = {}
    jumps = {}
    branches = {}
    with subprocess.Popen(["objdump", "-dw", elf], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            cols = line.split("\t")
            if len(cols) >= 3 and cols[0].endswith(":"):
                addr = int(cols[0][:-1], 16)
                words = cols[2].split()
                if words and words[0].startswith(("call", "ret", "j", "loop")):
                    stops.add(addr)
                    if len(words) > 1 and words[0] in ("call", "callq") and not words[1].startswith("*"):
                        calls.add(addr)
                if entries_only:
                    if words and words[0] in ("push", "sub", "endbr64"):
                        insns[addr] = bytes.fromhex(cols[1]), words
                    continue
                insns[addr] = bytes.fromhex(cols[1])
                if len(words) > 1 and words[0].startswith("j"):
                    targets = jumps if words[0] == "jmp" else branches
                    try:
                        targets[addr] = int(words[1], 16)
                    except ValueError:
                        pass  # Indirect operand.
                if words and words[0] in ("in", "out", "inb", "inw", "inl", "outb", "outw", "outl"):
                    ports[addr] = insns[addr]
        if proc.wait():
            raise ValueError("disassembly failed")
    if entries_only:
        return insns
    return insns, ports, jumps, branches, calls, stops


def propose(elf, ranges, path, *, listing=None):
    insns, ports, jumps, branches, _, _ = listing or disassemble(elf)
    proposals = {}
    whole = {}
    edges = {}
    sources = {}
    entries = {pc for pc, _ in ranges}
    with path.open("w") as out:
        for pc, size in sorted(ranges):
            end = pc + size
            addr = pc
            parts = []
            internal = branched = external = False
            prefix = None
            while addr < end and (part := insns.get(addr)):
                internal |= addr in jumps and pc <= jumps[addr] < end
                conditional = (0x70 <= part[0] <= 0x7f or
                               (len(part) >= 2 and part[0] == 0x0f and 0x80 <= part[1] <= 0x8f))
                if conditional and addr in branches and not pc <= branches[addr] < end:
                    external = True
                    target = branches[addr]
                    edges.setdefault((addr, target), []).append((pc, size))
                parts.append(part)
                addr += len(part)
                # A conditional edge may skip an earlier return or jump.
                branched |= conditional
                if (prefix is None and part[0] in (0xc3, 0xe9, 0xeb)
                        and (addr == end or not branched and addr < end)):
                    prefix = len(parts)
            # Preserve the first-transfer prefix for existing properties.
            # Range bounds always use the entire symbol.
            if external and addr == end:
                print("source", pc, *map(len, parts), file=out)
                sources[pc, size] = parts
            if internal and addr == end:
                print("range", pc, *map(len, parts), file=out)
                whole[pc, size] = parts
            if prefix is not None:
                print(pc, *map(len, parts[:prefix]), file=out)
                proposals[pc, size] = parts[:prefix]
        landings = {}
        for target in sorted({target for _, target in edges}):
            if target in entries and target in insns:
                landings[target] = insns[target]
                print("landing", target, len(insns[target]), file=out)
    # TEST AL, imm8 followed by a short backward JE. Lean recovers both
    # instructions and the mask from the loaded segment.
    gates = {pc: raw[1] for pc, raw in insns.items()
             if len(raw) == 2 and raw[0] == 0xa8 and raw[1]
             and len(branch := insns.get(pc + 2, b"")) == 2
             and branch[0] == 0x74 and 0x80 <= branch[1] <= 0xfc}
    return proposals, whole, ports, gates, edges, sources, landings


def replay_serial(elf, work, candidates, gates, rows):
    """Check reusable fragments, without inferring calls between their sites."""
    outputs = {pc for pc, raw in candidates.items() if raw == b"\xee"}
    report = dict(property="Exact polled byte stream at linked instruction entries",
                  unit="distinct byte OUT via DX, under driver invocation",
                  tiers=dict(Extracted=len(outputs), LocallyCertified=0,
                             ConditionallyMachineVerified=0, ClosedForProperty=0))
    if not outputs or not gates:
        return report
    maps = translated.layout(elf.read_bytes())
    if maps is None:
        return report
    header, loads, _ = maps
    if not (work / "ElfData.olean").exists():
        translated.compile_image(elf, work, header, loads)
    proof = work / "SerialReplay.lean"
    batches = []
    with proof.open("w") as out:
        print("import ElfData\nimport Solver.EndToEnd.SerialTrace\nimport Solver.AxiomGate", file=out)
        print("open Solver.EndToEnd.SerialTrace", file=out)
        for j, (_, va, _, size, _, flags) in enumerate(loads):
            if not flags & 1:
                continue
            inputs = [pc for pc in rows if va <= pc < va + size and candidates[pc] == b"\xec"]
            writes = [pc for pc in rows if va <= pc < va + size and pc in outputs]
            tests = [(pc, mask) for pc, mask in sorted(gates.items()) if va <= pc <= va + size - 4]
            if not inputs or not writes or not tests:
                continue
            name = f"serial{j}"
            checks = ", ".join(f"⟨{pc}, {mask}⟩" for pc, mask in tests)
            print(f"def inputs{j} : List Nat := {inputs}", file=out)
            print(f"def outputs{j} : List Nat := {writes}", file=out)
            print(f"def gates{j} : List Gate := [{checks}]", file=out)
            print(f"theorem {name} : ∀ rx ∈ inputs{j}, ∀ tx ∈ outputs{j}, ∀ g ∈ gates{j}, "
                  f"Receipt binary ⟨{header[0]}, virt⟩ rx tx g :=", file=out)
            print(f"  batch virtParsed virt{j}Valid virt{j}Mem "
                  "(by decide +kernel) (by decide +kernel) (by decide +kernel)", file=out)
            print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                  'throwError "serial replay audit failed"', file=out)
            batches.append(dict(inputs=list(map(hex, inputs)), outputs=list(map(hex, writes)),
                                tests={hex(pc): mask for pc, mask in tests}, theorem=name))
    translated.check_proof(work, proof)
    count = len({pc for batch in batches for pc in batch["outputs"]})
    report["tiers"].update(LocallyCertified=count, ConditionallyMachineVerified=count,
                           ClosedForProperty=count)
    report.update(batches=batches, proof_sha256=digest(proof),
                  image_proof_sha256=digest(work / "ElfData.lean"))
    return report


def replay_ports(elf, work, candidates, gates):
    spans = work / "ports.txt"
    spans.write_text("".join(f"{pc} {len(bs)}\n" for pc, bs in sorted(candidates.items())))
    lines = subprocess.check_output(["lake", "env", "lean", "--run", "solver/isa/Ports.lean",
                                     elf, spans], cwd=ROOT, text=True).splitlines()
    if lines and lines[0] != "layout":
        raise ValueError("invalid port replay header")
    pending = set(candidates)
    rejected = Counter()
    rows = {}
    proof = work / "PortReplay.lean"
    with proof.open("w") as out:
        print("import Solver.Certificate.LinkedPort\nimport Solver.AxiomGate", file=out)
        print("open Solver.Certificate.LinkedPort", file=out)
        for line in lines[1:]:
            pc, *fields = json.loads(line)
            pending.remove(pc)
            if len(fields) == 1:
                rejected[fields[0]] += 1
                continue
            raw, direction, width, port = fields
            if candidates[pc] != bytes(raw):
                raise ValueError("inconsistent port window")
            op = translated.port_instruction(direction, width, "dx" if port is None else port)
            name = f"port{len(rows)}"
            print(f"theorem {name} : Receipt {pc} {raw} {op} := "
                  "replay (by rfl) (by decide +kernel) (by decide +kernel)", file=out)
            print(f"run_cmd unless Klean.constantOk (\u2190 Lean.getEnv) ``{name} do "
                  'throwError "axiom audit failed"', file=out)
            rows[pc] = dict(pc=hex(pc), bytes=bytes(raw).hex(), direction=direction,
                            width=width, port="dx" if port is None else port,
                            theorem=name, residual=[])
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", proof], cwd=ROOT, check=True)
    if pending and lines:
        raise ValueError("incomplete port replay")
    if pending:
        rejected["unsupported_layout"] = len(pending)
    receipts = work / "ports.jsonl"
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows.values()))
    count = len(rows)
    report = dict(property="Scalar port retirement iff the register bank accepts the exact request",
                  unit="distinct disassembled scalar IN or OUT address", layout_checked=bool(lines),
                  receipts_sha256=digest(receipts), proof_sha256=digest(proof),
                  serial=replay_serial(elf, work, candidates, gates, rows),
                  directions=Counter(row["direction"] for row in rows.values()),
                  widths=Counter(row["width"] for row in rows.values()),
                  rejected=rejected,
                  tiers=dict(Extracted=len(candidates), LocallyCertified=count,
                             ConditionallyMachineVerified=count, ClosedForProperty=count))
    return report, rows.values()


def continuation_writes(elf, work, ranges, listing, raw):
    """Count direct CALL sites once, even where function symbols overlap."""
    insns, _, jumps, _, calls, stops = listing
    sites = sorted(calls)
    owners = {}
    for entry, extent in sorted(ranges):
        end = entry + extent
        for k in range(bisect_left(sites, entry), bisect_left(sites, end)):
            site = sites[k]
            if site + len(insns[site]) <= end:
                owners.setdefault(site, []).append((entry, extent))

    loads, header = pointers.load_map(raw, elf)
    _, symbols = pointers.inventory(raw, {})
    missed, proposals = Counter(), {}
    spans = work / "continuation-spans.txt"
    with spans.open("w") as out:
        for site in sites:
            if site not in owners:
                missed["outside_sized_function"] += 1
                continue
            # Pick a containing symbol with the most room for the continuation.
            key = max(owners[site], key=sum)
            parts = [insns[site]]
            addr = site + len(parts[0])
            terminal = False
            while (part := insns.get(addr)) and addr + len(part) <= sum(key):
                parts.append(part)
                if addr in stops:
                    terminal = part == b"\xc3" or addr in jumps
                    break
                addr += len(part)
            if not terminal:
                missed["no_straight_exit"] += 1
                continue
            size = sum(map(len, parts))
            text = pointers.locate(loads, site, size)
            if not text or not text[2] & 1 or key not in symbols:
                missed["unbound"] += 1
                continue
            if raw[text[1]:text[1]+size] != b"".join(parts):
                raise ValueError("call site disagrees with executable load bytes")
            proposals[site] = key, parts, text
            print("resume", site, *map(len, parts), file=out)

    result = subprocess.check_output(["lake", "env", "lean", "--run", "solver/isa/Linked.lean",
                                      elf, spans], cwd=ROOT, text=True)
    proof = work / "ContinuationWrites.lean"
    rows = []
    with proof.open("w") as out:
        print("import Solver.EndToEnd.LinkedWrites", "import Solver.AxiomGate",
              "open Solver.Machine.Image Solver.Binary.Artifact",
              "open Solver.EndToEnd.LinkedWrites", "noncomputable section",
              "set_option maxHeartbeats 0", "set_option maxRecDepth 8192", *header,
              sep="\n", file=out)
        for line in result.splitlines():
            site, (stores, chunks) = json.loads(line)
            key, parts, (segment, off, _) = proposals.pop(site)
            if parts != list(map(bytes, chunks)):
                raise ValueError("inconsistent call continuation proposal")
            entry, extent = key
            pc = site + len(parts[0])
            table, slot = symbols[key]
            name = f"resume{len(rows)}"
            body = f"⟨{table}, {slot}, {pc}, {chunks[1:]}, {stores}, {extent}⟩"
            row = f"⟨{entry}, {site}, {chunks[0]}, {body}⟩"
            checked_theorem(out, name, f"Continuation.Receipt binary image {row}",
                            f"Continuation.replay parsed ok{segment} mem{segment} (by decide +kernel)")
            rows.append(dict(site=hex(site), pc=hex(pc), entry=hex(entry), extent=extent,
                             table=table, symbol=slot, symbols=sorted(ranges[key]), offset=off,
                             call=parts[0].hex(), bytes=b"".join(parts[1:]).hex(),
                             widths=list(map(len, parts[1:])), stores=stores, steps=len(parts)-1,
                             theorem=name, residual=[]))
    missed["no_checked_store_plan"] = len(proposals)
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", proof],
                   cwd=ROOT, check=True)
    return receipt_report(
        proof, work / "continuation-writes.jsonl", rows, len(sites),
        property="Saved return PC and data write footprints from live resumption "
                 "through RET or direct JMP", unit="distinct direct CALL site",
        ranges=len({(r["entry"], r["extent"]) for r in rows}), missed=missed)


def replay_allocated(elf, work, ranges, insns, raw):
    """Propose entry operands from disassembly. Lean rechecks the entire byte lift.

    `raw` is the image read before inventory and disassembly; it must not change."""
    loads, header = pointers.load_map(raw, elf)
    _, symbols = pointers.inventory(raw, {})
    groups = defaultdict(list)
    missed = Counter()
    for (pc, extent), names in sorted(ranges.items()):
        addr = pc
        chunks, saves = [], []
        landing = insns.get(pc, (None, []))[1] == ["endbr64"]
        if landing:
            chunks.append(insns[pc][0])
            addr += len(chunks[-1])
        while addr in insns:
            part, words = insns[addr]
            if len(words) != 2 or words[0] != "push" or words[1] == "%rsp" or not re.fullmatch(
                    r"%r(?:[abcd]x|[sb]p|[sd]i|[89]|1[0-5])", words[1]):
                break
            saves.append(words[1][1:])
            chunks.append(part)
            addr += len(part)
        part, words = insns.get(addr, (None, []))
        if not saves or len(words) != 2 or words[0] != "sub":
            continue
        match = re.fullmatch(r"\$(0x[0-9a-f]+|[0-9]+),%rsp", words[1])
        if not match or not 0 < (amount := int(match[1], 0)) < 2**31:
            continue
        chunks.append(part)
        data = b"".join(chunks)
        text = pointers.locate(loads, pc, len(data))
        if len(data) > extent or (pc, extent) not in symbols:
            missed["symbol_extent"] += 1
            continue
        if not text or not text[2] & 1:
            missed["no_executable_window"] += 1
            continue
        segment, off, _ = text
        if raw[off:off + len(data)] != data:
            raise ValueError("entry disassembly disagrees with executable bytes")
        table, slot = symbols[pc, extent]
        groups[segment].append(dict(pc=hex(pc), extent=extent, symbols=sorted(names),
                                    table=table, symbol=slot, offset=off, bytes=data.hex(),
                                    widths=list(map(len, chunks)), landing=landing, registers=saves,
                                    reserved=amount, written=8 * len(saves), residual=[]))

    def claim(row):
        widths = row["widths"][int(row["landing"]):-1]
        regs = ", ".join(f"(.{reg}, {w})" for reg, w in zip(row["registers"], widths, strict=True))
        return (f"⟨{row['table']}, {row['symbol']}, {row['pc']}, {row['extent']}, "
                f"{pointers.body(row)}, {str(row['landing']).lower()}, [{regs}], "
                f"{row['reserved']}, {row['widths'][-1]}⟩")

    lines = ["import Solver.EndToEnd.LinkedWrites", "import Solver.AxiomGate",
             "open Solver.Machine.Image Solver.Binary.Artifact Solver.EndToEnd.LinkedAllocation",
             "noncomputable section", "set_option maxHeartbeats 0", "set_option maxRecDepth 8192",
             *header]
    rows = []
    for seg, group in sorted(groups.items()):
        for start in range(0, len(group), 32):
            chunk = group[start:start+32]
            name = f"allocated{len(rows)}"
            lines.extend([f"def {name}Rows : List Row := [{', '.join(map(claim, chunk))}]",
                          f"theorem {name} : ∀ r ∈ {name}Rows, Receipt binary image r :=",
                          f"  batch parsed ok{seg} mem{seg} (by decide +kernel)",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                          'throwError "allocation audit failed"'])
            rows.extend(dict(r, theorem=name) for r in chunk)
    proof = work / "Allocated.lean"
    code = "\n".join(lines) + "\n"
    proof.write_text(code)
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", proof],
                   cwd=ROOT, check=True, stdout=sys.stderr)
    if proof.read_text() != code or elf.read_bytes() != raw:
        raise ValueError("allocation replay input changed")
    receipts = work / "allocated.jsonl"
    receipts.write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in rows))
    missed["no_allocation_prefix"] = len(ranges) - len(rows) - sum(missed.values())
    return dict(open_ranges=missed, property="Register recovery after entry saves and immediate stack reservation",
                unit="entry prefix of distinct nonempty STT_FUNC range",
                receipts_sha256=digest(receipts), proof_sha256=digest(proof),
                tiers=dict(Extracted=len(ranges), LocallyCertified=len(rows),
                           ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows)))


def checked_theorem(out, name, claim, proof):
    print(f"theorem {name} : {claim} := {proof}", file=out)
    print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
          'throwError "axiom audit failed"', file=out)


def closed_tiers(total, count):
    return dict(Extracted=total, LocallyCertified=count,
                ConditionallyMachineVerified=count, ClosedForProperty=count)


def receipt_report(proof, ledger, rows, total, **details):
    ledger.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    return dict(receipts_sha256=digest(ledger), proof_sha256=digest(proof),
                tiers=closed_tiers(total, len(rows)), **details)


def replay(elf, work, *, ports_only=False, saves_only=False, continuations=False):
    elf, work = elf.resolve(), work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    raw = elf.read_bytes()
    original = sha256(raw).hexdigest()
    ranges = {} if ports_only else inventory(elf)
    if continuations:
        resumed = continuation_writes(elf, work, ranges, disassemble(elf), raw)
        report = dict(elf_sha256=original, continuation_writes=resumed)
        if elf.read_bytes() != raw:
            raise ValueError("ELF changed during continuation replay")
        (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
        return report
    spans = work / "spans.txt"
    if saves_only:
        entries = disassemble(elf, entries_only=True)
        report = dict(elf_sha256=original,
                      allocated=replay_allocated(elf, work, ranges, entries, raw))
        (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
        return report
    listing = disassemble(elf)
    resumed = None if ports_only else continuation_writes(elf, work, ranges, listing, raw)
    proposals, whole, ports, gates, edges, sources, landings = propose(
        elf, ranges, spans, listing=listing)
    del listing
    if ports_only:
        port_report, exchanges = replay_ports(elf, work, ports, gates)
        _, port_report["translated"], _ = translated.replay(
            elf, work, ranges, [], digest, exchanges, len(ports))
        report = dict(elf_sha256=original, ports=port_report)
        report["ports"]["trace"] = translated.port_trace(elf, work, report["ports"], digest)
        if digest(elf) != original:
            raise ValueError("ELF changed during port replay")
        (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
        return report
    pending = len(ranges) - len(proposals)
    result = subprocess.check_output(["lake", "env", "lean", "--run", "solver/isa/Linked.lean",
                                      elf, spans], cwd=ROOT, text=True)
    # Ranges sharing an address can share a checked prefix. Rows arrive in span order.
    checked = defaultdict(list)
    for (pc, size), parts in sorted(proposals.items()):
        checked[pc, sum(map(len, parts))].append(size)
    rows = []
    writes = {}
    ranked = {}
    checked_sources, checked_landings, exclusions = {}, {}, {}
    counts = Counter()
    proof = work / "LinkedReplay.lean"
    with proof.open("w") as out:
        print("import Solver.EndToEnd.LinkedInterleave\n"
              "import Solver.AxiomGate", file=out)
        print("open Solver.EndToEnd", file=out)
        for line in result.splitlines():
            pc, (kind, (detail, chunks)) = json.loads(line)
            parts = list(map(bytes, chunks))
            raw = b"".join(parts)
            if kind == "exclusion":
                key = pc, detail
                if sources[key] != parts or key in exclusions:
                    raise ValueError("inconsistent conditional graph")
                # A shorter first-transfer prefix has its own receipt.
                if key not in proposals or proposals[key] == parts:
                    exclusions[key] = chunks
                continue
            if kind == "source":
                if sources.pop((pc, detail)) != parts:
                    raise ValueError("inconsistent branch source")
                checked_sources[pc, detail] = chunks
                continue
            if kind == "landing":
                if [landings.pop(pc)] != parts:
                    raise ValueError("inconsistent first instruction")
                checked_landings[pc] = chunks[0]
                continue
            if kind == "range":
                key = pc, len(raw)
                if whole.pop(key) != parts or key in ranked:
                    raise ValueError("inconsistent range proposal")
                ranked[key] = detail, chunks
                continue
            key = pc, checked[pc, len(raw)].pop(0)
            if kind == "writes":
                if proposals[key] != parts or key in writes:
                    raise ValueError("inconsistent store proposal")
                writes[key] = detail, chunks
                continue
            linear, bounded = kind, detail
            if proposals.pop(key) != parts:
                raise ValueError("disassembly disagrees with executable load bytes")
            name = f"block{len(rows)}"
            module = "LinkedBlock" if linear else "LinkedGraph"
            checked_theorem(out, name, f"{module}.Receipt {pc} {list(raw)} {chunks}",
                            f"{module}.replay (by decide +kernel) (by decide +kernel)")
            extra = {}
            if bounded:
                bound = f"{name}_bound"
                checked_theorem(out, bound, f"{module}.Bounded {pc} {chunks}",
                                f"{name}.bounded" + ("" if linear else " (by decide +kernel)"))
                extra.update(bound_theorem=bound, steps=len(parts))
            if linear:
                selected = f"{name}_selected"
                checked_theorem(out, selected, f"LinkedBlock.SelectedBounded {pc} {chunks}",
                                f"{name}.selectedBounded")
                extra.update(selected_theorem=selected, selected_steps=len(parts))
            end = "return" if parts[-1] == b"\xc3" else "direct_jump"
            payload = len(parts) - 1 - int(parts[0] == bytes.fromhex("f30f1efa"))
            if not linear:
                end = "conditional_graph"
            counts[end] += 1
            if payload:
                counts[end + "_with_body"] += 1
            if len(raw) < key[1]:
                # Symbol-bound replays need the whole extent.
                extra["extent"] = key[1]
                counts["prefix_of_symbol"] += 1
            rows.append(dict(pc=hex(pc), size=len(raw), symbols=sorted(ranges[key]),
                             widths=list(map(len, parts)), bytes=raw.hex(), exit=end,
                             theorem=name, residual=[], **extra))
    conditional, external = replay_exits(
        elf, work, ranges, edges, checked_sources, checked_landings, exclusions)
    write_report = replay_symbols(elf, work, ranges, writes, bounds=False)
    range_report = replay_symbols(elf, work, ranges, ranked, bounds=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", proof], cwd=ROOT, check=True)
    port_report, exchanges = replay_ports(elf, work, ports, gates)
    instruction_fetch, port_report["translated"], interleaved = translated.replay(
        elf, work, ranges, rows, digest, exchanges, len(ports))
    if digest(elf) != original:
        raise ValueError("ELF changed during replay")
    report = receipt_report(
        proof, work / "linked.jsonl", rows, len(ranges), elf_sha256=original,
        translated=instruction_fetch, writes=write_report, interleaved=interleaved,
        range_bound=range_report, conditional_targets=conditional, conditional_write_exclusion=external,
        continuation_writes=resumed,
        property="Sequential memory preservation through first return or direct jump",
        unit="distinct nonempty STT_FUNC range", exits=counts,
        open_ranges=dict(no_complete_proposal=pending, rejected=len(proposals)))
    port_report["trace"] = translated.port_trace(elf, work, port_report, digest)
    if digest(elf) != original:
        raise ValueError("ELF changed during trace replay")
    report["pointers"] = pointers.replay(elf, work, ranges, rows, original)
    report["ports"] = port_report
    for key, field, prop in (
        ("step_bound", "steps", "At most the recorded instruction count, without interference"),
        ("selected_step_bound", "selected_steps",
         "At most the recorded count of selected CPU steps under interference"),
    ):
        steps = [row[field] for row in rows if field in row]
        report[key] = dict(property=prop, largest=max(steps, default=0),
                           tiers=closed_tiers(len(ranges), len(steps)))
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def replay_exits(elf, work, ranges, edges, sources, landings, exclusions):
    """Count each taken edge once, retaining alias names on both ranges."""
    raw = elf.read_bytes()
    loads, header = pointers.load_map(raw, elf)
    _, symbols = pointers.inventory(raw, {})
    entries = defaultdict(list)
    for key in ranges:
        entries[key[0]].append(key)

    def entry(key):
        table, slot = symbols[key]
        return f"⟨{table}, {slot}, {key[0]}, {key[1]}⟩"

    branches = {}
    for source, chunks in sources.items():
        addr = source[0]
        for chunk in chunks:
            branches[source, addr] = chunk
            addr += len(chunk)
    groups, missed = defaultdict(list), Counter()
    for (pc, target), origins in sorted(edges.items()):
        if len(origins) != 1 or len(entries[target]) > 1:
            missed["ambiguous_extent"] += 1
            continue
        source = origins[0]
        if not entries[target]:
            missed["no_entry"] += 1
            continue
        dest = entries[target][0]
        if source not in sources:
            missed["unchecked_source"] += 1
            continue
        first = landings.get(target)
        if not first or len(first) > dest[1]:
            missed["no_complete_instruction"] += 1
            continue
        src = pointers.locate(loads, *source)
        dst = pointers.locate(loads, target, len(first))
        if (not src or not src[2] & 1 or not dst or not dst[2] & 1
                or source not in symbols or dest not in symbols):
            missed["unbound_range"] += 1
            continue
        branch = branches[source, pc]
        groups[source, src[0], dst[0]].append((pc, branch, dest, first))

    proof = work / "ConditionalTargets.lean"
    rows, graphs = [], []
    with proof.open("w") as out:
        print("import Solver.EndToEnd.LinkedRange", "import Solver.AxiomGate",
              "open Solver.Machine.Image Solver.Binary.Artifact Solver.EndToEnd.LinkedExit",
              "noncomputable section", "set_option maxHeartbeats 0",
              "set_option maxRecDepth 32768", *header, sep="\n", file=out)
        for j, ((source, src, dst), exits) in enumerate(groups.items()):
            name = f"conditional{j}"
            vals = []
            for k, (pc, branch, dest, first) in enumerate(exits):
                vals.append(f"⟨⟨{pc}, {branch}⟩, {entry(dest)}, {first}⟩")
                # The decoder has checked this address modulo the 64-bit RIP.
                delta = (dest[0] - pc - len(branch)) % (1 << 64)
                rows.append(dict(pc=hex(pc), branch=bytes(branch).hex(), source=hex(source[0]),
                                 extent=source[1], symbols=sorted(ranges[source]),
                                 target=hex(dest[0]), target_extent=dest[1],
                                 target_symbol=symbols[dest], target_symbols=sorted(ranges[dest]),
                                 first=bytes(first).hex(),
                                 displacement=delta if delta < 1 << 63 else delta - (1 << 64),
                                 theorem=name, index=k, residual=[]))
            print(f"def body{j} : Solver.Binary.Control.Body := {sources[source]}",
                  f"def exits{j} : List Exit := [{', '.join(vals)}]",
                  f"theorem {name} : ∀ x ∈ exits{j}, Receipt binary image ⟨x, {entry(source)}, body{j}⟩ :=",
                  f"  batch parsed ok{src} mem{src} ok{dst} mem{dst} "
                  "(by decide +kernel) (by decide +kernel) (by decide +kernel)",
                  f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                  'throwError "conditional exit audit failed"', sep="\n", file=out)
        for key, chunks in exclusions.items():
            text = pointers.locate(loads, *key)
            if not text or not text[2] & 1 or key not in symbols:
                continue
            segment, off, _ = text
            pc, size = key
            name = f"exclusion{len(graphs)}"
            print(f"theorem {name} : Exclusion binary image {entry(key)} {chunks} :=",
                  f"  exclusion parsed ok{segment} mem{segment} (by decide +kernel)",
                  f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                  'throwError "conditional graph audit failed"', sep="\n", file=out)
            graphs.append(dict(pc=hex(pc), size=size, symbols=sorted(ranges[key]),
                               source_symbol=symbols[key], offset=off, widths=list(map(len, chunks)),
                               bytes=raw[off:off+size].hex(), theorem=name, residual=[]))
    subprocess.run(["lake", "env", "lean", "-j2", "-s65536", "-DwarningAsError=true", proof],
                   cwd=ROOT, check=True)
    targets = receipt_report(
        proof, work / "conditional-targets.jsonl", rows, len(edges),
        property="Taken conditional RIP and first decoded instruction at an executable entry",
        unit="distinct external conditional edge (branch address, target address)",
        targets=len({r["target"] for r in rows}), missed=missed,
        negative=sum(r["displacement"] < 0 for r in rows),
        positive=sum(r["displacement"] > 0 for r in rows))
    return targets, receipt_report(
        proof, work / "conditional-write-exclusion.jsonl", graphs,
        len({key for origins in edges.values() for key in origins}),
        property="Sequential memory preservation through RET, direct JMP or taken external Jcc",
        unit="distinct STT_FUNC range with an external conditional edge")


def replay_symbols(elf, work, ranges, candidates, *, bounds):
    """Bind symbol claims to their executable mapping and symbol-table entry."""
    if bounds:
        module, stem, label = "LinkedRange", "RangeBounds", "rangeBound"
        prop = "Sequential step bound through internal direct jumps to RET or external JMP"
    else:
        module, stem, label = "LinkedWrites", "Writes", "writes"
        prop = "Sequential data write footprints through return or direct jump"
    raw = elf.read_bytes()
    loads, header = pointers.load_map(raw, elf)
    _, symbols = pointers.inventory(raw, {})
    proof = work / f"{stem}.lean"
    rows = []
    with proof.open("w") as out:
        namespace = module.removesuffix("Bound")
        print(f"import Solver.EndToEnd.{module}\nimport Solver.AxiomGate",
              f"open Solver.Machine.Image Solver.Binary.Artifact Solver.EndToEnd.{namespace}",
              "noncomputable section", "set_option maxHeartbeats 0",
              "set_option maxRecDepth 8192", *header, sep="\n", file=out)
        for key, (values, chunks) in candidates.items():
            pc, extent = key
            size = sum(map(len, chunks))
            text = pointers.locate(loads, pc, size)
            if not text or not text[2] & 1 or key not in symbols:
                continue
            segment, off, _ = text
            table, slot = symbols[key]
            name = f"{label}{len(rows)}"
            if bounds:
                claim = values[0]
                details = dict(ranks=values, steps=claim)
            else:
                claim = extent
                details = dict(stores=values)
                if size < extent:
                    details["extent"] = extent
            row = f"⟨{table}, {slot}, {pc}, {chunks}, {values}, {claim}⟩"
            evidence = f"parsed ok{segment} mem{segment} (by decide +kernel)"
            checked_theorem(out, name, f"Receipt binary image {row}", f"replay {evidence}")
            if not bounds:
                count = f"{name}_count"
                checked_theorem(out, count, f"Bounded image {row}",
                                f"bounded {evidence} (by decide +kernel)")
                details.update(count_theorem=count, steps=len(chunks))
            rows.append(dict(pc=hex(pc), size=size, symbols=sorted(ranges[key]),
                             table=table, symbol=slot, offset=off, widths=list(map(len, chunks)),
                             bytes=raw[off:off+size].hex(), theorem=name, residual=[], **details))
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", proof],
                   cwd=ROOT, check=True)
    ledger = work / ("range-bounds.jsonl" if bounds else "writes.jsonl")
    report = receipt_report(proof, ledger, rows, len(ranges), property=prop,
                            unit="distinct nonempty STT_FUNC range")
    if bounds:
        report["unit"] += " containing an internal direct jump"
        report["largest"] = max((r["steps"] for r in rows), default=0)
    else:
        report["store_widths"] = Counter(w for r in rows for w in r["stores"])
        report["step_count"] = dict(
            property="Every selected execution of at most the recorded instruction count is "
                     "determined by the entry state",
            largest=max((r["steps"] for r in rows), default=0),
            tiers=dict(report["tiers"]))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--continuation-writes", action="store_true",
                      help="replay writes at direct call continuations")
    mode.add_argument("--saves", action="store_true", help="replay entry saves through stack allocation")
    mode.add_argument("--ports", action="store_true", help="only replay port and polling traces")
    args = parser.parse_args()
    print(json.dumps(replay(args.elf, args.work_dir, ports_only=args.ports,
                            saves_only=args.saves, continuations=args.continuation_writes)))
