"""Bind a guarded SSA counter pair to an x86-64 ELF entry and its fast return."""
import argparse
from collections import Counter, deque
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import summary
from barrier import is_barrier
from resource_tx import boolean_branches, names_global, template_names

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import linked_array
import translated


def quiet(ins):
    if "site" in ins:
        s = ins["site"]
        return (is_barrier(ins) or
                (re.fullmatch(r"mov[lq] %gs:(?:\$1|\$\{1:a\}), \$0", s["text"])
                 and s["constraints"].startswith(("=r,*m,", "=r,i,")) and not s["flags"]))
    if ins["op"] == "call":
        return ins["callee"] == "llvm.assume" or (ins["callee"] or "").startswith(
            ("llvm.lifetime.", "llvm.expect."))
    return ins["op"] not in ("atomicrmw", "cmpxchg", "invoke", "callbr", "extram")


# Normalize branch polarity before matching walks. LLVM may invert a
# conditional branch and swap its successors during block placement.
CONDITIONS = {"eq": "je", "ne": "jne", "sgt": "jg", "sle": "jle", "slt": "jl", "sge": "jge",
              "ult": "jb", "uge": "jae", "ugt": "ja", "ule": "jbe"}
INVERSE = {"je": "jne", "jg": "jle", "jl": "jge", "jb": "jae", "ja": "jbe", "js": "jns"}
INVERSE.update({v: k for k, v in INVERSE.items()})


def update(ins, obj):
    """Normalize unit immediates only. The pack supplies the action kinds."""
    s = ins["site"]
    op = s["text"]
    if op in ("incq %gs:$0", "decq %gs:$0"):
        up = op.startswith("inc")
    elif op in ("addq $$1, %gs:$0", "subq $$1, %gs:$0"):
        up = op.startswith("add")
    else:
        return
    expected = ("=*m,*m,~{dirflag},~{fpsr},~{flags}" if up else
                "=*m,={@cce},*m,~{memory},~{dirflag},~{fpsr},~{flags}")
    if (s["constraints"] == expected and s["signature"] == ("void" if up else "i8")
            and s["flags"] == ([] if up else ["sideeffect"])
            and s["operands"] == [f"ptr nonnull elementtype(i64) @{obj}"] * 2):
        return "inc" if up else "dec"


def guarded(body, down):
    if (len(body) < 5 or body[-5] is not down
            or [i["op"] for i in body[-4:]] != ["icmp", "call", "trunc", "cbr"]):
        return False
    test, assume, trunc, branch = body[-4:]
    return (down["result"] and test["pred"] == "ult" and test["ty"] == "i8"
            and test["lhs"] == down["result"] and test["rhs"] == "2"
            and assume["callee"] == "llvm.assume" and assume["args"] == [test["result"]]
            and trunc["from"] == "i8" and trunc["to"] == "i1" and trunc["v"] == down["result"]
            and branch["cond"] == trunc["result"] and branch["t"] != branch["f"])


def unclassified_access(ins, obj):
    """Only the two exact update templates can write the observed global."""
    if "site" in ins:
        site = ins["site"]
        if quiet(ins) or update(ins, obj):
            return False
        return template_names(site, [obj]) or any(names_global(arg, obj) for arg in site["operands"])
    return ins["op"] != "load" and any(names_global(text, obj) for text in strings(ins))


def strings(value):
    """The string fields of an instruction. The repr of their container
    re-escapes backslashes, which hides an escaped global name."""
    if isinstance(value, str):
        yield value
    elif isinstance(value, (dict, list, tuple)):
        for item in value.values() if isinstance(value, dict) else value:
            yield from strings(item)


def branch_arms(defs, cond, jump):
    """Propose CFG arms from the taken condition, including inverted jumps."""
    cmp = defs.get(cond)
    if not cmp or cmp["op"] != "icmp" or not (cc := CONDITIONS.get(cmp["pred"])):
        # Assembly flag outputs need not materialize as TEST.
        return ("t", "f")
    if cmp["ty"] == "i1" and defs.get(cmp["lhs"], {}).get("op") in (
            "and", "or", "select", "trunc", "xor"):
        # A computed Boolean can be compared to one or to zero. Prefer
        # the direct polarity, then try the other with the same event.
        return ("f", "t") if jump == INVERSE[cc] else ("t", "f")
    conditions = {cc}
    if cc == "jg" and cmp["rhs"] == "-1":
        conditions.add("jns")
    if cc == "jl" and cmp["rhs"] == "0":
        conditions.add("js")
    # A comparison with the adjacent immediate can use an inclusive jump.
    inclusive = {"jb": "jbe", "ja": "jae", "jl": "jle", "jg": "jge"}
    if cmp["rhs"].isdigit() and cc in inclusive:
        conditions.add(inclusive[cc])
    if cmp["rhs"] == "0" and cc in ("je", "jne"):
        conditions.update(("jae", "jns") if cc == "je" else ("jb", "js"))
    if jump in conditions:
        return ("t",)
    if INVERSE[jump] in conditions:
        return ("f",)
    return ()


def condition_key(defs, cond):
    """Normalize a synthetic per-block test to the SSA value it tests."""
    test = defs.get(cond)
    if (isinstance(cond, tuple) and cond[:1] == ("nonzero",) and test
            and test.get("op") == "icmp" and test.get("pred") == "ne"
            and test.get("rhs") == "0" and test.get("lhs") == cond[1]):
        return cond[1]
    return cond


def literal_arm(cond):
    """Arm forced by a literal i1 condition: "t", "f", none for symbolic,
    or "impossible" for undef and poison."""
    if cond in ("true", "1"):
        return "t"
    if cond in ("false", "0"):
        return "f"
    if cond in ("undef", "poison"):
        return "impossible"
    return None


def assign(facts, cond, value):
    """Record one branch outcome, or reject a conflicting repeated test."""
    if (cond, not value) in facts:
        return None
    return facts | {(cond, value)}


def reachable_keys(blocks, defs):
    """Normalized branch conditions testable from each block index."""
    keys, succs = {}, {}
    for i, (label, body) in enumerate(blocks):
        term = body[-1]
        keys[i] = {condition_key(defs, term["cond"])} if term["op"] == "cbr" else set()
        succs[i] = {t.lstrip("%") for t in
                    [term[k] for k in ("target", "t", "f", "default") if k in term]
                    + [l for _, l in term.get("cases", [])]}
    index = {"%" + label: i for i, (label, _) in enumerate(blocks)}
    live = {i: set(ks) for i, ks in keys.items()}
    changed = True
    while changed:
        changed = False
        for i in live:
            grown = live[i] | {k for s in succs[i] if s in index and index[s] in live
                               for k in live[index[s]]}
            if grown != live[i]:
                live[i], changed = grown, True
    return live


def route(fn, row, obj, key, events, stores, spills=0, profile=None):
    """Match a lowered switch or flag-producing operation on the original CFG.

    Search the product of block and caller event position. Data predicates
    are proposal evidence only. Lean checks the original Flow invariant,
    the exact action projection and the concrete branch outcomes separately.
    """
    if [e for e in events if e in ("inc", "dec")] != ["inc", "dec"]:
        return
    blocks = fn["blocks"]
    labels = {"%" + label: i for i, (label, _) in enumerate(blocks)}
    defs = {i["result"]: i for _, body in blocks for i in body if i.get("result")}
    live = reachable_keys(blocks, defs)
    queue = deque([(row["proof"][0]["entry"], 0, [], None, 0, 0, frozenset())])
    seen = set()
    dequeued = 0
    while queue:
        b, pos, path, split, writes, copies, facts = queue.popleft()
        dequeued += 1
        facts = frozenset((c, v) for c, v in facts if c in live[b])
        state = b, pos, writes, copies, split is not None, facts
        if state in seen or b in path:
            continue
        seen.add(state)
        path = [*path, b]
        body = blocks[b][1]
        actions = []
        for ins in body:
            op = ins["op"]
            if "site" in ins and (event := update(ins, obj)):
                if event == "inc":
                    actions.extend(["ban:" + key, "acq:" + key])
                else:
                    actions.append("rel:" + key)
                    if not guarded(body, ins):
                        break
                    split = len(path)
            elif unclassified_access(ins, obj):
                break
            elif op == "store":
                writes += 1
                continue
            elif quiet(ins):
                continue
            elif "site" in ins:
                text = ins["site"]["text"].strip()
                if re.fullmatch(r"(?:lock +)?(?:xadd|cmpxchg|xchg|inc|dec|add|sub|or|and|xor|mov)[blwq] [^;\\]+", text):
                    writes += 1
                    continue
                if re.fullmatch(r"(?:btq|tzcnt|bsrq) [^;\\]+|cmp \$1,\$2; sbb \$0,\$0", text):
                    continue
                break
            elif op == "call" and (callee := ins["callee"]):
                if callee.startswith(("llvm.memset.", "llvm.memcpy.")) and ins["args"][2].isdigit():
                    copies += int(ins["args"][2])
                    continue
                if callee.startswith(("llvm.umin.", "llvm.smin.", "llvm.umax.", "llvm.smax.")):
                    continue
                event = ("call", callee)
            else:
                break
            if pos == len(events) or events[pos] != event:
                break
            pos += 1
        else:
            if actions != [act for j, act in row["flow_actions"] if j == b]:
                continue
            term = body[-1]

            def push(label, end, nf=None):
                queue.append((labels[label], end, path, split, writes, copies,
                              facts if nf is None else nf))

            if term["op"] == "ret":
                if split and pos == len(events) and writes <= stores <= writes + copies + spills:
                    if profile is not None:
                        profile.update(states=len(seen), dequeued=dequeued)
                    return path[:split], path[split:]
            elif term["op"] == "br":
                push(term["target"], pos)
            elif split == len(path):
                cond = condition_key(defs, term["cond"])
                lit = literal_arm(cond)
                if lit == "t" or lit == "impossible":
                    continue
                nf = None if lit == "f" else assign(facts, cond, False)
                if nf is not None:
                    push(term["f"], pos, nf)
            elif term["op"] == "switch":
                # A switch can lower to a sequence of conditional jumps.
                for end in range(pos, min(len(events), pos + len(term["cases"]) + 1)):
                    if events[end] not in INVERSE:
                        break
                    for label in [term["default"], *(dst for _, dst in term["cases"])]:
                        push(label, end + 1)
            elif term["op"] == "cbr" and pos < len(events) and events[pos] in INVERSE:
                cond = condition_key(defs, term["cond"])
                lit = literal_arm(cond)
                if lit != "impossible":
                    arms = (lit,) if lit is not None else branch_arms(
                        defs, term["cond"], events[pos])
                    for arm in arms:
                        nf = facts if lit is not None else assign(
                            facts, cond, arm == "t")
                        if nf is not None:
                            push(term[arm], pos + 1, nf)
    if profile is not None:
        profile.update(states=len(seen), dequeued=dequeued)


def pair(fn, row, rules):
    if row["status"] != "candidate" or row["proof"][2:] != [[], []]:
        return
    keys = {action[4:] for _, action in row["flow_actions"] if action.startswith("acq:")}
    objects = {sel[1] for _, body in fn["blocks"] for ins in body if "site" in ins
               and len(sel := summary.extract.asm_selector(ins["site"])) == 3
               and sel[:2] in rules and update(ins, sel[1]) == "inc"}
    if len(keys) == len(objects) == 1:
        return objects.pop(), keys.pop(), fn


def candidates(ir, rules, profile=None):
    names, proposed = Counter(), []
    active = singles = 0
    for path in sorted(ir.rglob("*.ll")):
        text = path.read_text()
        rows = list(summary.summarize(text, rules))
        names.update(row["name"] for row in rows)
        local = [r for r in rows if r["status"] == "candidate" and r["flow_actions"]]
        active += len(local)
        singles += sum(len(r["flow_actions"]) == 3 for r in local)
        if not local:
            continue
        for fn, row in zip(summary.extract.iter_functions(text), rows, strict=True):
            if match := pair(fn, row, rules):
                proposed.append((row, match))
    unique = [(r, m) for r, m in proposed if names[r["name"]] == 1]
    if profile is not None:
        profile.update(active=active, three_actions=singles, paired=len(proposed),
                       unique_ssa=len(unique))
    return sum(names.values()), unique


def prefix(elf, loads, name, obj):
    try:
        syms = linked_array.symbols(elf, {name: 2, obj: 1})
    except ValueError:
        return
    fn, counter = syms[name], syms[obj]
    pc = fn["addr"]
    j = translated.executable(loads, pc, 23)
    if j is None or fn["size"] < 23 or counter["size"] != 8:
        return
    start, base, *_ = loads[j]
    offset = start + pc - base
    raw = elf.data[offset:offset + 23]
    if (raw[:8] != bytes.fromhex("f30f1efa6548ff05") or raw[12:16] != bytes.fromhex("6548ff0d")
            or raw[20:21] != b"\x74" or raw[22:] != b"\xc3"):
        return
    # Propose both displacements from the named object. Lean checks the
    # decoded operands independently against that symbol and the loaded bytes.
    inc, dec = ((counter["addr"] - pc - n) % (1 << 64) for n in (12, 20))
    jump = int.from_bytes(raw[21:22], "little", signed=True) % (1 << 64)
    chunks = [list(raw[a:b]) for a, b in ((0, 4), (4, 12), (12, 20), (20, 22), (22, 23))]
    return fn, counter, chunks, j, inc, dec, jump


def instructions(elf):
    """Only the kernel decoder gives these proposed boundaries meaning."""
    table = {}
    with subprocess.Popen(["objdump", "-dw", elf], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            fields = line.split("\t")
            if len(fields) >= 3 and fields[0].endswith(":") and fields[2].strip():
                table[int(fields[0][:-1], 16)] = (bytes.fromhex(fields[1]), fields[2].split())
        if proc.wait():
            raise ValueError("disassembly failed")
    return table


def counter_op(raw, pc, slot):
    """Propose a unit write to the selected RIP-relative quadword."""
    prefix = raw[:4].hex()
    if not (prefix in ("6548ff05", "6548ff0d") or
            (prefix in ("65488305", "6548832d", "65488105", "6548812d")
             and int.from_bytes(raw[8:], "little") == 1)):
        return
    disp = int.from_bytes(raw[4:8], "little", signed=True)
    if (pc + len(raw) + disp) % (1 << 64) == slot:
        return "inc" if raw[3] == 5 else "dec"


def match_trace(table, fn, symbols, pcs, slot, spills=None):
    """Extract caller events. Require exact entry, target and return boundaries."""
    cuts, events, callees, stack = [], [], [], []
    stores = 0
    owner = fn
    for i, pc in enumerate(pcs):
        if not owner["addr"] <= pc < owner["addr"] + owner["size"]:
            return
        raw, words = table[pc]
        op = words[0]
        if op == "call":
            if words[1].startswith("*") or i + 1 == len(pcs):
                return
            callee = symbols.get(int(words[1], 16))
            if not callee or pcs[i + 1] != callee["addr"]:
                return
            if not stack:
                events.append(("call", callee["name"]))
            stack.append(owner)
            owner = callee
            callees.append(callee)
        elif op == "ret":
            if stack:
                owner = stack.pop()
            elif i != len(pcs) - 1:
                return
        elif stack:
            continue
        elif len(cuts) == 2 and i == cuts[-1] + 1:
            if op not in ("je", "jne") or (pcs[i + 1] == pc + len(raw)) != (op == "je"):
                return
        elif event := counter_op(raw, pc, slot):
            cuts.append(i)
            events.append(event)
        elif op.startswith("j") and op != "jmp":
            if op not in INVERSE:
                return
            events.append(INVERSE[op] if pcs[i + 1] == pc + len(raw) else op)
        elif op in ("lock", "xchg", "cmpxchg", "xadd"):
            stores += 1
        elif re.fullmatch(r"(mov|inc|dec|add|sub|or|and|xor|neg|not)[bwlq]?", op):
            # AT&T destination, ignoring commas within a scaled index.
            dst = re.split(r",(?![^()]*\))", words[1])[-1]
            if not dst.startswith("%") or ":" in dst:
                stores += 1
                if spills is not None and op.startswith("mov") and dst.endswith("(%rsp)"):
                    spills.append(pc)
    if len(cuts) == 2 and not stack and cuts[1] + 2 < len(pcs):
        return cuts, events, stores, callees


def plan_literal(table, pcs, cuts, callees):
    a, b = cuts
    rows = [f"⟨{pc}, {list(table[pc][0])}⟩" for pc in pcs]

    def group(items):
        return "[" + ", ".join(items) + "]"

    return (f"⟨{group(rows[:a])}, {rows[a]}, {group(rows[a+1:b])}, {rows[b]}, "
            f"{rows[b+1]}, {group(rows[b+2:-1])}, {rows[-1]}, "
            f"{group(list(map(linked_array.literal, callees)))}⟩")


WITNESS = """
open LinkedCounter.Fast X86
def sample (pc slot arg : Val) (words : List (Val × Val)) : LinkedCounter.Arch :=
  let mem := words.foldl (fun m w => m.writeSize .q w.1 w.2) Mem.empty
  let data := mem.writeSize .q slot 1
  ⟨{ rip := pc, regs := { rsp := 65536, rdi := arg, rsi := arg }, mem := data },
    .kernel, fun _ => 0, fun _ => 0, 0, false, []⟩
"""


def samples(table, pcs):
    """Search for entry examples only. Replay checks every chosen word."""
    mask = (1 << 64) - 1
    values = {1, mask}
    offsets = {0}
    roots, globals_, indexed = set(), set(), set()
    for pc in pcs:
        raw, words = table[pc]
        text = " ".join(words).split("#")[0]
        for value in re.findall(r"\$(-?0x[\da-f]+)", text):
            imm = int(value, 16)
            values.update({imm & mask, -imm & mask})
            if words[0].startswith("mov") and imm and (imm & mask) > 0xffffffff:
                roots.add(imm & mask)
        for value, base in re.findall(r"(-?0x[\da-f]+)\(([^)]*)\)", text):
            off = int(value, 16)
            if base == "%rip":
                if "%gs:" not in text:
                    globals_.add((pc + len(raw) + off) & mask)
            else:
                offsets.add(off & mask)
                if words[0].startswith("add") and base.startswith(","):
                    indexed.add(off & mask)
    yield 0, []
    for v in sorted(values - {0}):
        yield v, []
        if v not in (1, mask):
            continue
        for off in sorted(offsets | globals_):
            yield 0, [(off, v)]
    for root in sorted(roots):
        # Supply a cancelling table entry for an indexed address sum.
        for off in sorted(indexed):
            yield 0, [(off, -root & mask)]
        # Try an empty circular list or one non-null node with a live field.
        yield 0, [(addr, 1) for addr in sorted(globals_)] + [(root, root)]
        for off in sorted(offsets):
            yield 0, [(root, 8), ((8 + off) & mask, 1)]


EXPLORE = """
open Solver.Binary
def explore (code : Std.HashMap Nat (List UInt8)) (x : Cpu) : Option (List Nat) := do
  let mut c := x
  let mut seen := []
  let mut stack : List Val := []
  for _ in [:code.size] do
    let pc := c.rip.toNat
    guard (!c.stopped && !seen.contains pc)
    let some (.user op) := decode (← code[pc]?) | none
    seen := pc :: seen
    match op.op with
    | .call (.rel _) => stack := (c.rip + BitVec.ofNat 64 op.len) :: stack
    | .ret =>
      match stack with
      | [] => return seen.reverse
      | dest :: rest =>
        guard (c.readMem .q (c.regs.get .rsp) == dest)
        stack := rest
    | .repstrop .. | .call .. | .jmp (.indirect _) => return ← none
    | _ => pure ()
    c := X86.step op c
  none

abbrev Seed := Nat × List (Nat × Nat)
def parseRow [Lean.FromJson α] (line : String) : IO α := do
  IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)

#eval show IO Unit from do
  let some file ← IO.getEnv "COUNTER_INPUT" | throw (IO.userError "missing input")
  let mut code : Std.HashMap Nat (List UInt8) := {}
  for line in (← IO.FS.lines file) do
    if line.startsWith "@" then
      let (pc, slot, seeds) ← parseRow (α := Nat × Nat × List Seed) (line.drop 1).toString
      let mut found := []
      for (arg, words) in seeds do
        let x := sample (BitVec.ofNat 64 pc) (BitVec.ofNat 64 slot) (BitVec.ofNat 64 arg)
          (words.map fun (a,b) => (BitVec.ofNat 64 a, BitVec.ofNat 64 b))
        if let some path := explore code x.isa then
          unless found.contains path do
            found := path :: found
            IO.println (Lean.toJson (pc, arg, words, path)).compress
    else
      let (pc, bytes) ← parseRow (α := Nat × List Nat) line
      code := code.insert pc (bytes.map Nat.toUInt8)
"""


def traces(elf, image, rows, work, profile, examples=samples):
    """Use the ISA interpreter to discover sparse paths before kernel replay."""
    table = instructions(elf)
    wanted = {row["name"]: 2 for row, _ in rows}
    wanted.update({obj: 1 for _, (obj, _, _) in rows})
    for _, words in table.values():
        if words[0] == "call" and len(words) > 2 and words[2].startswith("<"):
            wanted.setdefault(words[2][1:-1], 2)
    symbols = linked_array.symbols(image, wanted, strict=False)
    by_addr = {sym["addr"]: sym for sym in symbols.values() if wanted[sym["name"]] == 2}
    cases, needed = {}, set()
    for row, (obj, key, source) in rows:
        fn, slot = symbols.get(row["name"]), symbols.get(obj)
        if not fn or not slot or slot["size"] != 8:
            continue
        start = fn["addr"]
        pcs = [p for p in range(start, start + fn["size"]) if p in table]
        needed.update(pcs)
        cases[start] = row, key, source, fn, slot, pcs
    # Expand direct calls in rounds. This only supplies bytes to the
    # search. symbolWalk and run still check each call and return.
    frontier = needed.copy()
    for _ in range(3):
        extra = set()
        for pc in frontier:
            words = table[pc][1]
            if words[0] == "call" and not words[1].startswith("*"):
                target = int(words[1], 16)
                if target not in needed and target not in extra and (callee := by_addr.get(target)):
                    extra.update(p for p in range(target, target + callee["size"]) if p in table)
        frontier = extra - needed
        needed.update(frontier)
    profile["linked"] = len(cases)
    probe = work / "Explore.lean"
    probe.write_text("import Solver.EndToEnd.LinkedCounter\nimport Lean\nopen Solver.EndToEnd\n"
                     + WITNESS + EXPLORE)
    inputs = work / "inputs.jsonl"
    with inputs.open("w") as out:
        for pc in sorted(needed):
            if pc in table:
                print(json.dumps([pc, list(table[pc][0])]), file=out)
        for pc, (_, _, _, _, slot, pcs) in cases.items():
            seeds = list(examples(table, pcs))
            print("@" + json.dumps([pc, [slot["addr"], seeds]]), file=out)
    result = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", probe],
                            env=dict(os.environ, COUNTER_INPUT=str(inputs)), cwd=ROOT,
                            text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise ValueError(result.stdout)
    matched, returning = set(), set()
    for line in result.stdout.splitlines():
        pc, (arg, (words, pcs)) = json.loads(line)
        row, key, source, fn, slot, _ = cases[pc]
        returning.add(pc)
        spills = []
        match = match_trace(table, fn, by_addr, pcs, slot["addr"], spills)
        if not match:
            continue
        cuts, events, stores, callees = match
        if [event for event in events if event in ("inc", "dec")] != ["inc", "dec"]:
            continue
        matched.add(pc)
        path = route(source, row, slot["name"], key, events, stores, len(spills))
        if path:
            yield row, key, fn, slot, path, pcs, cuts, callees, (arg, list(map(tuple, words))), table
    profile["returning"] = len(returning)
    profile["machine_walk"] = len(matched)


def proposals(elf, image, loads, rows, work, profile, examples=samples):
    attempts = []
    probe = work / "Select.lean"
    with probe.open("w") as out:
        out.write("import Solver.EndToEnd.LinkedCounter\nopen Solver.EndToEnd\n" + WITNESS)
        for row, key, fn, slot, path, pcs, cuts, callees, seed, table in traces(
                elf, image, rows, work, profile, examples):
            lo = min(pcs)
            hi = max(pc + len(table[pc][0]) for pc in pcs)
            j = translated.executable(loads, lo, hi - lo)
            if j is None:
                continue
            literal = plan_literal(table, pcs, cuts, callees)
            i = len(attempts)
            pc, addr = fn["addr"], slot["addr"]
            out.write(f"def q{i} : Plan := {literal}\n"
                      f"#eval domain q{i} {pc} {addr} (sample {pc} {addr} {seed[0]} {seed[1]})\n")
            chunks = [list(table[p][0]) for p in pcs]
            calls = [dict(pc=hex(pcs[k]), callee=callee["name"], entry=hex(callee["addr"]),
                          held=cuts[0] < k < cuts[1])
                     for k, callee in zip((k for k, p in enumerate(pcs) if table[p][1][0] == "call"),
                                          callees, strict=True)]
            # Updates outside the two cuts are proved inside balanced calls.
            nested = [hex(p) for k, p in enumerate(pcs)
                      if k not in cuts and counter_op(table[p][0], p, addr)]
            attempts.append((row, key, fn, slot, j, literal, path, pcs, chunks, seed, calls, nested))
    profile["guarded_walk"] = len({attempt[0]["name"] for attempt in attempts})
    if not attempts:
        return
    result = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", probe],
                            cwd=ROOT, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise ValueError(result.stdout)
    seen = set()
    # Prefer an executed balanced callee when several paths have witnesses.
    results = zip(attempts, result.stdout.splitlines(), strict=True)
    for attempt, answer in sorted(results, key=lambda item: (
            not item[0][-1], not any(c["held"] for c in item[0][-2]), not item[0][-2])):
        name = attempt[0]["name"]
        if answer == "true" and name not in seen:
            seen.add(name)
            yield attempt


HEADER = """import ElfData
import EnvSpec.Flow
import Solver.EndToEnd.LinkedCounter
import Solver.AxiomGate
open Klean.Flow Solver.Certificate Solver.EndToEnd
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
"""


def certificate(i, row, key, dst, proposal):
    fn, obj, chunks, j, inc, dec, jump = proposal
    return summary.render(i, row["proof"]) + f"""
theorem counter{i} : LinkedCounter.Receipt binary {linked_array.literal(fn)}
    {linked_array.literal(obj)} {chunks} cfg_f{i} {dst} {json.dumps(key)} :=
  LinkedCounter.replay virtParsed virt{j}Valid virt{j}Mem
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (LinkedCounter.closed {inc} {dec} {jump} (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (EnvSpec.Flow.check_sound cert_{i}).1
      (key := {json.dumps(key)}) (by decide +kernel))
    (LinkedCounter.preempt {inc} {dec} {jump} (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
""" + audit(i, False)


def fast_certificate(i, row, key, fn, slot, j, literal, route, seed):
    arg, words = seed
    before, after = route
    return summary.render(i, row["proof"]) + f"""
def plan{i} : Plan := {literal}
theorem counter{i} : LinkedCounter.Fast.Receipt binary {linked_array.literal(fn)}
    {linked_array.literal(slot)} plan{i} cfg_f{i} ⟨{before}, {after}⟩ {json.dumps(key)} :=
  LinkedCounter.Fast.replay virtParsed virt{j}Valid virt{j}Mem
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (EnvSpec.Flow.check_sound cert_{i}).1 (by decide +kernel)
    (sample {fn['addr']} {slot['addr']} {arg} {words}) (by decide +kernel)
""" + audit(i, True)


def audit(i, fast):
    via = (f"""
      (``counter{i}, ``LinkedCounter.Fast.replay),
      (``LinkedCounter.Fast.replay, ``LinkedCounter.Fast.closed),
      (``LinkedCounter.Fast.closed, ``LinkedCounter.Fast.path),
      (``LinkedCounter.Fast.path, ``LinkedCounter.Fast.test_flags),
      (``LinkedCounter.Fast.path, ``LinkedCounter.Fast.write_path),
      (``LinkedCounter.Fast.path, ``LinkedCounter.Fast.through_path),
      (``LinkedCounter.Fast.path, ``LinkedCounter.Fast.run_path),
      (``LinkedCounter.Fast.run_path, ``LinkedCounter.Fast.safe_word),
      (``LinkedCounter.Fast.closed, ``CounterTransfer.Route.sound),
      (``LinkedCounter.Fast.closed, ``CounterTransfer.transfer),""" if fast else f"""
      (``counter{i}, ``LinkedCounter.replay),
      (``counter{i}, ``LinkedCounter.closed),
      (``counter{i}, ``LinkedCounter.preempt),
      (``LinkedCounter.closed, ``CounterTransfer.transfer),""")
    return f"""
run_cmd do
  let env ← Lean.getEnv
  unless Klean.constantOk env ``counter{i} do throwError "counter audit failed"
  for (src, target) in [{via}
      (``CounterTransfer.transfer, ``FlowOwnership.verified),
      (``FlowOwnership.verified, ``UPred.ownM_update_frame),
      (``CounterTransfer.transfer, ``Solver.Resource.Shared.stateInterp_update),
      (``Solver.Resource.Shared.stateInterp_update, ``Solver.Resource.Shared.view_update),
      (``Solver.Resource.Shared.view_update, ``UPred.ownM_update_frame),
      (``CounterTransfer.transfer, ``CounterTransfer.moves),
      (``CounterTransfer.transfer, ``CounterTransfer.reducible),
      (``CounterTransfer.reducible, ``MoverLogic.thread_effect_reducible),
      (``CounterTransfer.moves, ``Solver.Resource.counter_valid),
      (``CounterTransfer.moves, ``MoverLogic.right_commute_state)] do
    let some (.thmInfo th) := env.find? src | throwError "missing theorem {{src}}"
    unless th.value.getUsedConstants.contains target do
      throwError "missing proof dependency {{src}} -> {{target}}"
"""


def replay(elf, ir, pack, work, *, examples=samples):
    work = work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    (work / "counter.json").unlink(missing_ok=True)
    image = linked_array.Elf(elf)
    if image.kind != 2:
        raise ValueError("expected a fixed-address ELF executable")
    header, loads, _ = translated.layout(image.data)
    pack_data = pack.read_bytes()
    profile = dict(linked=0, machine_walk=0)
    total, rows = candidates(ir, summary.load_pack(pack), profile)
    rows = [(r, (obj, key, boolean_branches(fn))) for r, (obj, key, fn) in rows]
    proof = work / "Counter.lean"
    receipts = []
    with proof.open("w") as out:
        out.write(HEADER + WITNESS)
        selected = list(proposals(elf, image, loads, rows, work, profile, examples))
        general = []
        for attempt in selected:
            row, key, fn, slot, j, literal, path, pcs, chunks, seed, calls, nested = attempt
            proposal = prefix(image, loads, row["name"], slot["name"]) if (
                len(path[0]) == len(path[1]) == 1 and len(pcs) == 5) else None
            if proposal is None:
                general.append(attempt)
                continue
            i = len(receipts)
            out.write(certificate(i, row, key, path[1][0], proposal))
            fn, counter, chunks, *_ = proposal
            receipts.append(dict(symbol=row["name"], ir_hash=row["ir_hash"], pc=hex(fn["addr"]),
                                 size=fn["size"], counter=counter["name"], slot=hex(counter["addr"]),
                                 bytes=bytes(sum(chunks, [])).hex(), resource=key,
                                 theorem=f"counter{i}", contract="preempted", residual=[]))
        for row, key, fn, slot, j, literal, path, pcs, chunks, seed, calls, nested in general:
            i = len(receipts)
            out.write(fast_certificate(i, row, key, fn, slot, j, literal, path, seed))
            receipts.append(dict(symbol=row["name"], ir_hash=row["ir_hash"], pc=hex(fn["addr"]),
                                 size=fn["size"], counter=slot["name"], slot=hex(slot["addr"]),
                                 bytes=bytes(sum(chunks, [])).hex(), resource=key,
                                 pcs=list(map(hex, pcs)), lengths=list(map(len, chunks)),
                                 blocks=path, calls=calls, nested_updates=nested, witness=seed, domain=f"Fast.domain plan{i}",
                                 theorem=f"counter{i}", contract="sequential", residual=[]))
    if len({r["pc"] for r in receipts}) != len(receipts):
        raise ValueError("duplicate entry address")
    profile["executed_calls"] = sum(bool(r.get("calls")) for r in receipts)
    profile["calls_while_held"] = sum(any(c["held"] for c in r.get("calls", [])) for r in receipts)
    profile["locked"] = sum(any(chunk[0] == 0xf0 for chunk in chunks)
                            for *_, chunks, seed, calls, nested in selected)
    sources = {r["name"]: fn for r, (_, _, fn) in rows}
    profile["switch"] = sum(any(sources[r["symbol"]]["blocks"][i][1][-1]["op"] == "switch"
                                for part in r.get("blocks", []) for i in part) for r in receipts)
    profile["updating_callees"] = sum(bool(r.get("nested_updates")) for r in receipts)
    if receipts:
        source = work / "ElfData.lean"
        with source.open("w") as out:
            translated.emit(out, header, loads)
        lean = ["lake", "env", "lean", "-j1", "-DwarningAsError=true"]
        subprocess.run([*lean, f"--root={work}", "-o", source.with_suffix(".olean"), source],
                       cwd=ROOT, env=dict(os.environ, LEANCC_ELF=str(elf.resolve())), check=True)
        search = os.pathsep.join(filter(None, (str(work), os.getenv("LEAN_PATH"))))
        subprocess.run([*lean, proof], cwd=ROOT, env=dict(os.environ, LEAN_PATH=search), check=True)
    if elf.read_bytes() != image.data or pack.read_bytes() != pack_data:
        raise ValueError("inputs changed during replay")
    report = dict(property="Guarded SSA counter balance on the nonzero, nonwrapping return",
                  profile=profile, unit="distinct SSA function", elf_sha256=sha256(image.data).hexdigest(),
                  pack_sha256=sha256(pack_data).hexdigest(), proof_sha256=sha256(proof.read_bytes()).hexdigest(),
                  preconditions=["live CPU at entry", "0 < GS word < 2^64 - 1",
                                 "follow the recorded data branches where present"],
                  preemption=dict(
                      receipts=sum(r["contract"] == "preempted" for r in receipts),
                      property="acquire/release adequacy between selected instructions",
                      assumption="outside steps keep this CPU's registers, the text and the word"),
                  tiers=dict(Extracted=total, LocallyCertified=len(receipts),
                             ConditionallyMachineVerified=len(receipts),
                             ClosedForProperty=len(receipts)), receipts=receipts)
    (work / "counter.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    for arg in ("ir", "pack", "work"):
        parser.add_argument("--" + arg, type=Path, required=True)
    args = parser.parse_args()
    os.environ["LEAN_NUM_THREADS"] = "1"
    print(json.dumps(replay(**vars(args))))
