"""Replay the SSA call graph with ranked recursion and static slot discovery."""
import argparse
from collections import defaultdict
from contextlib import closing
import json
import sqlite3
import subprocess
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "solver/flow"))
sys.path.insert(0, str(ROOT))

import scc_summary as scc
from scc_summary import extract, indirect


def static_slots(units, ambiguous):
    """Find initialized fields with only direct reads in this snapshot.

    Reject address escapes, unclassified uses and overlapping writes. This is
    proposal evidence only. As for constants, TablesBound still requires the
    selected address and preservation across every step, including interference.
    """
    definitions, types = {}, defaultdict(dict)

    def identity(symbol):
        return extract.global_name(symbol[1:])

    ambiguous = {identity(name) for name in ambiguous}
    for unit, text in units.items():
        for m, tokens in indirect._globals(text):
            name, _, kind, item = m.groups()
            key = identity(name)
            if kind != "global" or key in ambiguous or tokens & (
                    indirect.LOCAL_LINKAGES | {"thread_local", "externally_initialized", "addrspace"}):
                continue
            if "external" in tokens:
                types[key][unit] = extract.read_ty(item, 0)[0]
            elif "ptr @" in item and "dso_local" in tokens and not tokens & indirect.INTERPOSABLE_LINKAGES:
                definitions[key] = (unit, name, m[0])
                types[key][unit] = extract.read_ty(item, 0)[0]

    # Only exact, constant byte addresses are accepted. A reference in
    # another initializer, a call argument or a computed address escapes.
    writes = defaultdict(list)
    symbol = "@" + extract.SYMBOL
    value = "%" + extract.SYMBOL
    address = rf"(?:getelementptr(?: inbounds)? \(i8, ptr ({symbol}), i64 (\d+)\)|({symbol}))"
    load = re.compile(rf"  {value} = load [^,]+, ptr " + address + r"(?:,|$)")
    store = re.compile(r"  store (ptr|i8|i16|i32|i64) [^,]+, ptr " + address + r"(?:,|$)")
    definition = re.compile(rf"({symbol}) = ")
    anchor = re.compile(rf"^({symbol}) = (?:internal|private) global ptr ({symbol}),", re.M)
    for unit, text in units.items():
        # A private address anchor referenced only by llvm.compiler.used
        # cannot be read by any instruction in the module.
        anchors = {identity(match[1]) for match in anchor.finditer(text)
                   if identity(match[2]) in definitions}
        # (defined name or None, the rest of the line after it)
        lines = []
        for line in text.splitlines():
            if "@" not in line or line.startswith("!"):
                continue
            head = definition.match(line)
            lines.append((identity(head[1]) if head else None, head.end() if head else 0, line))
        for head, body, line in lines:
            if anchors and not line.startswith("@llvm.compiler.used = "):
                anchors.difference_update(identity(hit[1]) for hit in extract.global_references(line[body:]))
        for head, body, line in lines:
            if head in anchors:
                continue
            for hit in extract.global_references(line):
                name = identity(hit[1])
                if name not in definitions:
                    continue
                if unit in types[name]:
                    if hit.start() == 0 and head == name:
                        continue
                    read = load.match(line)
                    if read and hit.start() in (read.start(1), read.start(3)):
                        continue
                    write = store.match(line)
                    if write and hit.start() in (write.start(2), write.start(4)):
                        width = 8 if write[1] == "ptr" else int(write[1][1:]) // 8
                        writes[name].append((int(write[3] or 0), width))
                        continue
                del definitions[name]

    schemas, imports = {}, defaultdict(list)

    def schema(unit):
        if unit not in schemas:
            text = units[unit]
            schema = dict(extract.parse_types(text))
            layout = extract.DataLayout(text, {"%" + k: v for k, v in schema.items()})
            schemas[unit] = indirect.target_layout(text), schema, layout
        return schemas[unit]

    for key_name, (source, name, line) in definitions.items():
        roots, slots, _ = indirect.initializers(line, {name[1:]})
        if not slots:
            continue
        abi, src, layout = schema(source)
        if not layout.available or layout.pointers[0][0] != 64:
            continue
        entries = {}
        module = scc.digest(units[source])
        for key, slot in slots.items():
            off = indirect.slot_offset(layout, roots, key)
            if off is None or any(pos < off + 8 and off < pos + size for pos, size in writes[key_name]):
                continue
            target, = slot.initial
            ref = indirect.ImportedTarget(source, name, module, target)
            entries[key] = indirect.Targets.single(ref, key)
        for unit, ty in types[key_name].items():
            other, dst, _ = schema(unit)
            if entries and abi == other and indirect._same_types(roots[name], ty, src, dst):
                imports[unit].append((name, ty, entries))
    return imports


def ranked_plan(fn, cfg, previous):
    """Complete a nesting proposal with a descending block order when possible."""
    blocks = dict(fn["blocks"])
    edges = {b: set(out) for b, _, out in cfg}
    defs = {ins["result"]: ins for _, _, ins in extract.instructions(fn) if ins.get("result")}

    def order(skip=None):
        graph = {b: sorted(d for d in out if (b, d) != skip) for b, out in edges.items()}
        parts = list(scc.tarjan(graph))
        if all(len(c) == 1 and c[0] not in graph[c[0]] for c in parts):
            return [c[0] for c in parts]
        return []

    if previous:
        if previous["order"]:
            return previous
        for latch, body in blocks.items():
            term = body[-1]
            cmp = defs.get(term.get("cond"), {})
            if term["op"] != "cbr" or cmp.get("pred") != "ult":
                continue
            header = term["t"][1:]
            inc = defs.get(cmp["lhs"], {})
            phi = defs.get(inc.get("lhs"), {})
            # The checker's counted guard requires one width for the test,
            # increment and phi, in 1..64.
            if not re.fullmatch(r"i\d+", cmp.get("ty", "")):
                continue
            if not 1 <= (width := int(cmp["ty"][1:])) <= 64:
                continue
            if (inc.get("op") == "add" and inc["rhs"] == "1" and inc.get("ty") == cmp["ty"] and inc in body
                    and phi.get("op") == "phi" and phi.get("ty") == cmp["ty"] and phi in blocks[header]
                    and len(phi["incoming"]) == 2 and (cmp["lhs"], "%" + latch) in phi["incoming"]
                    and any(v == "0" and pred != "%" + latch for v, pred in phi["incoming"])
                    and (labels := order((latch, header)))):
                return dict(previous, order=labels, loop=(header, latch, (1 << width) - 1))
        return previous

    calls = [(b, ins) for b, body in blocks.items() for ins in body if ins.get("callee") == fn["name"]]
    if not calls or len({b for b, _ in calls}) != len(calls) or any(
            i.get("indirect") for _, _, i in extract.instructions(fn)):
        return None
    for label, body in blocks.items():
        term = body[-1]
        if term["op"] != "cbr" or term["t"] == term["f"]:
            continue
        test = defs.get(term["cond"], {})
        if test.get("op") != "icmp":
            continue
        arm = term["f"][1:]
        pending, seen = ["entry"], set()
        while pending:
            b = pending.pop()
            if b not in seen:
                seen.add(b)
                pending.extend(d for d in edges[b] if (b, d) != (label, arm))
        if any(b in seen for b, _ in calls):
            continue
        for arg, param in enumerate(fn["pnames"]):
            if not param or any(arg >= len(call["args"]) for _, call in calls):
                continue
            values = [call["args"][arg] for _, call in calls]
            # The checker's guardArm requires 1 < w for the slt form, and
            # the test width to match the parameter width.
            if (test["lhs"] == param and test["pred"] == "slt" and test["rhs"] == "1"
                    and test.get("ty") == fn["ptypes"][arg]
                    and re.fullmatch(r"i\d+", fn["ptypes"][arg]) and int(fn["ptypes"][arg][1:]) > 1
                    and all(defs.get(v, {}).get("lhs") == param and defs[v]["op"] == "add"
                            and defs[v]["rhs"] == "-1" for v in values)):
                measure = "unsigned"
            elif test["lhs"] == param and test["pred"] == "eq" and test["rhs"] == "null" and all(
                    v == "null" for v in values):
                measure = "nonNull"
            elif label == "entry" and test["pred"] == "eq" and test["ty"] == "ptr" and values == [param]:
                left, right = (defs.get(test[k], {}) for k in ("lhs", "rhs"))
                if not all(x.get("op") == "load" for x in (left, right)):
                    continue
                fields = [extract.memory_operands(x["raw"]) for x in (left, right)]
                if not all(x and x[0] == "ptr" and defs.get(x[2], {}).get("base") == param for x in fields):
                    continue
                b, call = calls[0]
                idx = blocks[b].index(call)
                if b != arm or not idx or extract.memory_operands(blocks[b][idx-1].get("raw", "")) != (
                        "ptr", test["rhs"], fields[0][2]):
                    continue
                measure = "fieldGap"
            else:
                continue
            return dict(arg=arg, measure=measure, positive=sorted(blocks.keys() - seen), order=order(), loop=None)


def propose(units, elf):
    ambiguous, imports, symbols = indirect.table_imports(units)
    fields = static_slots(units, ambiguous)
    rows = [r for unit, text in units.items()
            for r in scc.scan(unit, None, set(), {}, ambiguous, text, table_imports=imports[unit] + fields[unit])]
    scc.object_frame.propose(rows, units)
    bodies, candidates = {}, {}
    for i, row in enumerate(rows):
        del row["callback_scope"]
        if body := row.pop("body"):
            bodies[i] = body
        if plan := row.pop("recursion", None):
            candidates[i] = plan
    graph = scc.resolve(rows, {}, set(), symbols=symbols)
    if elf:
        indirect.relocation_slots(*elf, rows)
    with closing(sqlite3.connect(":memory:")) as db:
        db.execute("CREATE TABLE summaries (id TEXT PRIMARY KEY, effects TEXT NOT NULL)")
        components, _ = scc.infer(rows, graph, scc.VERSION, db)
    pending = defaultdict(dict)
    for c in components:
        if c["recursive"] and len(c["members"]) == 1:
            i, = c["members"]
            if i in bodies:
                pending[rows[i]["unit"]][rows[i]["name"]] = i
    ranked = {}
    for unit, names in pending.items():
        for fn in extract.iter_functions(units[unit]):
            if fn["name"] in names:
                i = names[fn["name"]]
                if plan := ranked_plan(fn, bodies[i][1], candidates.get(i)):
                    ranked[i] = plan
    return rows, components, bodies, ranked


def render(rows, components, bodies, ranked):
    """Check the graph and the two closure properties against the same definitions."""
    quiet = scc.read_only_plan(rows, components, bodies)
    plans = scc.step_plan(rows, components, {i: body[1] for i, body in bodies.items()})
    chosen = sorted(set(quiet) | plans.keys() | ranked.keys() | set(scc.slot_targets(rows, bodies)))
    header = scc.render(rows)
    yield "GraphProof", header
    prior = "GraphProof"
    inputs = []
    size = 0
    for i in chosen:
        code = f"namespace Input{i}\n{bodies[i][0]}\nend Input{i}"
        inputs.append(code)
        size += len(code)
        if size >= 800000 or i == chosen[-1]:
            name = f"Inputs{i}"
            yield name, f"import {prior}\nopen Klean.Llvm\n" + "\n".join(inputs)
            prior, inputs, size = name, [], 0
    prelude = (f"import {prior}\nopen Solver.CallGraph Klean.Llvm\n"
               "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
    yield "RankProof", prelude + scc.render_ranked(rows, ranked)
    for name, indices, costs in (("ReadProof", quiet, None), ("StepProof", sorted(plans), plans)):
        uses = scc.discharged(rows, indices)
        proof = scc.render_property(rows, indices, uses, costs)
        if proof:
            yield from property_modules(name, prior, proof)
        scc.coverage(rows, components, indices, uses, costs)


def property_modules(name, prior, proof):
    """Split only between declarations. The closing theorem imports every part."""
    header, _, body = proof.partition("\n")
    end = "end " + header.removeprefix("namespace ")
    if not header.startswith("namespace ") or not body.endswith(end):
        raise ValueError("unexpected property namespace")
    commands = re.split(r"(?m)(?=^(?:theorem |def |run_meta ))", body.removesuffix(end))
    batch, weight = [], 0
    for i, command in enumerate(commands):
        # checkPart covers up to 32 definitions, discharge up to 64 uses.
        cost = 32 if command.startswith("theorem checked") else 8 if command.startswith("theorem sites") else 1
        batch.append(command)
        weight += cost
        if weight >= 256 or i == len(commands) - 1:
            module = name if i == len(commands) - 1 else f"{name}Part{i}"
            prelude = (f"import {prior}\nopen Solver.CallGraph Klean.Llvm\n"
                       "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
            yield module, prelude + header + "\n" + "".join(batch) + end + "\n"
            prior, batch, weight = module, [], 0


def replay_modules(rows, components, bodies, ranked, elf):
    """Slot receipts import the definitions that the property proofs use."""
    inputs = "GraphProof"
    for name, code in render(rows, components, bodies, ranked):
        if name.startswith("Inputs"):
            inputs = name
        yield name, code
    if elf:
        yield from linked_proofs(rows, elf, inputs)


def linked_proofs(rows, elf, inputs):
    """Reuse one ordered-section proof across all columns touching it."""
    import struct

    columns = [(i, k, site) for i, row in enumerate(rows) for k, site in enumerate(row["sites"])
               if site.get("relocations")]
    if not columns:
        return
    obj, image = elf
    prelude = ("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
               "namespace SlotReplay\nopen Solver.Binary.Artifact Solver.CallGraph.Relocation\n")
    yield "Images", ("import Solver.Certificate.LoadMap\nimport Solver.CallGraph.Relocation\n" + prelude +
                     f"noncomputable def obj : File := load_map% {json.dumps(str(obj.resolve()))}\n"
                     f"noncomputable def linked : File := load_map% {json.dumps(str(image.resolve()))}\n"
                     "end SlotReplay\n")
    raw = obj.read_bytes()
    start, = struct.unpack_from("<Q", raw, 40)
    stride, count = struct.unpack_from("<HH", raw, 58)
    headers = [struct.unpack_from("<II4QIIQQ", raw, start + i * stride) for i in range(count)]
    ordered = set()
    for sec in sorted({r["rela"] for _, _, site in columns for r in site["relocations"]}):
        _, _, _, _, off, size, _, data, _, _ = headers[sec]
        offsets = [x for x, _, _ in struct.iter_unpack("<QQq", raw[off:off+size])]
        if (any(x + 8 > y for x, y in zip(offsets, offsets[1:])) or
                any(i != sec and h[7] == data and h[1] in (4, 9, 0x40000014) for i, h in enumerate(headers))):
            continue
        ordered.add(sec)
        n = len(offsets)
        lines = [f"theorem sole{sec} : sole obj {sec} {off} {n} = true := by decide +kernel"]

        def span(lo, hi):
            if hi - lo <= 32:
                key = f"span{sec}_{lo}"
                lines.append(f"theorem {key} : Spaced obj {off} {lo} {hi} := spaced (by decide +kernel)")
                return key
            mid = (lo + hi) // 2
            return f"(Spaced.join {span(lo, mid)} {span(mid, hi)})"

        proof = span(0, n-1)
        lines.append(f"theorem sorted{sec} : Spaced obj {off} 0 ({n}-1) := {proof}")
        yield f"Offsets{sec}", "import Images\n" + prelude + "\n".join(lines) + "\nend SlotReplay\n"
    del raw
    imports = "".join(f"import Offsets{sec}\n" for sec in sorted(ordered))
    lines = [f"import {inputs}\nimport Images\n" + imports + prelude]
    reads = [f'⟨{i}, {k}, [' + ", ".join(f'({list(name.encode())}, {off})' for name, off in site["slots"])
             + ']⟩' for i, k, site in columns]
    lines.append(f'def reads : List Read := [{", ".join(reads)}]')
    lines.append(scc.render_targets(rows))
    for i, k, site in columns:
        entries, checks = [], []
        for (table, off), j, r in zip(site["slots"], site["initial"], site["relocations"], strict=True):
            sec = r["rela"]
            syms = ", ".join("⟨" + ", ".join(map(str, r[key])) + "⟩" for key in
                             ("input_object", "input_function", "object", "function"))
            entries.append(f'⟨{j}, {list(table.encode())}, {list(rows[j]["name"].encode())}, {off}, '
                           f'{sec}, {r["index"]}, {syms}, {r["ph"]}, {r["file_offset"]}⟩')
            unique = (f"Entry.uniqueOf sole{sec} sorted{sec} (by decide +kernel)" if sec in ordered
                      else "by decide +kernel")
            checks.append(f"checkedCons ({unique}) (by decide +kernel) (")
        key = f"{i}_{k}"
        lines.append(f'def column{key} : Column := ⟨{i}, {k}, [{", ".join(entries)}]⟩')
        checks = "\n    ".join(checks) + "rfl" + ")" * len(checks)
        lines.append(f"theorem bound{key} : column{key}.Bound graph targets reads obj linked :=\n"
                     f"  Column.bound (Bool.and_eq_true_iff.mpr ⟨by decide +kernel,\n    {checks}⟩)")
    yield "SlotProof", "\n".join(lines) + "\nend SlotReplay\n"


def report(rows, components, ranked):
    for i, plan in ranked.items():
        rows[i]["ranked"] = plan
    indirects = [(i, site) for i, row in enumerate(rows) for site in row["sites"] if site["indirect"]]
    recursive = [c for c in components if c["recursive"]]
    stats = dict(functions=len(rows), recursive=len(recursive), replayed=True,
                 ranked=dict(candidates=sum(len(c["members"]) for c in recursive), depth=len(ranked),
                             block_bound=sum(bool(plan["order"]) for plan in ranked.values())),
                 indirect_sites=len(indirects), resolved_indirect=sum(bool(s["targets"]) for _, s in indirects),
                 relocated_sites=sum("relocations" in s for _, s in indirects),
                 relocated_slots=sum(len(s.get("relocations", [])) for _, s in indirects))
    for key in ("read_only", "step_bound"):
        closed = [i for i, s in indirects if s.get(key + "_discharged")]
        stats[key] = dict(indirect_sites=len(closed), indirect_in_closed_callers=sum(key in rows[i] for i in closed))
    return dict(stats=stats, components=components, rows=rows)


def main():
    import os
    import tempfile

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--slot-elf", type=Path, nargs=2, metavar=("OBJECT", "IMAGE"))
    parser.add_argument("--json", type=Path)
    parser.add_argument("--out-dir", type=Path, help="keep generated proof modules and their compiled imports")
    args = parser.parse_args()
    units = {p.relative_to(args.work_dir).as_posix(): p.read_text() for p in sorted(args.work_dir.rglob("*.ll"))}
    rows, components, bodies, ranked = propose(units, args.slot_elf)
    del units
    if not rows:
        parser.error("no definitions in input")
    modules = replay_modules(rows, components, bodies, ranked, args.slot_elf)
    with tempfile.TemporaryDirectory() as tmp:
        output = (args.out_dir or Path(tmp)).resolve()
        output.mkdir(parents=True, exist_ok=True)
        for name, code in modules:
            path = output / (name + ".lean")
            path.write_text(code)
            subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "-M3200", "-R", output,
                            "-o", path.with_suffix(".olean"), path], cwd=ROOT, check=True,
                           env={**os.environ, "LEAN_PATH": str(output)})
    result = report(rows, components, ranked)
    if args.json:
        args.json.write_text(json.dumps(result, indent=1))
    print(json.dumps(result["stats"]))


if __name__ == "__main__":
    main()
