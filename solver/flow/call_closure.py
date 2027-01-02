"""Close direct call chains of a snapshot of Clang LLVM IR.

  klean-solve flow calls --work-dir ir --json calls.json
  klean-solve flow calls --work-dir ir --link --json linked.json

Candidates are offered to Solver.Llvm.Symbolic.Closed.select in callee-first
order. The kernel decides which are kept: each reaches a return for all
arguments of the declared widths, and every call runs the body of a kept
definition. No contract or pack is read.

By default a callee comes from the caller's translation unit. With --link the
snapshot is also taken to be one link image: a call may bind to the only
non-local, non-replaceable definition of its name. A name which would denote
two definitions in one program rejects the caller. That binding is a premise
which the kernel does not check, so a function relying on it is reported as
ConditionallyMachineVerified and not as ClosedForProperty.

Private integer accesses have a separate conditional result. The caller
must supply a private block with the listed fields initialized by stores
and protected from overlapping writes. Mutable layouts require distinct
private roots and initial contents only for reads preceding a definite store.
Offsets are bytes and widths are bits.
Only scalar callees in the same unit can discharge imports here. These
readers remain outside the unconditional LinkedReturn counts.

The separate private output property requires a defined store on every
return path. Lean checks a concrete private entry with unreadable outputs,
then proves that an output becomes readable without poison and disjoint
bytes are preserved. It also proves the field postcondition for arbitrary
valid inputs. A strengthened call site uses the updated callee memory
only in the return continuation, not in the scalar call relation.

This filter only rejects input which the SSA emitter would not render
faithfully. It grants nothing.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

import forward
import scc_summary as graph
from cache import MEMORY_MIB, run_lean, shards
from summary import extract

PROPERTY = "LinkedReturn"
INTEGER = re.compile(r"i([1-9]|[1-5][0-9]|6[0-4])")
VALUE = re.compile(rf"%{extract.SYMBOL}|-?\d+|true|false|null")
REPLACEABLE = re.compile(r"\b(?:weak|weak_odr|linkonce|linkonce_odr|available_externally|common|extern_weak)\b")
LOCAL = re.compile(r"\b(?:internal|private)\b")
ALIAS = re.compile(rf"^@({extract.SYMBOL}) = [^\n]*?\b(?:alias|ifunc)\b", re.M)
MAX_PATHS = 1024
BINARY = ("add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "urem")


def integer(ty):
    return bool(INTEGER.fullmatch(str(ty or "")))


def word(ty):
    """Types carried as words. A pointer is only passed on, never accessed."""
    return ty == "ptr" or integer(ty)


def values(*items):
    return all(VALUE.fullmatch(str(v)) for v in items)


def supported(ins):
    """The operand types and spellings which the emitter preserves."""
    op = ins["op"]
    if op in BINARY:
        return integer(ins.get("ty")) and values(ins["lhs"], ins["rhs"])
    if op == "icmp":
        return word(ins.get("ty")) and values(ins["lhs"], ins["rhs"])
    if op == "freeze":
        return word(ins.get("ty")) and values(ins["v"])
    if op == "select":
        return word(ins.get("ty")) and values(ins["cond"], ins["t"], ins["f"])
    if op in ("zext", "sext", "trunc"):
        return integer(ins.get("from")) and integer(ins.get("to")) and values(ins["v"])
    if op == "phi":
        return word(ins.get("ty")) and values(*(v for v, _ in ins["incoming"]))
    return False


def return_shape(fn):
    """True when each `ret` terminator agrees with the declared return type:
    a void function returns no operand, and a non-void function returns one."""
    void = fn.get("ret") == "void"
    return all((ins.get("v") is None) == void
               for _, body in fn["blocks"] for ins in body if ins["op"] == "ret")


def paths(fn):
    """Count paths from the entry, or None for cycles and unsupported exits."""
    edges = {}
    for label, body in fn["blocks"]:
        if label in edges or not body:
            return None
        term = body[-1]
        if term["op"] == "br":
            edges[label] = [term["target"]]
        elif term["op"] == "cbr" and values(term["cond"]):
            edges[label] = [term["t"], term["f"]]
        elif term["op"] == "switch" and values(term["v"]):
            edges[label] = [term["default"], *(t for _, t in term["cases"])]
        elif term["op"] == "ret" and (term["v"] is None or values(term["v"])):
            edges[label] = []
        else:
            return None
        edges[label] = [t.lstrip("%") for t in edges[label]]
    if "entry" not in edges or any(t not in edges for row in edges.values() for t in row):
        return None
    count = {}
    for component in graph.tarjan(edges):
        label = component[0]
        if len(component) > 1 or label in edges[label]:
            return None
        count[label] = min(MAX_PATHS + 1, sum(count[t] for t in edges[label]) or 1)
    return count["entry"]


def definitions(text):
    """Keep each definition with its ABI and the ABI of each direct call."""
    attrs = dict(re.findall(r"^attributes (#\d+) = \{ (.*) \}$", text, re.M))
    for fn in extract.iter_functions(text):
        name = fn["name"]
        if not name:
            raise ValueError("unrecognized definition: " + fn["header"])
        head, _, rest = fn["header"].partition("@" + name + "(")
        end = extract.closing_paren(rest, 0)
        abi = graph.signature(head[7:].strip(), rest[:end]) if end is not None else None
        yield name, dict(fn=fn, abi=abi, replaceable=bool(REPLACEABLE.search(head)),
                         local=bool(LOCAL.search(head)), calls=graph.call_info(fn, attrs))


def total_ranges(ins):
    """Accept an intrinsic result range only when every result satisfies it:
    a bit count of width `w` lies in `[0, w + 1)`."""
    count = re.fullmatch(r"llvm\.(?:ctlz|cttz|ctpop)\.i([1-9]\d*)", ins.get("callee") or "")
    return all(count and found and found[0] == count[1] and found[1] == "0"
               and int(found[2]) > int(count[1]) for found in ins.get("call_ranges", []))


def screen(row, resolve):
    """Return the reason a definition cannot be offered, or its call sites.
    `resolve` maps a callee name to the identity and row of its definition."""
    fn, abi = row["fn"], row["abi"]
    if row["replaceable"]:
        return "replaceable-definition", None
    if "ret_promises" in fn:
        return "result-promise", None
    if abi is None or not all(word(t) or (i == 0 and t == "void")
                              for i, (t, _) in enumerate(abi[1:])):
        return "unsupported-signature", None
    # A `ret` operand type is part of the definition, not the emitted word:
    # `ret i8 1` under an `i32` declaration must not offer the same body as
    # `ret i32 1`. The declared result type comes from the header only.
    declared = abi[1][0]
    for _, body in fn["blocks"]:
        for ins in body:
            if ins.get("op") != "ret":
                continue
            if (ins.get("v") is None and declared != "void") or \
                    (ins.get("v") is not None and ins.get("ty") != declared):
                return "return-type", None
    if not return_shape(fn):
        return "return-shape", None

    count = paths(fn)
    if count is None:
        return "control-flow", None
    if count > MAX_PATHS:
        return "path-limit", None
    calls = [ins for _, body in fn["blocks"] for ins in body if ins["op"] == "call" and "site" not in ins]
    if any(ins["indirect"] for ins in calls):
        return "indirect-call", None
    if len(calls) != len(row["calls"]):
        return "call-shape", None
    if any("ret_promises" in ins or not total_ranges(ins) for ins in calls):
        return "result-promise", None
    sites = []
    for ins, (operand, signature, _) in zip(calls, row["calls"]):
        # The semantics evaluates these itself. There is no callee to bind.
        if forward.lifetime_marker(ins):
            if not values(*ins["args"]):
                return "unsupported-instruction", None
            continue
        if forward.intrinsic(ins):
            if not values(*ins["args"]):
                return "unsupported-instruction", None
            continue
        target, callee = resolve(ins["callee"])
        if callee is None:
            return "external-call", None
        if (ins["operand"] != operand or signature is None or signature != callee["abi"]
                or not values(*ins["args"])):
            return "call-abi", None
        sites.append((ins, signature, target))
    for _, body in fn["blocks"]:
        for ins in body[:-1]:
            if ins["op"] != "call" and not supported(ins):
                return "unsupported-instruction", sites
            if ins["op"] == "call" and "site" in ins:
                return "assembly", None
    return None, sites


def emit(fn, sites):
    """Render SSA, giving each call the checked return type of its callee.

    A lifetime marker binds no callee and has no result, so its return type
    must be `none`; the default one-word return would reject it in `step`."""
    from io import StringIO
    out = StringIO()
    extract.emit_lean_fn(out, fn)
    definition = out.getvalue().partition("\ndef asmSites_")[0]
    for ins, signature, _ in sites:
        old = extract.emit_insn(ins, fn.get("entry_slot"))
        ret = signature[1][0]
        ret = "none" if ret == "void" else "some " + extract.lean_ty(ret)
        new = old.replace("ret := some (Ty.i 64) }", f"ret := {ret} }}")
        definition = definition.replace(old, new)
    for _, body in fn["blocks"]:
        for ins in body:
            if forward.lifetime_marker(ins):
                old = extract.emit_insn(ins, fn.get("entry_slot"))
                definition = definition.replace(
                    old, old.replace("ret := some (Ty.i 64) }", "ret := none }"))
    return definition


def exports(units, aliases):
    """The definitions a call in another unit may bind to."""
    defined = Counter(name for names in aliases.values() for name in names)
    found = {}
    for unit_name, unit in units.items():
        for name, row in unit.items():
            if not row["local"]:
                defined[name] += 1
                if not row["replaceable"]:
                    found[name] = (unit_name, name)
    return {name: key for name, key in found.items() if defined[name] == 1}


def screen_all(units, aliases, external):
    """Screen every definition and resolve the callees of those which pass."""
    sites, rejected, readers, fields = {}, {}, {}, {}
    for unit_name, unit in units.items():
        def resolve(name):
            if name in unit:
                return (unit_name, name), unit[name]
            key = None if name in aliases[unit_name] else external.get(name)
            return (key, units[key[0]][name]) if key else (None, None)

        for name, row in unit.items():
            reason, found = screen(row, resolve)
            if reason:
                rejected[unit_name, name] = reason
                if reason == "unsupported-instruction" and found is not None:
                    if plan := reader_plan(row["fn"]):
                        readers[unit_name, name] = plan, found
                    if plan := field_plan(row["fn"]):
                        fields[unit_name, name] = plan, found
            else:
                sites[unit_name, name] = found
    return sites, rejected, readers, fields


def program(unit_name, unit, sites, order):
    """Collect one unit's candidates with the definitions they import, keeping
    one definition per name. Return them callee-first, with the own candidates
    which cannot be given such a program."""
    binding = {name: (unit_name, name) for name in unit}
    members, colliding = set(), []
    for name in unit:
        root = (unit_name, name)
        if root not in sites:
            continue
        seen, todo, added = set(), [root], {}
        while todo:
            key = todo.pop()
            if key in seen or key in members or key not in sites:
                continue
            seen.add(key)
            wanted = [key, *(target for _, _, target in sites[key])]
            if any(binding.get(t[1], added.get(t[1], t)) != t for t in wanted):
                colliding.append(root)
                break
            added.update((t[1], t) for t in wanted)
            todo += wanted[1:]
        else:
            members |= seen
            binding.update(added)
    return sorted(members, key=order.__getitem__), colliding


def imports(unit_name, rows_sites):
    """Names whose proof in this unit uses a definition from another one."""
    linked = set()
    for name, sites in rows_sites:
        if any(target[0] != unit_name or target[1] in linked for _, _, target in sites):
            linked.add(name)
    return linked


HEADER = """import Solver.Llvm.Symbolic.Closed
open Klean.Llvm Klean.Llvm.Symbolic.Closed
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""


def module(i, rows):
    names = [f"Unit{i}.fn_{extract.lean_symbol(name)}" for name, _, _ in rows]
    body = "\n".join(definition for _, definition, _ in rows)
    return f"namespace Unit{i}\n{body}\nend Unit{i}\ndef unit{i} : List Fn := [{', '.join(names)}]\n"


def select(units):
    """Ask the evaluator which candidates are kept. The answer is untrusted."""
    code = HEADER + "".join(module(i, rows) for i, rows in enumerate(units))
    code += "".join(f'#eval IO.println (Lean.toJson ((select unit{i}).map (·.name))).compress\n'
                    for i in range(len(units)))
    return evaluate(code)


def evaluate(code):
    import os
    import subprocess
    from cache import LIB, ROOT
    done = subprocess.run(["lean", "-j1", f"-M{MEMORY_MIB}", "--stdin"], input="import Lean\n" + code,
                          text=True, capture_output=True, cwd=ROOT,
                          env=dict(os.environ, LEAN_PATH=str(LIB)))
    if done.returncode:
        raise ValueError("selection failed:\n" + done.stdout + done.stderr)
    return [json.loads(line) for line in done.stdout.splitlines()]


def replay(units, kept):
    """Kernel-check the exact selection and audit its closure theorem."""
    code = HEADER
    for i, (rows, names) in enumerate(zip(units, kept)):
        listed = "[" + ", ".join(json.dumps(n) for n in names) + "]"
        code += module(i, rows)
        code += (f"theorem names_{i} : (select unit{i}).map (·.name) = {listed} := by decide +kernel\n"
                 f"theorem cert_{i} : ∀ f ∈ select unit{i}, Returns (find (select unit{i})) f :=\n"
                 f"  verified unit{i}\n")
    run_lean(code, len(units), MEMORY_MIB)


def byte_delta(ins):
    steps = ins["steps"]
    if (ins.get("addrspace") or ins["elem"] != "i8" or len(steps) != 1
            or steps[0][0] != "i64" or not steps[0][1].isdigit()
            or int(steps[0][1]) >= 2**63 or not ins["result"]):
        return None
    return int(steps[0][1])


def reader_plan(fn):
    """One private object, addressed directly or by constant byte GEPs.
    Leave pointer loads, ordered accesses and escaping addresses open."""
    roots = {n for n, ty in zip(fn["pnames"], fn["ptypes"]) if ty == "ptr"}
    fields = set()
    base = None
    for _, block in fn["blocks"]:
        pending = None
        for ins in block[:-1]:
            op = ins["op"]
            if pending and op != "load":
                return None
            if op == "gep":
                delta = byte_delta(ins)
                if delta is None:
                    return None
                pending = ins["result"], ins["base"], delta
            elif op == "load":
                raw = ins["raw"]
                ty, _, ptr = extract.memory_operands(raw) or (None, None, None)
                if not integer(ty) or not raw.startswith("load i"):
                    return None
                offset = 0
                if pending:
                    tmp, root, offset = pending
                    if ptr != tmp:
                        return None
                    ptr, pending = root, None
                if (ptr not in roots and not re.fullmatch(rf"@{extract.SYMBOL}", ptr or "")):
                    return None
                if base is not None and base != ptr:
                    return None
                base = ptr
                fields.add((offset, int(ty[1:])))
            elif op == "call":
                if "site" in ins:
                    return None
            elif not supported(ins):
                return None
        if pending:
            return None
    if fields:
        return dict(base=base, fields=sorted(fields))


def field_plan(fn):
    """Resolve constant byte displacements in topological order. An input is
    unnecessary only if every incoming path has already written that cell."""
    blocks = dict(fn["blocks"])
    parents = {label: [] for label in blocks}
    for label, block in blocks.items():
        term = block[-1]
        for key in ("target", "t", "f", "default"):
            if key in term:
                parents[term[key].lstrip("%")].append(label)
        for _, target in term.get("cases", []):
            parents[target.lstrip("%")].append(label)

    addresses = {n: (n, 0) for n, ty in zip(fn["pnames"], fn["ptypes"]) if ty == "ptr"}
    inputs, writes, offsets = set(), set(), set()
    completed = {}
    forwarded = 0
    for (label,) in graph.tarjan(parents):
        preds = parents[label]
        known = set.intersection(*(completed[p] for p in preds)) if preds else set()
        for ins in blocks[label][:-1]:
            op = ins["op"]
            if op == "gep":
                delta = byte_delta(ins)
                if delta is None:
                    return None
                ptr = ins["base"]
            elif op in ("load", "store"):
                raw = ins["raw"]
                ty, val, ptr = extract.memory_operands(raw) or (None, None, None)
                if not integer(ty) or not raw.startswith(op + " i"):
                    return None
                if op == "store" and (ins["result"] or not values(val)):
                    return None
            elif (op == "call" and "site" not in ins) or supported(ins):
                continue
            else:
                return None
            if re.fullmatch(rf"@{extract.SYMBOL}", ptr or ""):
                root, offset = ptr, 0
            elif ptr in addresses:
                root, offset = addresses[ptr]
            else:
                return None
            if op == "gep":
                location = root, offset + delta
                addresses[ins["result"]] = location
                offsets.add(location)
            else:
                cell = root, offset, int(ty[1:])
                if op == "store":
                    writes.add(cell)
                    known.add(cell)
                elif cell in known:
                    forwarded += 1
                else:
                    inputs.add(cell)
        completed[label] = known
    if inputs or writes:
        roots = sorted({item[0] for item in inputs | writes | offsets})
        return dict(roots=roots, inputs=sorted(inputs), writes=sorted(writes), offsets=sorted(offsets),
                    forwarded=forwarded)


def layout(plan):
    def key(root):
        return f'({json.dumps(root[1:])}, {str(root.startswith("@")).lower()})'

    def location(root, off):
        return f"⟨{key(root)}, {off}⟩"

    def cells(items):
        return extract.lean_list(f"⟨{location(root, off)}, {bits}⟩" for root, off, bits in items)

    roots = extract.lean_list(map(key, plan["roots"]))
    offsets = extract.lean_list(location(*loc) for loc in plan["offsets"])
    return f"⟨{roots}, {cells(plan['inputs'])}, {cells(plan['writes'])}, {offsets}⟩"


def reader_uses(units, readers, use_layout):
    """Find ABI-matched direct sites even in callers with unrelated open paths."""
    uses = {}
    for unit in {u for u, _ in readers}:
        for caller, row in units[unit].items():
            calls = [(label, index, ins) for label, index, ins in extract.instructions(row["fn"])
                     if ins["op"] in ("call", "invoke", "callbr") and "site" not in ins]
            if len(calls) != len(row["calls"]):
                continue
            for (label, index, ins), (operand, sig, _) in zip(calls, row["calls"]):
                key = unit, ins.get("callee")
                if (key not in readers or ins["op"] != "call" or ins["indirect"]
                        or ins["operand"] != operand or not values(*ins["args"])
                        or sig != units[unit][key[1]]["abi"]
                        or (not use_layout and not integer(sig[1][0]))):
                    continue
                if use_layout:
                    # Distinct private roots cannot be supplied by one actual.
                    params = units[unit][key[1]]["fn"]["pnames"]
                    args = dict(zip(params, ins["args"]))
                    roots = [args.get(root, root) for root in readers[key][0]["roots"]]
                    if "null" in roots or len(set(roots)) != len(roots):
                        continue
                dst = "some " + json.dumps(ins["result"][1:]) if ins["result"] else "none"
                call = extract.lean_call(dict(ins, ret_ty=sig[1][0]))
                if sig[1][0] == "void":
                    call = call.replace("ret := some Ty.void }", "ret := none }")
                uses.setdefault(key, []).append((dict(caller=caller, block=label, index=index), dst, call))
    return uses


def reader_programs(units, readers, sites, order, render, use_layout=False):
    """Include only the transitive scalar definitions used by each reader.
    Keep the extra property local even when external linking is enabled."""
    uses = reader_uses(units, readers, use_layout)
    for (unit, name), (plan, calls) in readers.items():
        deps = set()
        todo = [key for _, _, key in calls]
        while todo:
            key = todo.pop()
            if key in deps:
                continue
            if key[0] != unit or key not in sites:
                break
            deps.add(key)
            todo.extend(target for _, _, target in sites[key])
        else:
            body = emit(units[unit][name]["fn"], calls)
            inputs = [(key[1], render(key), sites[key]) for key in sorted(deps, key=order.get)]
            yield (unit, name), dict(**plan, calls=len(calls)), body, inputs, uses.get((unit, name), [])


def replay_readers(programs, use_layout=False):
    """Report only after kernel replay of all function and site theorems."""
    header = ("import Solver.CallGraph.ObjectFrame\n" + HEADER +
              "open Solver.CallGraph.ObjectFrame Klean.Llvm.Symbolic.Reader\n")
    ns = "Klean.Llvm.Symbolic.Reader" + (".Fields" if use_layout else "")
    path, proof = ("FieldPath", "fieldPath") if use_layout else ("ReaderPath", "reader")
    site, invoke = ("FieldCall", "fieldCall") if use_layout else ("Invokes", "invoke")
    for batch in shards(programs, 16):
        code = header
        goals = []
        for i, ((_, name), plan, body, deps, _) in enumerate(batch):
            if use_layout:
                spec = f"{ns}.Layout := {layout(plan)}"
            else:
                base = json.dumps(plan["base"][1:])
                glob = str(plan["base"].startswith("@")).lower()
                spec = f"Plan := ⟨{base}, {glob}, {plan['fields']}⟩"
            code += module(i, deps)
            code += (f"namespace Unit{i}\n{body}\nend Unit{i}\n"
                     f"def plan{i} : {spec}\n")
            goals.append(f"unit{i} plan{i} Unit{i}.fn_{extract.lean_symbol(name)}")
        checks = []
        for goal, (_, plan, *_) in zip(goals, batch, strict=True):
            whole = f"checkWhole {goal}" if plan.get("writes") else "false"
            checks.append(f"#eval [{ns}.check {goal}, {whole}]\n")
        keep = evaluate(code + "".join(checks))
        accepted = []
        count = 0
        for i, (goal, row, (yes, closed)) in enumerate(zip(goals, batch, keep, strict=True)):
            if not yes:
                continue
            key, plan, _, _, uses = row
            code += (f"theorem checked_{i} : {ns}.check {goal} = true := "
                     "by decide +kernel\n"
                     f"theorem cert_{count} : {ns}.Returns {goal} ∧ "
                     f"{path} {goal} :=\n"
                     f"  ⟨{ns}.verified checked_{i}, {proof} checked_{i}⟩\n")
            count += 1
            output = None
            if closed:
                output = dict(forwarded_loads=plan["forwarded"], framed_sites=len(uses))
                cert = f"cert_{count}"
                code += (f"theorem {cert} : ClosedForProperty {goal} := "
                         "closeWhole (by decide +kernel)\n")
                count += 1
            for _, dst, call in uses:
                code += (f"theorem cert_{count} : {site} {goal} ({dst}) {call} :=\n"
                         f"  {invoke} checked_{i} rfl rfl rfl rfl (by decide +kernel)\n")
                count += 1
                if closed:
                    code += (f"theorem cert_{count} : FieldCallWith ({ns}.Written plan{i}) "
                             f"{goal} ({dst}) {call} :=\n"
                             f"  fieldCallWith {cert}.1 rfl rfl rfl rfl (by decide +kernel)\n")
                    count += 1
            record = dict(plan, sites=[info for info, _, _ in uses])
            record.pop("forwarded", None)
            accepted.append((key, record, output))
        if accepted:
            run_lean(code, count, MEMORY_MIB)
            yield from accepted


def solve(files, link=False):
    report = dict(property=PROPERTY, linked=link, functions=[])
    reasons = Counter()
    units, aliases = {}, {}
    for unit_name, path in files:
        text = path.read_text()
        units[unit_name] = dict(definitions(text))
        aliases[unit_name] = set(ALIAS.findall(text))
    sites, rejected, readers, fields = screen_all(
        units, aliases, exports(units, aliases) if link else {})
    edges = {key: sorted({t for _, _, t in found if t in sites}) for key, found in sites.items()}
    order = {key: i for i, key in enumerate(k for component in graph.tarjan(edges) for k in component)}
    rendered = {}

    def render(key):
        if key not in rendered:
            rendered[key] = emit(units[key[0]][key[1]]["fn"], sites[key])
        return rendered[key]

    pending = []
    for unit_name, unit in units.items():
        keys, colliding = program(unit_name, unit, sites, order)
        rejected.update((key, "link-name-collision") for key in colliding)
        if keys:
            pending.append((unit_name, [(key, render(key), sites[key]) for key in keys]))
    proposals = reader_programs(units, readers, sites, order, render)
    framed = {key: plan for key, plan, _ in replay_readers(proposals)}
    # Preserve the stronger, memory-identical result wherever it succeeds.
    remaining = {key: row for key, row in fields.items() if key not in framed}
    extra = reader_programs(units, remaining, sites, order, render, use_layout=True)
    outputs = {}
    for key, plan, output in replay_readers(extra, use_layout=True):
        framed[key] = plan
        if output is not None:
            outputs[key] = output
    report["mutable_memory_whole_certs"] = len(outputs)
    report["private_outputs"] = dict(
        property="Initializes", ClosedForProperty=len(outputs),
        theorem="Solver.CallGraph.ObjectFrame.closeWhole",
        with_forwarded_loads=sum(bool(o["forwarded_loads"]) for o in outputs.values()),
        framed_sites=sum(o["framed_sites"] for o in outputs.values()))
    report["private_readers"] = dict(conditional=len(framed),
                                     with_writes=sum(bool(p.get("writes")) for p in framed.values()),
                                     field_theorem="Solver.CallGraph.ObjectFrame.fieldPath",
                                     conditional_sites=sum(len(p["sites"]) for p in framed.values()),
                                     with_calls=sum(bool(p["calls"]) for p in framed.values()),
                                     theorem="Solver.CallGraph.ObjectFrame.reader")
    for (unit_name, name), reason in rejected.items():
        reasons[reason] += 1
        row = dict(unit=unit_name, name=name, status=reason)
        if (unit_name, name) in framed:
            row["private_reader"] = framed[unit_name, name]
        if (unit_name, name) in outputs:
            row["private_output"] = outputs[unit_name, name]
        report["functions"].append(row)
    closed = conditional = calling = sites_closed = 0
    for batch in shards(pending, 16):
        programs = [[(key[1], definition, found) for key, definition, found in rows]
                    for _, rows in batch]
        kept = select(programs)
        replay(programs, kept)
        for (unit_name, rows), names in zip(batch, kept):
            accepted = set(names)
            linked = imports(unit_name, [(key[1], found) for key, _, found in rows])
            for key, _, found in rows:
                if key[0] != unit_name:
                    continue
                name = key[1]
                status = "closed" if name in accepted else "not-closed"
                row = dict(unit=unit_name, name=name, status=status, calls=len(found))
                report["functions"].append(row)
                if name in accepted:
                    closed += 1
                    row["linked"] = name in linked
                    conditional += row["linked"]
                    calling += bool(found)
                    sites_closed += len(found)
                else:
                    reasons["not-closed"] += 1
    report["coverage"] = dict(Extracted=sum(map(len, units.values())), LocallyCertified=closed,
                              ConditionallyMachineVerified=closed,
                              ClosedForProperty=closed - conditional)
    report["closed_with_calls"] = calling
    report["closed_call_sites"] = sites_closed
    report["closed_over_linked_definitions"] = conditional
    report["rejected"] = dict(sorted(reasons.items()))
    return report


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    inputs = ap.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--work-dir", type=Path, help="snapshot of .ll translation units")
    inputs.add_argument("--ir", type=Path, help="one .ll translation unit")
    ap.add_argument("--link", action="store_true",
                    help="assume the snapshot is one link image and bind unique external calls")
    ap.add_argument("--json", type=Path)
    args = ap.parse_args(argv)
    files = ([(args.ir.name, args.ir)] if args.ir else
             [(p.relative_to(args.work_dir).as_posix(), p) for p in sorted(args.work_dir.rglob("*.ll"))])
    if not files:
        ap.error("no .ll files in input")
    report = solve(files, args.link)
    if args.json:
        args.json.write_text(json.dumps(report, indent=1))
    print(json.dumps({k: v for k, v in report.items() if k != "functions"}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
