"""Infer counter summaries over a snapshot of LLVM IR and replay them in Lean.

A declarative pack names the actions: `acquire` adds one to a counter,
`release` subtracts one and `requires` needs it to be positive. Nesting is
allowed. Other constant additions to a global counter declared by the pack
are weighted actions; any other uncovered write to it leaves no summary. So does
an LLVM instruction other than a load or a flag-only atomic AND/OR that
names such a counter, since it may
write it or let its address escape, and an assembly template that spells the
counter's symbol. Writes through a pointer obtained elsewhere
remain part of the premise below. For every function the search proposes an entry requirement, a peak,
the alternative net changes, the alternative constant outcomes and the heights of
each block. Lean checks
all of them on the projected call graph (`Solver.Resource.check`).

Indirect calls, unmatched assembly and functions without a definition in the
snapshot are assumed not to change the counter. The kinds are recorded
separately (`indirect`, `assembly`, `undefined`) and propagated through the
call graph, so the statistics can name the largest premise to discharge. That
assumption and the correspondence between IR and execution remain premises
of the theorem.
Rules with exclusions, conditional acquisition or per-object names are not
counters; functions using them, and their callers, receive no summary.

A compare-and-exchange which writes back the counter bits of a value read
earlier in the same invocation restores the counter saved at that read. It is
recognized only in the form `new = (x & flags) | (saved & ~flags)`, where
`saved` is the 64-bit read itself or its low 32 bits sign-extended, and only if
the block branches on its success flag. The restore happens on the success edge.
For the 32-bit form, restoring the low 32 bits sign-extends them, so the
restore is valid only while the saved counter stays below 2^31. No checked
bound proves that here, so a narrow restore records the
`narrow-restore-bound` assumption, marks the function open, and propagates to
its callers: such a function never acquires an unconditional restore
certificate.

A masked replacement may also keep the expected word's flags and write
its counter plus a literal delta. Success establishes equality to the
expected operand, including after a retry. The projection records the
no-wrap premise for nonzero deltas. Failure never changes the counter.

Acquire and release actions are projections of a whole-word add onto the bits
outside the flag mask. An instruction whose counter bits are not a low field of
its access width leaves no summary. The projection also needs every height to
stay within that field: for a summarized function entered at count B, this is
`B + peak <= counter_limit`, the narrowest field among the accepted adds.
`replayWord` states the summary on a word of that width under this premise. The
other replayed theorems count without a width, and net-only summaries claim no
peak, so neither states it about the machine word.

Under the same conditions on its result, a compare-and-exchange which writes
`(x & flags) | K` or the literal `K`, where `K` has no flag bits, sets the
counter to `K` on the success edge.

An add of a sign-extended i32 difference K - argument may be specialized
at a direct call with a literal i32. These graph nodes are not additional
functions. The unspecialized definition still has no summary.

Where a component of the call graph has no bounded height, or a summary has an
entry requirement or several net changes, blocks are copied per outcome of the
SSA values which more than one block branches on. Lean checks the copy against
the original blocks, definitions and branch arms (`checkSplits`), so the premise
is stated over the original graph. Distinct values are never related.

  python3 solver/flow/resource_tx.py --work-dir ir --pack pack.toml \\
      --out-dir out --json report.json
"""
import argparse
from collections import Counter, defaultdict, namedtuple
import json
from pathlib import Path
import re
import subprocess
import sys

import summary
from summary import extract, flow
from scc_summary import tarjan

ROOT = Path(__file__).resolve().parents[2]
PREFIX = {"acq": "acq", "rel": "rel", "req": "need"}
# Operations `extract.asm_selector` can name on a declared global.
ASM_OPS = ("Inc", "Dec", "Add", "Sub", "Xadd", "Cmpxchg", "And", "Or", "Read")
# A height which is a constant. A plain integer is a net change since entry.
Fixed = namedtuple("Fixed", "value")


def effects_of(rule, resource):
    """Counter actions of one pack rule, or None if the rule is not a counter."""
    acts = []
    for effect in rule:
        if not isinstance(effect, str):
            if effect["resource"] == resource:
                return None
            continue
        prefix, _, name = effect.partition(":")
        if "{" in name:
            return None
        if name != resource:
            continue
        if prefix not in PREFIX:
            return None
        acts.append(PREFIX[prefix])
    return acts


def primitive(kind, n):
    """Requirement, peak, net change and constant outcomes of one action."""
    return {"acq": (0, n, (n,), ()), "rel": (n, 0, (-n,), ()), "need": (1, 0, (0,), ())}[kind]


def counters(rules, resource):
    """Globals whose increment the pack declares to acquire the resource.

    A declared global with any rule that acquires or releases the resource gets
    its writes checked only if it is one of these, so other bindings are
    refused. Extra requirements on the increment do not change the binding.
    """
    changes = (f"acq:{resource}", f"rel:{resource}")
    bound = set()
    for key, role in rules.items():
        if key[0] != "asm_globals":
            continue
        # The role selects `asm.<role><Op>` rules.
        selected = {name[len(role):]: [e for e in rule if e in changes]
                    for (section, name), rule in rules.items()
                    if section == "asm" and name in {role + op for op in ASM_OPS}}
        if selected.get("Inc") == [changes[0]]:
            bound.add(key[1])
        elif any(selected.values()):
            raise ValueError(f"unsupported counter binding: {key[1]} changes {resource} "
                             "but its increment does not acquire it")
    return bound


def flag_masks(rules):
    """Bits each bound counter keeps as flags, from the pack's [flag_masks]."""
    return {key[1]: mask for key, mask in rules.items() if key[0] == "flag_masks"}


def update(site, selector, bound, flags):
    """Actions of an uncovered instruction on a bound counter, or None if its
    effect is not determined by the template and a constant operand."""
    op = selector[2] if selector[0] == "asm_globals" else None
    if op == "read":
        return []
    values = [re.fullmatch(r"i(\d+) (-?\d+)", o) for o in site["operands"]
              if not any(o.endswith(" @" + name) for name in bound)]
    if len(values) != 1 or not values[0] or op not in ("add", "sub", "xadd", "and", "or"):
        return None
    width, value = int(values[0][1]), int(values[0][2])
    if width not in (32, 64):
        return None
    # The literal acts on the counter only if the template names it as the
    # source, and the literal, the access and the memory operand share a width.
    suffix = "q" if width == 64 else "l"
    text = extract.asm_text(site).strip().lower().rstrip(";").strip()
    constraints = site["constraints"].split(",")
    slots = (constraints[0] == "=*m" and constraints[1:3] in (["re", "*m"], ["ri", "*m"])
             and text == f"{op}{suffix} $1, %gs:$0")
    if op == "xadd":
        # The source is a register, tied to the output.
        slots = constraints[:4] == ["=r", "=*m", "0", "*m"] and text == f"xadd{suffix} $0, %gs:$1"
    output = (op in ("and", "or") and constraints[:4] == ["=r", "=*m", "r", "*m"]
              and text == f"{op}{suffix} $2, %gs:$1")
    args = site["operands"]
    if (not (slots or output) or len(args) != 3 or args[0] != args[2]
            or not re.fullmatch(rf"ptr (?:nonnull )?elementtype\(i{width}\) @" +
                                re.escape(selector[1]), args[0])):
        return None
    if op in ("and", "or"):
        return [] if flags_only(op, width, value, flags) else None
    # LLVM prints an immediate as signed at its width: `i32 4294967295` is -1.
    value = (value + (1 << width - 1)) % (1 << width) - (1 << width - 1)
    value = -value if op == "sub" else value
    return [("acq" if value > 0 else "rel", abs(value))] if value else []


def written(site, selector, bound, flags):
    """Actions the instruction itself performs on a bound counter, or None."""
    if selector[0] == "asm_globals" and selector[1] in bound and selector[2] in ("inc", "dec"):
        return [("acq" if selector[2] == "inc" else "rel", 1)]
    return update(site, selector, bound, flags)


def flags_only(op, width, value, flags):
    counter = ((1 << width) - 1) & ~flags
    return value & counter == (counter if op == "and" else 0)


def atomic_flags(line, bound, flags, masks):
    """A literal whole-word RMW on a single named object, without offset."""
    match = re.fullmatch(
        rf"\s*%{extract.SYMBOL}\s*=\s*atomicrmw (?:volatile )?(and|or) ptr @({extract.SYMBOL}), "
        r"i64 (-?\d+) (?:monotonic|acquire|release|acq_rel|seq_cst)(?:, align \d+)?\s*", line)
    return (match and match[2] in bound
            and flags_only(match[1], 64, int(match[3]), flags | masks.get(match[2], 0)))


def counter_field(width, flags):
    """The largest counter value of a `width`-bit word, or None unless the bits
    outside `flags` form a nonempty low field. Only then is a whole-word add the
    same add on the projected counter (`Solver.Resource.counterField_add`)."""
    low = ((1 << width) - 1) & ~flags
    return low if low and not low & (low + 1) else None


def site_field(site, name, flags):
    """`counter_field` at the narrowest access this instruction makes to `name`."""
    # The mnemonic gives the access width; the memory operand must agree.
    text = extract.asm_text(site).strip().lower()
    suffix = re.match(r"(?:inc|dec|add|sub|xadd)([lq])\s", text)
    if not suffix:
        return None
    width = {"l": 32, "q": 64}[suffix[1]]
    types = {m[1] for o in site["operands"] if names_global(o, name)
             and (m := re.search(r"elementtype\(i(\d+)\)", o))}
    return counter_field(width, flags) if types == {str(width)} else None


def parameter_add(site, selector, fn, defs, bound):
    """Recognize addq(sext(K - parameter)) for literal direct calls only."""
    if (selector[0] != "asm_globals" or selector[1] not in bound or selector[2] != "add"
            or extract.asm_text(site).strip() != "addq $1, %gs:$0"
            or site["constraints"].split(",")[:3] != ["=*m", "re", "*m"]):
        return None
    args = site["operands"]
    if (len(args) != 3 or args[0] != args[2] or not args[1].startswith("i64 ")
            or not re.fullmatch(r"ptr (?:nonnull )?elementtype\(i64\) @" + re.escape(selector[1]), args[0])):
        return None
    ext = defs.get(args[1][4:], {})
    if ext.get("op") != "sext" or ext["from"] != "i32" or ext["to"] != "i64":
        return None
    sub = defs.get(ext["v"], {})
    if (sub.get("op") != "sub" or sub["ty"] != "i32" or not re.fullmatch(r"-?\d+", sub["lhs"])
            or sub["rhs"] not in fn["pnames"]):
        return None
    index = fn["pnames"].index(sub["rhs"])
    if fn["ptypes"][index] == "i32":
        return index, int(sub["lhs"])


def constant(text, value):
    """Whether an LLVM i64 literal has these bits."""
    return bool(re.fullmatch(r"-?\d+", str(text))) and (int(text) - value) % (1 << 64) == 0


def saved_read(new, defs, flags):
    """The SSA value whose counter bits `new` writes and whether it is narrow.

    Narrow means the saved value passes through a 32-bit round trip
    (`shl`/`ashr 32` or `trunc`/`sext` through `i32`), so its restore
    depends on the saved counter staying below 2^31.
    """
    def masked(name, mask):
        ins = defs.get(name, {})
        if ins.get("op") == "and" and ins["ty"] == "i64" and constant(ins["rhs"], mask):
            return ins["lhs"]

    top = defs.get(new, {})
    if not flags or top.get("op") != "or" or top["ty"] != "i64":
        return None
    for flag, value in ((top["lhs"], top["rhs"]), (top["rhs"], top["lhs"])):
        value = masked(value, ~flags)
        if masked(flag, flags) is None or value is None:
            continue
        ins = defs.get(value, {})
        low = defs.get(ins.get("lhs"), {})
        if (ins.get("op") == "ashr" and ins["rhs"] == "32" and low.get("op") == "shl"
                and low["rhs"] == "32" and low["ty"] == "i64"):
            return low["lhs"], True
        if ins.get("op") == "sext" and ins["from"] == "i32":
            cut = defs.get(ins["v"], {})
            if cut.get("op") == "trunc" and cut["from"] == "i64" and cut["to"] == "i32":
                return cut["v"], True
        return value, False


def written_constant(new, defs, flags):
    """The counter bits `new` writes, if they do not depend on any value."""
    def literal(text):
        # A full-word write sets the counter bits of the literal; flag bits
        # in it belong to the flags, so they are dropped, not rejected.
        if re.fullmatch(r"-?\d+", str(text)):
            value = int(text) % (1 << 64)
            return value & ~flags

    def flag_part(name):
        ins = defs.get(name, {})
        return bool(flags) and ins.get("op") == "and" and ins["ty"] == "i64" \
            and constant(ins["rhs"], flags)

    if literal(new) is not None:
        return literal(new)
    if flag_part(new):
        return 0
    top = defs.get(new, {})
    if top.get("op") == "or" and top["ty"] == "i64":
        for part, other in ((top["lhs"], top["rhs"]), (top["rhs"], top["lhs"])):
            if flag_part(part) and literal(other) is not None:
                return literal(other)
    return None


def exchange_delta(new, expected, defs, flags):
    """Only the comparison operand denotes the live word on success."""
    if not expected.startswith("%"):
        return None
    if new == expected:
        return 0

    def masked(name, mask):
        ins = defs.get(name, {})
        if (ins.get("op") == "and" and ins["ty"] == "i64"
                and constant(ins["rhs"], mask)):
            return ins["lhs"]

    low = (1 << 64) - 1 - flags
    if low <= 0 or low & (low + 1):
        return None
    if flags:
        top = defs.get(new, {})
        if top.get("op") != "or" or top["ty"] != "i64":
            return None
        a, b = top["lhs"], top["rhs"]
        if masked(a, flags) != expected:
            a, b = b, a
        if masked(a, flags) != expected:
            return None
        new = masked(b, low)
        if new == expected:
            return 0
    op = defs.get(new, {})
    if op.get("op") not in ("add", "sub") or op["ty"] != "i64":
        return None
    src, rhs = op["lhs"], op["rhs"]
    if (src != expected and masked(src, low) != expected) or not re.fullmatch(r"-?\d+", rhs):
        return None
    delta = int(rhs) if op["op"] == "add" else -int(rhs)
    return delta if -low <= delta <= low else None


def exchange_operands(site, selector, ty="i64"):
    """Verify the memory tie and the exact register roles before reading SSA operands."""
    if (selector[0] != "asm_globals" or selector[2] != "cmpxchg" or site["callbr"]
            or not re.fullmatch(r"\{\s*i8,\s*i64\s*\}", site["signature"])
            or site["constraints"].split(",")[:6] != ["={@ccz}", "={ax}", "=*m", "r", "1", "*m"]
            or extract.asm_text(site).strip().lower().rstrip(";").strip() != "cmpxchgq $3, %gs:$2"):
        return None
    args = site["operands"]
    ptr = rf"ptr (?:nonnull )?elementtype\({ty}\) @" + re.escape(selector[1])
    if len(args) != 4 or args[0] != args[3] or not re.fullmatch(ptr, args[0]):
        return None
    new, expected = [re.fullmatch(rf"i64 (%{extract.SYMBOL}|-?\d+)", o) for o in args[1:3]]
    if new and expected:
        return new[1], expected[1]


def write_of(ins, block, defs, bound, flags, masks=None):
    """Return the success action, saved value, label and any open premise.
    Branching on this exchange's success bit is mandatory."""
    site = ins["site"]
    selector = extract.asm_selector(site)
    operands = exchange_operands(site, selector)
    if not operands or selector[1] not in bound:
        return None
    new, expected = operands
    term = block[-1]
    if term["op"] != "cbr" or term["t"] == term["f"]:
        return None
    flag = defs.get(term["cond"], {})
    field = defs.get(flag.get("v"), {})
    if (flag.get("op") != "trunc" or flag["to"] != "i1" or field.get("op") != "extractvalue"
            or not field["raw"].endswith(f" {ins['result']}, 0")):
        return None
    # The write moves to the success edge, so no action may follow it here.
    after = block[next(k for k, other in enumerate(block) if other is ins) + 1:]
    if any("site" in i or i["op"] in ("call", "callbr") and i.get("callee") != "llvm.assume"
           for i in after):
        return None
    # Pack-declared flag bits count as flags, as elsewhere in the scan, so a
    # constant touching only those bits is still a counter constant.
    effective = flags | (masks or {}).get(selector[1], 0)
    value = written_constant(new, defs, effective)
    if value is not None:
        return ("set", value), None, term["t"], None
    delta = exchange_delta(new, expected, defs, effective)
    if delta is not None:
        action = ("acq" if delta >= 0 else "rel", abs(delta))
        return action, None, term["t"], "counter-no-wrap" if delta else None
    found = saved_read(new, defs, effective)
    if found is None:
        return None
    name, narrow = found
    read = defs.get(name, {})
    if "site" not in read or extract.asm_selector(read["site"]) != (
            "asm_globals", selector[1], "read") or read["site"]["signature"].split()[-1:] != ["i64"]:
        return None
    return ("restore", 0), name, term["t"], "narrow-restore-bound" if narrow else None


def exposes(line, names):
    """A non-assembly instruction, other than a load, naming one of the globals."""
    line = line.strip()
    if line.startswith((";", "#")) or extract.INLINE_ASM.search(line):
        return False
    if re.match(rf"(?:%{extract.SYMBOL}\s*=\s*)?load\s", line):
        return False
    return any(names_global(line, n) for n in names)


def names_global(text, name):
    """Compare the object each operand names, not its spelling."""
    return any(name == extract.global_name(symbol)
               for symbol in re.findall(rf"@({extract.SYMBOL})", text))


def template_names(site, names):
    """The assembler text itself spells one of the symbols, so the instruction
    may access it without any operand. `$` before a name is an operand prefix."""
    text = extract.asm_text(site)
    return any(re.search(rf"(?<![\w.]){re.escape(n)}(?![\w.$])", text) for n in names)


def scan(unit, path, rules, resource, flags=0, masks=None):
    """Keep the control flow, the ordered counter actions and the direct calls."""
    bound = counters(rules, resource)
    masks = flag_masks(rules) if masks is None else masks
    text = path.read_text()
    private_words = set(re.findall(r"^@([a-zA-Z_.$][\w.$]*) = (?:internal|private) global ptr ",
                                   text, re.MULTILINE)) - bound
    for fn in extract.iter_functions(text):
        name = fn["name"]
        if not name:
            raise ValueError(f"unrecognized definition in {unit}")
        row = dict(unit=unit, name=name, blocks=None, reason=None, open=False,
                   assumptions=set(),
                   local=bool(re.match(r"define\s+(?:internal|private)\s", fn["header"])))
        labels = {label: i for i, (label, _) in enumerate(fn["blocks"])}
        cfg = flow.cfg_of_fn(fn)
        if not labels or len(labels) != cfg["n"]:
            row["reason"] = "unsupported control flow"
            yield row
            continue
        if any(exposes(line, bound) and not atomic_flags(line, bound, flags, masks)
               for line in fn["body"]):
            row["reason"] = "unmodeled counter update"
            yield row
            continue
        defs = {i["result"]: i for _, b in fn["blocks"] for i in b if i.get("result")}
        writes = {}
        for k, (_, b) in enumerate(fn["blocks"]):
            for i in b:
                if "site" in i and (found := write_of(i, b, defs, bound, flags, masks)):
                    writes.setdefault(k, set()).add((id(i), found))
                    if found[0][0] in ("acq", "rel") and found[0][1]:
                        # `exchange_delta` has already required a low field.
                        name = extract.asm_selector(i["site"])[1]
                        field = counter_field(64, flags | masks.get(name, 0))
                        row["field"] = min(field, row.get("field", field))
        saved = {name for _, (act, name, _, _) in
                 ((k, w) for k, ids in writes.items() for _, w in ids) if name}
        if len(saved) > 1:
            # One frame holds one saved value.
            writes = {k: {(i, w) for i, w in ids if not w[1]} for k, ids in writes.items()}
            saved = set()
        row["assumptions"].update(w[3] for ids in writes.values() for _, w in ids if w[3])
        row["open"] = bool(row["assumptions"])
        blocks = []
        for k, (_, block) in enumerate(fn["blocks"]):
            term = block[-1] if block else {}
            op = term.get("op")
            targets = [term[k] for k in ("target", "t", "f", "default") if k in term]
            targets += list(term.get("other", []))
            targets += [dst for _, dst in term.get("cases", [])]
            if (op not in ("br", "cbr", "switch", "callbr", "ret", "unreachable")
                    or (op == "callbr" and "site" not in term)
                    or any(t.lstrip("%") not in labels for t in targets)
                    or any(i["op"] in ("extram", "invoke") for i in block)):
                row["reason"] = "unsupported control flow"
                break
            acts = []

            def additive(site, selector, found):
                """Whether these actions of one instruction project faithfully."""
                if selector[0] != "asm_globals" or selector[1] not in bound or not any(
                        kind in ("acq", "rel", "parameter") for kind, _ in found):
                    return True
                field = site_field(site, selector[1], flags | masks.get(selector[1], 0))
                if field is None:
                    return False
                row["field"] = min(field, row.get("field", field))
                return True

            for ins in block:
                if "site" in ins:
                    selector = extract.asm_selector(ins["site"])
                elif ins["op"] in ("call", "callbr"):
                    if ins["indirect"]:
                        row["assumptions"].add("indirect")
                        row["open"] = True
                        continue
                    selector = ("calls", ins["callee"])
                else:
                    continue
                if "site" in ins and template_names(ins["site"], bound):
                    row["reason"] = "unmodeled counter update"
                    break
                # Only the exact instruction write_of recognized for this
                # block is exempt; any other cmpxchg naming the counter
                # falls through to the rule/update checks below and is
                # rejected there, never silently dropped.
                if "site" in ins and id(ins) in {i for i, _ in writes.get(k, ())}:
                    continue
                rule = summary.lookup(selector, rules)
                if "site" in ins and selector[-1] == "cmpxchg":
                    # Only a distinct, locally defined pointer object qualifies.
                    # Aliases, mixed operands and unknown widths still fail.
                    if selector[1] in private_words and exchange_operands(ins["site"], selector, "ptr"):
                        row["assumptions"].add("assembly")
                        row["open"] = True
                        continue
                    row["reason"] = "unmodeled counter update"
                    break
                if ins.get("result") in saved:
                    acts.append(("save", 0))
                elif rule is not None:
                    found = effects_of(rule, resource)
                    if found is None:
                        row["reason"] = "rule is not a counter action"
                        break
                    found = [(a, 1) for a in found]
                    if "site" in ins:
                        # A rule names the effect of an instruction; it cannot
                        # override the write that the instruction performs.
                        name = next((n for n in bound if any(
                            names_global(o, n) for o in ins["site"]["operands"])), None)
                        if (name and [a for a in found if a[0] != "need"]
                                != written(ins["site"], selector, bound,
                                           flags | masks.get(name, 0))
                                or not additive(ins["site"], selector, found)):
                            row["reason"] = "unmodeled counter update"
                            break
                    acts += found
                elif "site" in ins:
                    if any(names_global(o, n) for o in ins["site"]["operands"] for n in bound):
                        name = next(n for n in bound if any(names_global(o, n)
                                                            for o in ins["site"]["operands"]))
                        found = update(ins["site"], selector, bound, flags | masks.get(name, 0))
                        if found is None and (param := parameter_add(ins["site"], selector, fn, defs, bound)):
                            found = [("parameter", param)]
                        if found is None or not additive(ins["site"], selector, found):
                            row["reason"] = "unmodeled counter update"
                            break
                        acts += found
                    else:
                        row["assumptions"].add("assembly")
                        row["open"] = True
                else:
                    inputs = zip(ins["arg_tys"], ins["args"])
                    literals = tuple((j, int(v)) for j, (ty, v) in enumerate(inputs)
                                     if ty == "i32" and re.fullmatch(r"-?\d+", str(v)))
                    acts.append(("call", (ins["callee"], literals)))
            if row["reason"]:
                break
            blocks.append(dict(acts=acts, succ=[], ret=op == "ret"))
        if not row["reason"]:
            for src, dst in cfg["edges"]:
                blocks[src]["succ"].append(dst)
            add_branches(blocks, fn["blocks"], labels)
            for src, ids in writes.items():
                for _, (action, _, target, _) in ids:
                    dest, new = labels[target.lstrip("%")], len(blocks)
                    succ = blocks[src]["succ"]
                    succ[succ.index(dest)] = new
                    added = dict(acts=[action], succ=[dest], ret=False)
                    if "arms" in blocks[0]:
                        blocks[src]["arms"] = [(new if j == dest else j, c) for j, c in blocks[src]["arms"]]
                        added.update(defs=[], test=None, arms=[(dest, None)])
                    blocks.append(added)
            if any(kind == "parameter" for b in blocks for kind, _ in b["acts"]):
                row["template"] = blocks
                row["reason"] = "unmodeled counter update"
            else:
                row["blocks"] = blocks
        yield row


def add_branches(blocks, source, labels):
    """Number the values which two blocks branch on. Record where each is
    defined and which outcome of it each arm needs."""
    conds = [b[-1]["cond"] if b and b[-1]["op"] == "cbr" else "" for _, b in source]
    uses = Counter(c for c in conds if c.startswith("%"))
    ids = {name: v for v, name in enumerate(sorted(c for c, n in uses.items() if n > 1))}
    if not ids:
        return
    for block, cond, (_, ins) in zip(blocks, conds, source):
        block["defs"] = sorted({ids[i["result"]] for i in ins if i.get("result") in ids})
        block["test"] = ids.get(cond)
        if cond in ids:
            block["arms"] = [(labels[ins[-1][side].lstrip("%")], (ids[cond], side == "t"))
                             for side in ("t", "f")]
        else:
            block["arms"] = [(j, None) for j in block["succ"]]


def split(blocks, limit=1024):
    """Copy blocks per known outcome. None if nothing is learned or too large."""
    live = [set() for _ in blocks]
    changed = True
    while changed:
        changed = False
        for b in reversed(range(len(blocks))):
            block = blocks[b]
            found = {block["test"]} - {None}
            for j, _ in block["arms"]:
                found |= live[j]
            found -= set(block["defs"])
            if found != live[b]:
                live[b], changed = found, True
    nodes = {(0, ()): 0}
    order, out = [(0, ())], []
    for b, facts in order:  # grows while iterating
        block = blocks[b]
        kept = {(v, x) for v, x in facts if v not in block["defs"]}
        succ = []
        for j, cond in block["arms"]:
            if cond and (cond[0], not cond[1]) in kept:
                continue
            known = kept | ({cond} if cond else set())
            node = j, tuple(sorted(f for f in known if f[0] in live[j]))
            if node not in nodes:
                if len(order) >= limit:
                    return None
                nodes[node] = len(order)
                order.append(node)
            succ.append(nodes[node])
        out.append(dict(acts=block["acts"], succ=sorted(set(succ)), ret=block["ret"]))
    if not any(facts for _, facts in order):
        return None
    return out, order


ALIAS_RE = re.compile(rf"^@({extract.SYMBOL})\s*=\s*([^\n]*?)\b(alias|ifunc)\s+[^,]*\([^)]*\),\s*ptr\s+@({extract.SYMBOL})(?:\s*,.*)?$")


def aliases_of(text):
    """Function aliases in one translation unit: name to (aliasee, is_local).

    Only a pointer to a function qualifies, so an alias to data leaves no
    entry. An `external` alias is a declaration whose aliasee is bound in
    another unit, so it is left out and calls to it stay assumed.
    """
    found = {}
    for line in text.splitlines():
        if (m := ALIAS_RE.match(line)) and m[3] == "alias":
            tokens = set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", m[2]))
            if tokens & {"external", "available_externally"}:
                continue
            found[m[1]] = (m[4], bool(tokens & {"internal", "private"}))
    return found


def resolve(rows, aliases=None):
    """Local linkage wins. Otherwise require a unique public definition.

    A call through a function alias carries the aliasee's summary. A local
    alias binds in its own unit only; a public alias may bind to any public
    definition of its final aliasee. A name with both public definitions and
    public aliases allows every candidate, as for functions today.
    """
    local, public = {}, defaultdict(list)
    for i, row in enumerate(rows):
        key = row["unit"], row["name"]
        if key in local:
            raise ValueError(f"duplicate definition: {key}")
        local[key] = i
        if not row["local"]:
            public[row["name"]].append(i)
    aliases = aliases or {}

    def resolve_alias(unit, name, seen=()):
        """Rows an alias in one unit may bind to, or None if not an alias."""
        if (unit, name) in seen or (unit, name) not in aliases:
            return [] if (unit, name) in seen else None
        target = aliases[(unit, name)][0]
        if (unit, target) in aliases:
            return resolve_alias(unit, target, seen + ((unit, name),))
        if (unit, target) in local and rows[local[(unit, target)]]["local"]:
            return [local[(unit, target)]]
        return sorted(set(public.get(target, [])))

    def resolve_call(unit, callee):
        """Rows a call may reach, or an empty list if it is assumed."""
        if (unit, callee) in aliases and aliases[(unit, callee)][1]:
            return resolve_alias(unit, callee) or []
        if (unit, callee) in local and rows[local[(unit, callee)]]["local"]:
            return [local[(unit, callee)]]
        found = set(public.get(callee, []))
        for (u, name), (_, is_local) in aliases.items():
            if name == callee and not is_local:
                found.update(resolve_alias(u, name) or [])
        return sorted(found)

    instances = {}

    def specialize(j, literals):
        # Keep the original definition blocked. Each instance is a separate
        # checked graph node, never a summary for arbitrary arguments.
        template = rows[j].get("template")
        if not template:
            return j
        if (j, literals) in instances:
            return instances[j, literals]
        values = dict(literals)
        blocks = []
        for b in template:
            acts = []
            for kind, value in b["acts"]:
                if kind == "parameter":
                    index, k = value
                    if index not in values:
                        return j
                    delta = (k - values[index] + 2**31) % 2**32 - 2**31
                    kind, value = ("acq" if delta >= 0 else "rel"), abs(delta)
                acts.append((kind, value))
            blocks.append(dict(b, acts=acts))
        instances[j, literals] = len(rows)
        rows.append(dict(rows[j], unit="*", origin=rows[j]["unit"], blocks=blocks,
                         reason=None, assumptions=rows[j]["assumptions"] | {"counter-no-wrap"}))
        return instances[j, literals]

    graph, choices = {}, {}
    for i, row in enumerate(rows):
        if i in graph:  # A choice already contains resolved edges.
            continue
        edges = set()
        for block in row["blocks"] or []:
            acts = []
            for kind, callee in block["acts"]:
                if kind != "call":
                    acts.append((kind, callee))
                    continue
                callee, literals = callee
                found = resolve_call(row.get("origin", row["unit"]), callee)
                if not found:
                    row["assumptions"].add("undefined")
                    row["open"] = True
                    continue
                j = found[0]
                if len(found) == 1 and rows[j]["name"] == callee:
                    j = specialize(j, literals)
                if len(found) > 1:
                    # Which definition is linked is unknown. Allow each of them.
                    if callee not in choices:
                        choices[callee] = len(rows)
                        rows.append(choice(callee, found))
                        graph[choices[callee]] = sorted(found)
                    j = choices[callee]
                acts.append(("call", j))
                edges.add(j)
            block["acts"] = acts
        graph[i] = sorted(edges)
    return graph


def choice(name, found):
    """A function which calls any one of several definitions and returns."""
    arms = [dict(acts=[("call", j)], succ=[], ret=True) for j in found]
    entry = dict(acts=[], succ=list(range(1, len(found) + 1)), ret=False)
    return dict(unit="*", name=name, blocks=[entry, *arms], reason=None, open=False,
                assumptions=set(), local=False)


def order(height):
    """Net changes first, then constants, then no saved height at all."""
    if height is None:
        return 2, 0
    return (1, height.value) if isinstance(height, Fixed) else (0, height)


def explore(blocks, summaries, limit):
    """Reachable block heights under the given callee summaries. A string names
    why there is no summary."""
    # A state is the present height and the saved height, if any.
    states = [set() for _ in blocks]
    states[0].add((0, None))
    todo = [(0, 0, None)]
    low = high = top = 0
    deltas, consts = set(), set()

    def bound(x, req=0, peak=0):
        """Account for running something with this requirement and peak at x."""
        nonlocal low, high, top
        if isinstance(x, Fixed):
            top = max(top, x.value + peak)
            return x.value >= req
        low, high = min(low, x - req), max(high, x + peak)
        return True

    while todo:
        b, h, m = todo.pop()
        block = blocks[b]
        now = {(h, m)}
        for kind, callee in block["acts"]:
            if kind == "save":
                now = {(x, x) for x, _ in now}
                continue
            if kind in ("restore", "set"):
                for x, saved in now:
                    bound(x)
                    if kind == "restore" and saved is None:
                        return "restore without a save"
                now = {(saved if kind == "restore" else Fixed(callee), saved)
                       for _, saved in now}
                continue
            req, peak, out, fixed = (summaries[callee] if kind == "call"
                                     else primitive(kind, callee))
            if not all([bound(x, req, peak) for x, _ in now]):
                return "release below a constant"
            now = {(Fixed(x.value + d) if isinstance(x, Fixed) else x + d, saved)
                   for x, saved in now for d in out} | {
                       (Fixed(v), saved) for _, saved in now for v in fixed}
            if len(now) > limit:
                return "unbounded height"
        for x, saved in now:
            bound(x)
            if block["ret"]:
                (consts if isinstance(x, Fixed) else deltas).add(
                    x.value if isinstance(x, Fixed) else x)
            for j in block["succ"]:
                if (x, saved) not in states[j]:
                    if len(states[j]) >= limit:
                        return "unbounded height"
                    states[j].add((x, saved))
                    todo.append((j, x, saved))

    def relative(x, m):
        return not isinstance(x, Fixed) and not isinstance(m, Fixed)

    return (-low, max(high, top + low), tuple(sorted(deltas)), tuple(sorted(consts))), [
        (sorted(x for x, m in s if m is None and relative(x, m)),
         sorted(p for p in s if p[1] is not None and relative(*p)),
         sorted((p for p in s if not relative(*p)), key=lambda p: (order(p[0]), order(p[1]))))
        for s in states]


def solve_component(members, blocks, summaries, limit):
    """Least summaries of one component, or the reason there are none."""
    current = dict(summaries)
    current.update((i, (0, 0, (), ())) for i in members)
    heights = {}
    for _ in range(limit + 2):
        changed = False
        for i in members:
            found = explore(blocks[i], current, limit)
            if isinstance(found, str):
                return found
            changed |= found[0] != current[i]
            current[i], heights[i] = found
        if not changed:
            return {i: current[i] for i in members}, heights
    return "no fixed point"


def no_weaker(new, old):
    """Every caller satisfied by `old` is satisfied by `new`."""
    return (new[0] <= old[0] and new[1] <= old[1] and set(new[2]) <= set(old[2])
            and set(new[3]) <= set(old[3]))


def infer(rows, graph, limit):
    """Callee components first. Recursion iterates from the empty summary."""
    summaries = {}
    for members in tarjan(graph):
        inside = set(members)
        bad = next((rows[i]["reason"] for i in members if rows[i]["reason"]), None)
        if not bad and any(j not in inside and rows[j]["reason"] for i in members for j in graph[i]):
            bad = "callee without summary"
        if not bad:
            blocks = {i: rows[i]["blocks"] for i in members}
            solved = solve_component(members, blocks, summaries, limit)
            if isinstance(solved, str) or any(s[0] or len(s[2]) > 1 for s in solved[0].values()):
                copies = {i: found for i in members
                          if "arms" in rows[i]["blocks"][0] and (found := split(blocks[i]))}
                if copies:
                    blocks.update((i, copy) for i, (copy, _) in copies.items())
                    refined = solve_component(members, blocks, summaries, limit)
                    if not isinstance(refined, str) and (
                            isinstance(solved, str) or refined[0] != solved[0]
                            and all(no_weaker(refined[0][i], solved[0][i]) for i in members)):
                        solved = refined
                        for i, (copy, origin) in copies.items():
                            rows[i]["split"] = rows[i]["blocks"], origin
                            rows[i]["blocks"] = copy
            if isinstance(solved, str):
                bad = solved
        if bad:
            for i in members:
                rows[i]["reason"] = rows[i]["reason"] or bad
            continue
        for i in members:
            summaries[i] = rows[i]["summary"] = solved[0][i]
            rows[i]["heights"] = solved[1][i]
        for i in members:
            rows[i]["assumptions"] |= set().union(
                *(rows[j]["assumptions"] for j in graph[i]), set())
            rows[i]["open"] = bool(rows[i]["assumptions"])
            rows[i]["active"] = any(
                kind != "call" or rows[j].get("active")
                for block in rows[i]["blocks"] for kind, j in block["acts"])
        # A member of a cycle is active when any member is.
        active = any(rows[i]["active"] for i in members)
        assumed = set().union(*(rows[i]["assumptions"] for i in members), set())
        for i in members:
            rows[i].update(active=active, open=bool(assumed), assumptions=set(assumed))


def infer_net(rows, graph, limit, blocked):
    """Requirement and net change for functions without a bounded summary.

    Peaks are fixed at zero, so recursion which holds the counter converges.
    Rows in `blocked` were rejected by the scan and are never summarized.
    """
    summaries = {}
    for members in tarjan(graph):
        inside = set(members)
        # `checkNet` tracks neither saved values nor constants, here or in a callee.
        if any(i in blocked for i in members) or any(
                j not in inside and j not in summaries for i in members for j in graph[i]) or any(
                kind in ("save", "restore", "set")
                for i in members for block in rows[i]["blocks"] for kind, _ in block["acts"]):
            continue
        if any("summary" in rows[i] for i in members):
            if all("summary" in rows[i] and not rows[i]["summary"][3] for i in members):
                summaries.update((i, (rows[i]["summary"][0], 0, rows[i]["summary"][2], ()))
                                 for i in members)
            continue
        summaries.update((i, (0, 0, (), ())) for i in members)
        heights = {}
        # A large component needs a round per link of its longest call chain.
        for _ in range(len(members) + limit + 2):
            changed = False
            for i in members:
                found = explore(rows[i]["blocks"], summaries, limit)
                if isinstance(found, str):
                    break
                (req, _, deltas, consts), heights[i] = found
                changed |= (req, 0, deltas, consts) != summaries[i]
                summaries[i] = req, 0, deltas, consts
            if isinstance(found, str) or not changed:
                break
        if isinstance(found, str) or changed:
            for i in members:
                del summaries[i]
            continue
        assumed = set().union(*(rows[j]["assumptions"] for i in members for j in [i, *graph[i]]))
        active = any(kind != "call" or (j not in inside and rows[j]["active"])
                     for i in members for block in rows[i]["blocks"] for kind, j in block["acts"])
        for i in members:
            rows[i].update(net=summaries[i][:3], heights=heights[i], open=bool(assumed),
                           assumptions=set(assumed), active=active)


def category(row):
    req, _, deltas, consts = row["summary"]
    if consts:
        return "constant outcome"
    if not deltas:
        return "no return"
    if deltas != (0,):
        return "nonzero net change"
    return "balanced, entry requirement" if req else "balanced, no requirement"


def integer(n):
    return str(n) if n >= 0 else f"({n})"


def ints(values):
    return "[" + ", ".join(map(integer, values)) + "]"


def pairs(values):
    return "[" + ", ".join(f"({integer(h)}, {integer(m)})" for h, m in values) + "]"


def height(h):
    if h is None:
        return "none"
    return f".abs {h.value}" if isinstance(h, Fixed) else f".rel {integer(h)}"


def fixed_states(values):
    def saved(m):
        return "none" if m is None else f"some ({height(m)})"

    return "[" + ", ".join(f"({height(h)}, {saved(m)})" for h, m in values) + "]"


def render_act(kind, callee, keys):
    if kind in ("need", "save", "restore"):
        return f".{kind}"
    return f".{kind} {keys[callee] if kind == 'call' else callee}"


def render_fn(row, keys):
    req, peak, deltas, consts = row["summary"] if "summary" in row else (*row["net"], ())
    blocks = ", ".join(
        f'⟨[{", ".join(render_act(*a, keys) for a in b["acts"])}], {b["succ"]}, '
        f'{str(b["ret"]).lower()}, {ints(h)}, {pairs(m)}, {fixed_states(f)}⟩'
        for b, (h, m, f) in zip(row["blocks"], row["heights"]))
    return f"⟨⟨{req}, {peak}, {ints(deltas)}, {ints(consts)}⟩, [{blocks}]⟩"


def closure(rows, roots):
    """`roots` and everything they call: the table `checkNet` needs."""
    seen, todo = set(roots), list(roots)
    while todo:
        for block in rows[todo.pop()]["blocks"]:
            for kind, j in block["acts"]:
                if kind == "call" and j not in seen:
                    seen.add(j)
                    todo.append(j)
    return {i: k for k, i in enumerate(sorted(seen))}


def render_net(rows, keys):
    """The separate table of functions whose summary claims no peak."""
    order, parts, proofs = list(keys), [], []

    def tree(lo, hi):
        if hi - lo == 1:
            return f"(.leaf {lo} {render_fn(rows[order[lo]], keys)})"
        mid = (lo + hi) // 2
        return f"(.fork {mid} {tree(lo, mid)}\n{tree(mid, hi)})"

    def split(lo, hi):
        if hi - lo <= 64:
            parts.append(f"def netPart{lo} : Tree := {tree(lo, hi)}")
            proofs.append(f"theorem netPass{lo} : checkNetPart netGraph netPart{lo} = true "
                          ":= by decide +kernel")
            return f"netPart{lo}", f"netPass{lo}"
        mid = (lo + hi) // 2
        a, ha = split(lo, mid)
        b, hb = split(mid, hi)
        return f"(.fork {mid} {a} {b})", f"(combineNet {mid} {ha} {hb})"

    graph, proof = split(0, len(order))
    return "\n".join([*parts, f"def netGraph : Tree := {graph}", *proofs,
                      f"theorem netChecked : checkNet netGraph = true := {proof}", """
open Solver.Core in
theorem netReplay {P : Platform} {f : Nat} {F : Fn} {B : Block}
    (hf : netGraph.lookup f = some F) (hb : F.blocks[0]? = some B)
    {c₀ : Nat} (req : F.sum.req ≤ c₀) (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Solver.Resource.State)
    (ledger : AllAssumptionsHold (residual netGraph M init read f B c₀)) :
    ContractSatisfied M init
      { contract read F.sum f B c₀ with post := fun m => NetSafe F.sum c₀ (read m) } :=
  verifiedNet netChecked hf hb req M init read ledger

run_meta do
  for name in [``netChecked, ``netReplay] do
    unless Klean.constantOk (← Lean.getEnv) name do
      throwError "counter proof check failed for {name}"
"""])


def handler(row):
    """`Resource.Nested.balanced` on a summary with an entry block."""
    req, _, deltas, consts = row["summary"]
    return bool(row["blocks"]) and req == 0 and all(d == 0 for d in deltas) and not consts


def field_width(rows):
    """Bits of the narrowest field among the accepted adds, or None."""
    return min((r["field"].bit_length() for r in rows if "field" in r), default=None)


def render(rows, keys, roots, net={}):
    def outcome(fact):
        return f"({fact[0]}, {str(fact[1]).lower()})"

    def original(block):
        arms = ", ".join(f'({j}, {f"some {outcome(c)}" if c else "none"})'
                         for j, c in block["arms"])
        return (f'⟨[{", ".join(render_act(*a, keys) for a in block["acts"])}], {block["defs"]}, '
                f'[{arms}], {str(block["ret"]).lower()}⟩')

    def copied(i):
        blocks, origin = rows[i]["split"]
        facts = ", ".join(f'({b}, [{", ".join(map(outcome, known))}])' for b, known in origin)
        return f'⟨{keys[i]}, [{", ".join(map(original, blocks))}], [{facts}]⟩'
    order = list(keys)
    parts, proofs = [], []

    def tree(lo, hi):
        if hi - lo == 1:
            return f"(.leaf {lo} {render_fn(rows[order[lo]], keys)})"
        mid = (lo + hi) // 2
        return f"(.fork {mid} {tree(lo, mid)}\n{tree(mid, hi)})"

    def split(lo, hi):
        if hi - lo <= 64:
            parts.append(f"def part{lo} : Tree := {tree(lo, hi)}")
            proofs.append(f"theorem pass{lo} : checkPart graph part{lo} = true := by decide +kernel")
            found = [k for k in range(lo, hi) if handler(rows[order[k]])]
            parts.append(f"def handlers{lo} : List Nat := {found}")
            proofs.append(f"theorem admit{lo} : handlers{lo}.all (Nested.admits graph) = true := "
                          "by decide +kernel")
            return f"part{lo}", f"pass{lo}", f"handlers{lo}", f"admit{lo}"
        mid = (lo + hi) // 2
        a, ha, x, hx = split(lo, mid)
        b, hb, y, hy = split(mid, hi)
        return (f"(.fork {mid} {a} {b})", f"(combine {mid} {ha} {hb})",
                f"({x} ++ {y})", f"(Nested.admitsAppend {hx} {hy})")

    graph, proof, handlers, admitted = split(0, len(order))
    root_thms, audit = [], ["replay", "handlersStart", "nestedReplay"]
    for name in sorted(roots):
        k = roots[name]
        root_thms += [
            f"theorem root{k}Req : (graph.lookup {k}).map (fun F => F.sum.req) = some 0 := by decide +kernel",
            f"""theorem root{k} {{F : Fn}} {{B : Block}} {{u : State}}
    (found : graph.lookup {k} = some F) (first : F.blocks[0]? = some B)
    (run : Steps graph (initial {k} B 0) u) : Safe F.sum 0 u := by
  have req : F.sum.req = 0 := by
    have h := root{k}Req
    rw [found] at h
    simpa using h
  exact sound checked found first (by omega) run"""]
        audit.append(f"root{k}")
    splits = ",\n".join(copied(i) for i in order if "split" in rows[i])
    # Adds project only while the count stays in the field, so the word-level
    # receipt states that headroom as a premise on each function's peak.
    width, word = field_width(rows[i] for i in keys), []
    if width:
        word = [f"theorem replayWord (f : Nat) : Word.Verified graph {width} f := "
                f"Word.replay checked {width} f"]
        audit.append("replayWord")
    source = "\n".join(["""import Solver.Resource.FlowLift
import Solver.Resource.Correlated
import Solver.Resource.Nested
import Solver.Resource.Net
import Solver.Resource.Word
import Solver.AxiomGate
open Solver.Resource
set_option maxRecDepth 100000
set_option maxHeartbeats 0""", *parts, f"def graph : Tree := {graph}", *proofs,
        f"theorem checked : check graph = true := {proof}",
        "theorem replay (f : Nat) : Verified graph f := verified checked f", *word,
        f"def splits : List Correlated.Split := [{splits}]",
        "theorem splitsChecked : Correlated.checkSplits graph splits = true := by decide +kernel",
        "theorem replayCorrelated (f : Nat) : Correlated.CorrelatedVerified graph splits f :=\n"
        "  Correlated.verified_correlated checked splitsChecked f",
        f"def handlers : List Nat := {handlers}",
        f"theorem admitted : handlers.all (Nested.admits graph) = true := {admitted}",
        *root_thms, f"""
theorem handlersStart (g : Nat) (m : g ∈ handlers) : ∃ G B, Nested.Handler graph g G B :=
  Nested.admits_handler (List.all_eq_true.mp admitted g m)

/- Which functions a machine starts as handlers is the premise `allowed`.
Executions here follow `graph`. Where `splits` is nonempty, that premise is
stronger than following the original blocks, which only `replayCorrelated`
covers, without nested handlers. -/
theorem nestedReplay (allowed : Nat → Prop) (f c₀ : Nat) (F : Fn) (B : Block)
    (found : graph.lookup f = some F) (first : F.blocks[0]? = some B) (req : F.sum.req ≤ c₀)
    (k : List State) (run : Nested.Steps graph allowed [initial f B c₀] k) :
    Nested.Safe graph f F B c₀ k :=
  Nested.sound checked found first req run

run_meta do
  for name in [{", ".join("``" + n for n in [*audit, "replayCorrelated"])}] do
    unless Klean.constantOk (← Lean.getEnv) name do
      throwError "resource summary audit failed: {{name}}"
"""])
    return source + (render_net(rows, net) if net else "")


def analyze(paths, rules, resource, limit, flags=0):
    rows, aliases = [], {}
    masks = flag_masks(rules)
    for unit, path in paths:
        rows += list(scan(unit, path, rules, resource, flags, masks))
        aliases.update({(unit, name): value
                        for name, value in aliases_of(path.read_text()).items()})
    graph = resolve(rows, aliases)
    blocked = {i for i, row in enumerate(rows) if row["reason"]}
    infer(rows, graph, limit)
    infer_net(rows, graph, limit, blocked)
    keys = {}
    for i, row in enumerate(rows):
        if "summary" in row:
            keys[i] = len(keys)
    return rows, keys


# Reasons set by `scan`, before any callee is consulted. A function with one
# of these fails on its own; callers inherit "callee without summary".
ROOT_CAUSES = {"unsupported control flow", "unmodeled counter update",
               "rule is not a counter action"}


def blockers(rows):
    """Root-cause blockers, largest blast radius first.

    Each entry names a defined function which fails on its own, with its
    reason and the number of defined functions left without a summary
    because they reach it through resolved calls. Choice rows for linked
    names and functions that already have a summary are not blockers and
    are not counted as affected.
    """
    # Reverse adjacency of resolved calls, built once. Synthetic choice rows
    # are traversed through but never counted as affected.
    callers = defaultdict(list)
    for src, row in enumerate(rows):
        for block in row["blocks"] or []:
            for kind, j in block["acts"]:
                if kind == "call":
                    callers[j].append(src)

    found = []
    for i, row in enumerate(rows):
        if row["unit"] == "*" or "summary" in row or row.get("reason") not in ROOT_CAUSES:
            continue
        seen = {i}
        stack = [i]
        affected = 0
        while stack:
            for src in callers.get(stack.pop(), ()):
                if src in seen:
                    continue
                seen.add(src)
                if rows[src]["unit"] != "*" and "summary" not in rows[src]:
                    affected += 1
                stack.append(src)
        found.append(dict(unit=row["unit"], name=row["name"], reason=row["reason"],
                          affected=affected))
    found.sort(key=lambda b: (-b["affected"], b["unit"], b["name"]))
    return found


def boolean_branches(fn):
    """Expose an i1 branch as a nonzero test to the linked walk matcher.

    Only the proposal view changes. All block indices, successors, updates
    and the original Flow certificate stay intact. In particular the release
    must still feed its original assume, truncation and conditional branch.
    """
    import linked_counter

    comparisons = {i["result"] for _, body in fn["blocks"] for i in body if i["op"] == "icmp"}
    blocks = []
    for label, body in fn["blocks"]:
        if body and body[-1]["op"] == "cbr" and body[-1]["cond"] not in comparisons:
            cond = body[-1]["cond"]
            if not (len(body) >= 5 and linked_counter.guarded(body, body[-5])):
                # A fresh key cannot alias an SSA name in the original unit.
                key = ("nonzero", label)
                test = dict(op="icmp", result=key, pred="ne", ty="i1", lhs=cond, rhs="0")
                body = [*body[:-1], test, dict(body[-1], cond=key)]
        blocks.append((label, body))
    return dict(fn, blocks=blocks)


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    inputs = ap.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--work-dir", type=Path, help="snapshot of .ll translation units")
    inputs.add_argument("--ir", type=Path, help="one .ll translation unit")
    ap.add_argument("--pack", type=Path, required=True)
    ap.add_argument("--resource", help="counter to analyze if the pack names several")
    ap.add_argument("--root", action="append", default=[], metavar="NAME",
                    help="entered with the counter at zero; fail if it requires more")
    ap.add_argument("--limit", type=int, default=16, help="most heights per block")
    ap.add_argument("--flag-mask", type=lambda s: int(s, 0), default=0,
                    help="counter bits that are flags, in addition to the pack's "
                         "[flag_masks]; and/or confined to them is no change")
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--json", type=Path)
    ap.add_argument("--propose-only", action="store_true", help="skip Lean replay")
    args = ap.parse_args()
    rules = summary.load_pack(args.pack)
    names = sorted({e.partition(":")[2] for key, rule in rules.items()
                    if key[0] in ("calls", "asm") for e in rule
                    if isinstance(e, str) and e.partition(":")[0] in ("acq", "rel")})
    resource = args.resource or (names[0] if len(names) == 1 else None)
    if resource not in names:
        ap.error(f"--resource must be one of {names}")
    paths = ([(args.ir.name, args.ir)] if args.ir else
             [(p.relative_to(args.work_dir).as_posix(), p)
              for p in sorted(args.work_dir.rglob("*.ll"))])
    rows, keys = analyze(paths, rules, resource, args.limit, args.flag_mask)
    if not keys:
        ap.error("no function has a summary")
    certified = [rows[i] for i in keys if rows[i]["unit"] != "*"]
    defined = [r for r in rows if r["unit"] != "*"]
    active = [r for r in certified if r["active"]]
    # A root is accepted only when one defined row carries it and its summary
    # requires nothing, so the replay can apply `sound` from counter zero.
    by_name = {name: [r for r in defined if r["name"] == name] for name in args.root}
    rejected = sorted(name for name, rs in by_name.items()
                      if len(rs) != 1 or "summary" not in rs[0] or rs[0]["summary"][0] != 0)
    accepted = {name: keys[next(i for i, r in enumerate(rows) if r is by_name[name][0])]
                for name in by_name if name not in rejected}
    args.out_dir.mkdir(parents=True, exist_ok=True)
    source = args.out_dir / "ResourceReplay.lean"
    unbounded = [i for i, r in enumerate(rows) if "net" in r]
    source.write_text(render(rows, keys, accepted, closure(rows, unbounded)))
    if not args.propose_only:
        subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true",
                        str(source.resolve())], cwd=ROOT, check=True)
    net = [rows[i] for i in unbounded if rows[i]["unit"] != "*"]
    by_kind = Counter(kind for r in certified for kind in r["assumptions"])
    active_by_kind = Counter(kind for r in active for kind in r["assumptions"])
    stats = dict(
        resource=resource, flag_mask=args.flag_mask, functions=len(defined), summarized=len(certified),
        # `replayWord` needs B + peak at most this for an entry count B.
        counter_limit=(1 << width) - 1 if (width := field_width(rows[i] for i in keys)) else None,
        split=sum("split" in r for r in certified),
        active=len(active), preserving=len(certified) - len(active),
        active_categories=dict(Counter(map(category, active))),
        without_assumed_callees=sum(not r["open"] for r in certified),
        interrupt_handlers=sum(handler(r) for r in certified),
        interrupt_handlers_without_assumed_callees=sum(
            handler(r) and not r["open"] for r in certified),
        active_without_assumed_callees=sum(not r["open"] for r in active),
        assumed_callees_by_kind=dict(sorted(by_kind.items())),
        active_assumed_callees_by_kind=dict(sorted(active_by_kind.items())),
        largest_assumed_premise=max(
            ((kind, count) for kind, count in by_kind.items()), key=lambda kv: (kv[1], kv[0]),
            default=None),
        unsummarized=dict(Counter(r["reason"] for r in defined if "summary" not in r)),
        unsummarized_blockers=blockers(rows),
        net_only=len(net),
        net_only_categories=dict(Counter(
            category(dict(summary=(*r["net"], ()))) for r in net if r["active"])),
        rejected_roots=rejected, replayed=not args.propose_only)
    if args.json:
        listing = [dict(key=k, unit=rows[i]["unit"], name=rows[i]["name"],
                        req=rows[i]["summary"][0], peak=rows[i]["summary"][1],
                        deltas=rows[i]["summary"][2], consts=rows[i]["summary"][3],
                        active=rows[i]["active"],
                        assumed_callees=rows[i]["open"], split="split" in rows[i],
                        assumptions=sorted(rows[i]["assumptions"]))
                   for i, k in keys.items() if rows[i]["unit"] != "*"]
        # Underflow freedom and net change only: these have no peak.
        unpeaked = [dict(unit=r["unit"], name=r["name"], req=r["net"][0], deltas=r["net"][2],
                         active=r["active"], assumed_callees=r["open"],
                         assumptions=sorted(r["assumptions"])) for r in net]
        args.json.write_text(json.dumps(
            dict(stats=stats, functions=listing, net_only=unpeaked), indent=1))
    print(json.dumps(stats))
    return 1 if rejected else 0


if __name__ == "__main__":
    sys.exit(main())
