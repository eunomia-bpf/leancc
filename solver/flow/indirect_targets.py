"""Field-sensitive proposals for the call graph checker.

A typed LLVM 'ptr @f' initializer is a symbolic relocation. The binding of
the selected definition to loaded bytes is a separate Lean obligation.
Untracked values mean top, never the empty set. Mutable globals require an
explicit ownership projection, including entry contents and interference.
"""
from collections import defaultdict, deque
from dataclasses import dataclass, field
import re

from summary import digest, extract, flow


@dataclass(frozen=True)
class ImportedTarget:
    """Resolve a relocation in the defining unit, even after a phi or select."""
    unit: str
    table: str
    module: str
    name: str


@dataclass(frozen=True)
class CallbackTarget:
    """A function address interpreted in the unit supplying the argument."""
    unit: str
    name: str


@dataclass(frozen=True)
class Targets:
    """Keep distinct initializer paths even when they name the same function.

    A path is (global, index, ...), or () for a bare function reference.
    Set union makes a repeated load of the same slot idempotent at CFG joins.
    """
    entries: frozenset[tuple[tuple, str | ImportedTarget | CallbackTarget]]
    updates: frozenset = frozenset()
    needs_ownership: bool = False

    @classmethod
    def single(cls, ref, path=(), *, needs_ownership=False):
        return cls(frozenset([(path, ref)]), needs_ownership=needs_ownership)

    @property
    def initial(self):
        return frozenset(ref for _, ref in self.entries)

    def ordered_initial(self, resolved):
        # Within each table, numeric field paths follow LLVM initializer order.
        # Bare alternatives use implementation order and precede table slots.
        slots = sorted((path, resolved[ref]) for path, ref in self.entries)
        return [index for _, index in slots]

    def union(self, other):
        if other is None:
            return None
        return Targets(self.entries | other.entries, self.updates | other.updates,
                       self.needs_ownership or other.needs_ownership)


def join(values):
    # Accumulate large dynamic arrays without copying each growing prefix.
    entries, updates, owned = set(), set(), False
    for value in values:
        if value is None:
            return None
        entries.update(value.entries)
        updates.update(value.updates)
        owned |= value.needs_ownership
    return Targets(frozenset(entries), frozenset(updates), owned) if entries else None


# Linkages whose definition may be replaced, merged or overridden at link time.
# Both plain and _odr forms are excluded conservatively so no interposable
# table is treated as final without whole-link verification.
INTERPOSABLE_LINKAGES = frozenset({
    "weak",
    "weak_odr",
    "linkonce",
    "linkonce_odr",
    "common",
    "extern_weak",
    "available_externally",
    "appending",
    "external",
})

LOCAL_LINKAGES = frozenset({"internal", "private"})

_GLOBAL_DEF_RE = re.compile(rf"(@{extract.SYMBOL})\s*=\s*([^=]*?)\b(constant|global|alias|ifunc)\s+(.*)")


def _prefix_tokens(prefix):
    return set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", prefix))


def _globals(text):
    for line in text.splitlines():
        if line.startswith("@") and (m := _GLOBAL_DEF_RE.match(line)):
            yield m, _prefix_tokens(m[2])


@dataclass
class FunctionSymbols:
    """Function imports, competing non-function exports and local alias edges."""
    declarations: set[tuple[str, str]] = field(default_factory=set)
    conflicts: set[str] = field(default_factory=set)
    aliases: dict[tuple[str, str], tuple[str, str]] = field(default_factory=dict)

    def alias_chain(self, unit, name, types):
        """Follow only exact, local pointer aliases of the requested scalar type."""
        chain = {}
        while (unit, name) in self.aliases:
            ty, target = self.aliases[unit, name]
            if name in chain or ty != types:
                return None
            chain[name] = target
            name = target
        return name, chain


def _global_index(units, symbols=None):
    """Collect imports and definitions in one pass, including conflicts with
    aliases, mutable storage and interposable definitions of any type."""
    seen, ambiguous = set(), set()
    declarations, definitions = defaultdict(list), {}
    for unit, text in units:
        if symbols is not None:
            for name in re.findall(rf"^declare [^@\n]*@({extract.SYMBOL})\(", text, re.M):
                symbols.declarations.add((unit, name))
        for m, tokens in _globals(text):
            name, _, kind, item = m.groups()
            if tokens & LOCAL_LINKAGES:
                if symbols is not None and kind == "alias" and tokens <= LOCAL_LINKAGES:
                    alias = re.fullmatch(rf"(.+ \(.*\)), ptr @({extract.SYMBOL})", item)
                    if alias:
                        symbols.aliases[unit, name[1:]] = alias.groups()
                continue
            if "external" not in tokens:
                if symbols is not None:
                    symbols.conflicts.add(name[1:])
                if name in seen:
                    ambiguous.add(name)
                seen.add(name)
            if kind != "constant" or tokens & {"thread_local", "addrspace", "externally_initialized"}:
                continue
            if "external" in tokens:
                ty, end = extract.read_ty(item, 0)
                suffix = item[end:].lstrip()
                if not suffix or suffix.startswith(","):
                    declarations[name].append((unit, ty))
            elif not tokens & INTERPOSABLE_LINKAGES and "ptr @" in item:
                definitions[name] = (unit, m[0])
    return frozenset(ambiguous), declarations, definitions


def ambiguous_globals(texts):
    """Return non-local global names defined in more than one translation unit."""
    return _global_index(enumerate(texts))[0]


def target_layout(text):
    return re.findall(r"^target (?:datalayout|triple) = .+$", text, re.M)


_TYPE_REF = re.compile(rf"%({extract.SYMBOL})")


def _same_types(defined, declared, left, right):
    """Compare table types modulo module-local names, following each field.

    Keep all syntax between references exact, including packing, array bounds
    and address spaces. A cycle of by-value fields has no finite layout.
    """
    pending = [(defined, declared, False)]
    active, checked = set(), set()
    while pending:
        a, b, leaving = pending.pop()
        pair = a, b
        if leaving:
            active.remove(pair)
            checked.add(pair)
            continue
        if pair in checked:
            continue
        if pair in active or not a or not b or "opaque" in pair:
            return False
        lhs, rhs = _TYPE_REF.split(a), _TYPE_REF.split(b)
        # Only quoted identifiers can contain strings in this subset.
        if lhs[::2] != rhs[::2] or any('"' in part for part in lhs[::2]):
            return False
        active.add(pair)
        pending.append((a, b, True))
        for x, y in zip(lhs[1::2], rhs[1::2]):
            pending.append((left.get(x), right.get(y), False))
    return True


def table_imports(units):
    """Match explicit external constant declarations to unique strong definitions.

    Keep the defining module digest even for a unit containing only data.
    This makes the imported initializer part of the caller's summary cache key.
    """
    symbols = FunctionSymbols()
    ambiguous, declarations, definitions = _global_index(units.items(), symbols)
    schemas, sources = {}, {}
    imports = defaultdict(list)

    def schema(unit):
        if unit not in schemas:
            text = units[unit]
            schemas[unit] = target_layout(text), dict(extract.parse_types(text))
        return schemas[unit]

    for name in (declarations.keys() & definitions.keys()) - ambiguous:
        source, line = definitions[name]
        roots, slots, _ = initializers(line, set())
        layout, types = schema(source)
        if source not in sources:
            sources[source] = digest(units[source])
        module = sources[source]
        qualified = {}
        for key, value in slots.items():
            target, = value.initial
            qualified[key] = Targets.single(ImportedTarget(source, name, module, target), key)
        for unit, ty in declarations[name]:
            other_layout, other_types = schema(unit)
            if layout == other_layout and _same_types(roots.get(name), ty, types, other_types):
                imports[unit].append((name, ty, qualified))
    return ambiguous, imports, symbols


def initializers(text, owned, ambiguous=frozenset(), imports=(), *, nulls=None):
    """Index nested aggregates by typed field path, retaining unknown leaves.

    Rejects interposable linkages (weak, linkonce, common, extern_weak,
    available_externally, appending and _odr forms) and non-local tables whose
    symbol has multiple non-local definitions across translation units.
    """
    roots, slots, mutable = {}, {}, set()
    for name, ty, entries in imports:
        roots[name] = ty
        slots.update(entries)

    def visit(item, key, protected):
        ty, pos = extract.read_ty(item, 0)
        value = item[pos:].strip()
        if value.startswith("<{") and value.endswith("}>"):
            value = value[1:-1]
        if value.startswith(("[", "{")) and value.endswith(("]", "}")):
            for i, part in enumerate(extract.split_top(value[1:-1])):
                visit(part.strip(), (*key, i), protected)
        elif ty == "ptr" and value == "null" and not protected and nulls is not None:
            nulls.add(key)
        elif ty == "ptr" and re.fullmatch(rf"@{extract.SYMBOL}", value):
            slots[key] = Targets.single(value[1:], key, needs_ownership=protected)
            if protected:
                mutable.add(key)

    for line in text.splitlines():
        if not line.startswith("@") or "ptr @" not in line:
            continue
        m = _GLOBAL_DEF_RE.match(line)
        if not m or m[3] not in ("constant", "global"):
            continue
        tokens = _prefix_tokens(m[2])
        if tokens & (INTERPOSABLE_LINKAGES | {"externally_initialized", "addrspace", "thread_local"}):
            continue
        is_local = bool(tokens & LOCAL_LINKAGES)
        if not is_local and m[1] in ambiguous:
            continue
        if m[3] == "global" and m[1][1:] not in owned:
            continue
        item = extract.split_top(m[4])[0].strip()
        roots[m[1]] = extract.read_ty(item, 0)[0]
        visit(item, (m[1],), m[3] == "global")
    return roots, slots, mutable


def addresses(ins, roots, slots, nulls=()):
    """A dynamic array index selects the same field in every record.
    Missing initializers are top, including holes in just one record."""
    base, ty = ins["base"], ins["elem"]
    steps = [v for _, v in ins["steps"]]
    if roots.get(base) != ty or not steps or steps[0] != "0":
        return None
    if len(steps) >= 2 and steps[1].startswith("%") and all(i.isdigit() for i in steps[2:]):
        array = re.fullmatch(r"\[(\d+) x (.+)\]", ty)
        if array and int(array[1]) <= len(slots) + len(nulls):
            path = tuple(map(int, steps[2:]))
            return [(base, i, *path) for i in range(int(array[1]))]
    if all(i.isdigit() for i in steps[1:]):
        return [(base, *(int(i) for i in steps[1:]))]
    return None


def byte_field(ins, base):
    if (ins.get("op") == "gep" and ins.get("base") == base and ins["elem"] == "i8"
            and len(ins["steps"]) == 1 and not ins.get("addrspace")):
        ty, offset = ins["steps"][0]
        if ty == "i64" and offset.isdigit() and int(offset) < 1 << 63:
            return int(offset)


def slot_offset(layout, roots, key):
    """Translate an initializer path using allocation strides and ABI padding."""
    if not key or key[0] not in roots:
        return None
    return layout.fixed_gep(roots[key[0]], [("i64", "0"), *(("i32", str(i)) for i in key[1:])])


def nonnull_edge(block, dst, defs):
    """A true conjunction implies both operands. Never refine a shared edge."""
    term = block[-1]
    if term["op"] != "cbr" or term["t"] == term["f"]:
        return set()
    positive = term["t"] == "%" + dst
    todo, seen, result = [term["cond"]], set(), set()
    while todo:
        name = todo.pop()
        if name in seen or name not in defs:
            continue
        seen.add(name)
        ins = defs[name]
        if positive and ins["op"] == "and" and ins["ty"] == "i1":
            todo.extend((ins["lhs"], ins["rhs"]))
        if (ins["op"] == "icmp" and ins["ty"] == "ptr" and ins["rhs"] == "null"
                and ins["pred"] == ("ne" if positive else "eq")):
            result.add(ins["lhs"])
    return result


def points_to(fn, tables, layout=None, nulls=frozenset()):
    """Forward worklist with simultaneous phi on incoming edges.

    A store to an owned slot extends the permitted replacements. Calls,
    unclassified writes and alias uncertainty kill mutable memory facts,
    but cannot retroactively change a previously loaded SSA register.
    """
    roots, slots, mutable = tables
    blocks = fn["blocks"]
    if not blocks or not any(i.get("indirect") for _, b in blocks for i in b):
        return {}
    labels = {name: n for n, (name, _) in enumerate(blocks)}
    if len(labels) != len(blocks):
        return {}
    successors = [[] for _ in blocks]
    for src, dst in flow.cfg_of_fn(fn)["edges"]:
        successors[src].append(dst)
    pointers, defs, offsets = {}, {}, {}

    def project(ins):
        direct = addresses(ins, roots, slots, nulls)
        if direct is not None or layout is None or ins.get("addrspace") or ins.get("vector"):
            return direct
        # Clang can fold a typed path into a byte GEP, including a second
        # GEP off a dynamically selected record. Do not cross a record edge.
        if ins["elem"] != "i8" or len(ins["steps"]) != 1:
            return None
        delta = layout.fixed_gep("i8", ins["steps"])
        base = ins["base"]
        paths = [(base,)] if base in roots else pointers.get(base)
        if delta is None or not paths:
            return None
        hits = []
        for path in paths:
            root = path[0]
            if root not in offsets:
                offsets[root] = {slot_offset(layout, roots, k): k
                                 for k in slots.keys() | nulls if k[0] == root}
            start = slot_offset(layout, roots, path)
            key = offsets[root].get(start + delta) if start is not None else None
            if not key or key[:len(path)] != path:
                return None
            hits.append(key)
        return hits

    for _, block in blocks:
        if not block or block[-1]["op"] not in ("ret", "br", "cbr", "switch", "unreachable"):
            return {}
        for ins in block:
            if ins.get("result"):
                defs[ins["result"]] = ins
            if ins["op"] == "gep":
                pointers[ins["result"]] = project(ins)

    # A pointer to an aggregate can be loaded directly at offset
    # zero. Only descend through field zero, never skip an unknown slot.
    first = {}
    for key in slots:
        prefix = key
        while prefix[-1] == 0:
            prefix = prefix[:-1]
            first[prefix] = key

    def paths(addr):
        if addr in roots:
            return [(addr,)]
        if addr.startswith("getelementptr"):
            m = re.fullmatch(r"getelementptr( inbounds)? \((.*)\)", addr)
            if m:
                gep = extract.parse_one_insn("getelementptr " + m[2])
                return project(gep)
        return pointers.get(addr)

    def locate(addr):
        return [first.get(k, k) for k in paths(addr) or ()]

    def value(env, operand):
        if re.fullmatch(rf"@{extract.SYMBOL}", operand):
            return Targets.single(operand[1:])
        return env.get(operand)

    # Recover a sparse immutable column only on a non-null edge for the
    # very register loaded. Missing, mutable and non-pointer leaves stay top.
    guarded = {}
    for reg, ins in defs.items():
        if ins["op"] != "load" or not nulls:
            continue
        parts = extract.split_top(ins["raw"])
        if len(parts) < 2 or parts[0] != "load ptr" or not parts[1].strip().startswith("ptr "):
            continue
        keys = locate(parts[1].strip()[4:])
        if any(k in nulls for k in keys) and not mutable.intersection(keys):
            if fact := join(slots.get(k) for k in keys if k not in nulls):
                guarded[reg] = fact

    incoming = {0: {k: slots[k] for k in mutable}}
    pending = deque([0])
    result = {}
    while pending:
        b = pending.popleft()
        label, block = blocks[b]
        state = incoming[b].copy()
        for index, ins in enumerate(block):
            op, dest = ins["op"], ins.get("result")
            if op == "phi":
                continue
            if ins.get("indirect"):
                result[b, index] = value(state, ins["operand"])
            fact = None
            if op == "select" and ins["ty"] == "ptr":
                fact = join(value(state, ins[k]) for k in ("t", "f"))
            elif op == "load":
                parts = extract.split_top(ins["raw"])
                if len(parts) > 1 and parts[0] == "load ptr" and parts[1].strip().startswith("ptr "):
                    keys = locate(parts[1].strip()[4:])
                    fact = join(state.get(k) if k in mutable else slots.get(k) for k in keys or [])
            elif mutable and op in ("store", "call", "call_asm", "extram", "atomicrmw", "cmpxchg"):
                parts = extract.split_top(ins["raw"]) if op == "store" else []
                if (len(parts) > 1 and parts[0].startswith("store ptr ")
                        and parts[1].strip().startswith("ptr ")):
                    keys = locate(parts[1].strip()[4:])
                    new = value(state, parts[0][10:])
                    if keys and new and all(k in mutable for k in keys):
                        replacements = new.initial | new.updates
                        for k in keys:
                            if k in state:
                                old = state[k]
                                state[k] = Targets(old.entries, old.updates | replacements, True)
                        continue
                for k in mutable:
                    state.pop(k, None)
            if dest:
                if fact:
                    state[dest] = fact
                else:
                    state.pop(dest, None)
        for dst in successors[b]:
            edge = state.copy()
            if guarded:
                for reg in nonnull_edge(block, blocks[dst][0], defs) & guarded.keys():
                    edge[reg] = guarded[reg]
            for phi in blocks[dst][1]:
                if phi["op"] != "phi":
                    break
                pred = fn["entry_slot"] if b == 0 and fn["entry_slot"] else "%" + label
                operands = [v for v, src in phi["incoming"] if src == pred]
                fact = value(state, operands[0]) if len(operands) == 1 else None
                if fact:
                    edge[phi["result"]] = fact
                else:
                    edge.pop(phi["result"], None)
            if dst in incoming:
                old = incoming[dst]
                edge = {k: old[k].union(edge[k]) for k in old.keys() & edge.keys()}
                if edge == old:
                    continue
            incoming[dst] = edge
            pending.append(dst)
    return result


def callback_arms(fn, ins, definitions):
    """Return (value, null replacement) for each incoming SSA alternative.

    For a pointer default idiom, a literal null flowing in through a wrapper
    selects the other arm. Keep that arm even for a known non-null actual.
    Other null, poison and missing operands are never function addresses.
    """
    if ins.get("ty") != "ptr":
        return []
    if ins["op"] == "phi":
        import forward

        label = next(b for b, _, item in extract.instructions(fn) if item is ins)
        expected = set()
        for i, (src, block) in enumerate(fn["blocks"]):
            if not block or block[-1]["op"] not in forward.TERMS:
                return []
            if label in forward.edges(block[-1]):
                expected.add(fn["entry_slot"] if not i and fn["entry_slot"] else "%" + src)
        if sorted(expected) != sorted(src for _, src in ins["incoming"]):
            return []
        return [(v, None) for v, _ in ins["incoming"]]
    if ins["op"] != "select":
        return []
    a, b = ins["t"], ins["f"]
    test = definitions.get(ins["cond"], {})
    if (test.get("op") == "icmp" and test["ty"] == "ptr" and
            test["pred"] in ("eq", "ne") and test["rhs"] == "null"):
        default, value = (a, b) if test["pred"] == "eq" else (b, a)
        if test["lhs"] == value and re.fullmatch(rf"@{extract.SYMBOL}", default):
            return [(default, None), (value, default)]
    return [(a, None), (b, None)]


def installations(units):
    """Find null slots with exactly one syntactic installer, never a
    replacement or publication. Even a matching slot requires a load guard.
    Reject duplicate names across units instead of merging local objects."""
    names = {m[1] for text in units.values() for m, tokens in _globals(text)
             if m[3] == "global" and m[4].split(",")[0] == "ptr null"
             and tokens & {"internal", "private", "hidden"}}
    if not names:
        return {}
    definitions, stores, loads = {}, {}, defaultdict(set)
    declarations, rejected = defaultdict(set), set()
    refs = re.compile(rf"@{extract.SYMBOL}")
    for unit, text in units.items():
        for line in text.splitlines():
            if "@" not in line or line.startswith("!") or line.lstrip().startswith("#"):
                continue
            for name in refs.findall(line):
                if name not in names or name in rejected:
                    continue
                lhs = re.escape(name)
                definition = re.match(rf"^{lhs} = (internal|private|hidden) (?:local_unnamed_addr )?"
                                      r"global ptr null(?:,|$)", line)
                if definition and name not in definitions:
                    definitions[name] = unit, definition[1] == "hidden"
                elif re.match(rf"^{lhs} = external hidden (?:local_unnamed_addr )?global ptr(?:,|$)", line):
                    declarations[name].add(unit)
                elif re.match(rf"\s*%{extract.SYMBOL} = load ptr, ptr {lhs}(?:,|$)", line):
                    loads[name].add(unit)
                elif name not in stores and (m := re.match(
                        rf"\s*store ptr @({extract.SYMBOL}), ptr {lhs}(?:,|$)", line)):
                    stores[name] = CallbackTarget(unit, m[1])
                else:
                    rejected.add(name)
    result = {}
    for name in (definitions.keys() & stores.keys() & loads.keys()) - rejected:
        unit, hidden = definitions[name]
        uses = loads[name] | {stores[name].unit}
        external = uses - {unit}
        if external and (not hidden or not external.issubset(declarations[name])):
            continue
        if all(target_layout(units[u]) == target_layout(units[unit]) for u in uses):
            for u in loads[name]:
                result[u, name] = stores[name]
    return result


# Search reads the proposed widths once. The final declarations independently
# reduce the file literal, decode every accepted edge and bind all data reads.
LINKED_SCAN = r"""
import Solver.Certificate.LinkedFlow
open Solver.Binary Solver.Certificate.LinkedFlow
def main (args : List String) : IO Unit := do
  let [file, lengths] := args | throw (IO.userError "expected ELF and widths")
  let raw ← IO.FS.readBinFile file
  let widths ← IO.FS.readBinFile lengths
  let mut output := ""
  for i in [:widths.size] do
    let n := widths[i]!.toNat - 65
    if n == 0 then continue
    let pc := BASE + i
    let bs := (raw.extract (OFFSET+i) (OFFSET+i+n)).data.toList
    let some ins := Solver.Binary.decode bs | continue
    let nr := BitVec.ofNat 64 (pc+n)
    let target := fun k : X86.Val => (nr+k).toNat
    let kind := match ins with
      | .trap => "end"
      | .user u => match u.op with
        | .call (.indirect (.mem ea)) =>
          if ea.ripRel && ea.seg.isNone then s!"slot {target ea.disp}"
          else match ea.base, ea.index, ea.scale with
            | some b, some _, .s8 => s!"indexed {b.index.val} {ea.disp.toNat}"
            | _, _, _ => "unknown"
        | .lea .q d ea =>
          if d == X86.GPR.rsp then "end"
          else if ea.ripRel then s!"base {d.index.val} {target ea.disp}" else "next"
        | .call (.indirect _) => "unknown"
        | _ => match classify u.op with
          | some (.call d) => s!"call {target d}"
          | some (.branch _ d) => s!"branch {target d}"
          | some (.jump d) => s!"jump {target d}"
          | some .ret => "ret"
          | some (.plain d a) => if decide (d ≠ X86.GPR.rsp) && a.valid then "next" else "end"
          | _ => "end"
    output := output ++ s!"{pc} {kind}\n"
    if output.utf8ByteSize > 8192 then
      IO.print output
      output := ""
  IO.print output
"""


def installed_fields(units, rows):
    """Index complete phi stores and same-unit parameter loads.

    These are candidates, not resolved targets. Nothing here shows that the
    installer ran, that it wrote this receiver, or that the field was not
    overwritten, so the consuming site stays ownership-bound.
    """
    by_unit = defaultdict(dict)
    for i, row in enumerate(rows):
        by_unit[row["unit"]][row["name"]] = i
    for unit, text in units.items():
        if not re.search(r"= phi ptr \[ @", text):
            continue
        ids = by_unit[unit]
        groups = defaultdict(list)
        readers = []
        for fn in extract.iter_functions(text):
            i = ids[fn["name"]]
            defs = {ins["result"]: ins for _, _, ins in extract.instructions(fn) if ins.get("result")}
            params = {v for v, ty in zip(fn["pnames"], fn["ptypes"]) if ty == "ptr"}

            def offset(addr):
                gep = defs.get(addr, {})
                base = gep.get("base")
                if base in params:
                    return byte_field(gep, base)

            for _, _, ins in extract.instructions(fn):
                if ins["op"] != "store" or not (args := extract.memory_operands(ins["raw"])):
                    continue
                ty, value, addr = args
                phi = defs.get(value, {})
                off = offset(addr)
                if ty != "ptr" or off is None or phi.get("op") != "phi" or phi["ty"] != "ptr":
                    continue
                names = [v[1:] for v, _ in phi["incoming"] if v.startswith("@")]
                if len(names) != len(phi["incoming"]) or not names or any(n not in ids for n in names):
                    continue
                targets = [ids[n] for n in names]
                abi = rows[targets[0]]["abi"]
                if abi and all(rows[j]["local"] and rows[j]["abi"] == abi for j in targets):
                    groups[off].append((abi, i, value[1:], targets))
            for ordinal, site in enumerate(rows[i]["sites"]):
                if not site["indirect"] or site["targets"] or not site.get("call_abi"):
                    continue
                load = defs.get(site["operand"], {})
                if load.get("op") != "load" or not (parts := extract.memory_operands(load["raw"])):
                    continue
                off = offset(parts[2])
                if (parts[0] == "ptr" and off is not None and site["args"]
                        and site["args"][0] == defs[parts[2]]["base"]):
                    readers.append((i, ordinal, off, site["call_abi"]))
        for i, ordinal, off, abi in readers:
            matches = [(w, reg, js) for sig, w, reg, js in groups[off] if sig == abi]
            if len(matches) == 1:
                writer, reg, targets = matches[0]
                yield i, ordinal, writer, reg, off, targets


def relocation_slots(obj, image, rows, candidates=()):
    """Match complete columns against ELF64 x86-64 absolute RELA records.

    An ET_REL section symbol plus addend is common for local functions.
    Check both section and offset, then re-read the linked virtual slot.
    Symbol discovery never supplies a missing SSA edge or an ABI match.
    """
    import struct

    def index(raw, kinds):
        if raw[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<HH", raw, 16) not in kinds:
            raise ValueError("expected little-endian x86-64 ELF")
        start, = struct.unpack_from("<Q", raw, 40)
        stride, count = struct.unpack_from("<HH", raw, 58)
        if stride != 64 or start + count * stride > len(raw):
            raise ValueError("invalid section table")
        sections = [struct.unpack_from("<II4QIIQQ", raw, start + i * stride) for i in range(count)]
        names = defaultdict(list)
        for tab, (_, kind, _, _, off, size, link, _, _, width) in enumerate(sections):
            if kind != 2 or width != 24:
                continue
            strings = sections[link][4]
            for j in range(size // width):
                pos, ty, _, sec, value, extent = struct.unpack_from("<IBBHQQ", raw, off + j * 24)
                if ty & 15 not in (1, 2) or not 0 < sec < count or not extent:
                    continue
                name = raw[strings + pos:raw.index(0, strings + pos)].decode(errors="replace")
                names[name].append((tab, j, sec, value, extent, ty & 15))
        return sections, names, {n: xs[0] for n, xs in names.items() if len(xs) == 1}

    raw, linked = obj.read_bytes(), image.read_bytes()
    sections, input_names, before = index(raw, {(1, 62)})
    _, linked_names, after = index(linked, {(2, 62), (3, 62)})
    relocs, immediates = defaultdict(list), defaultdict(list)
    for number, (_, kind, _, _, start, size, link, sec, _, width) in enumerate(sections):
        if kind != 4 or width != 24 or not sections[sec][2] & 2:
            continue
        for k in range(size // 24):
            offset, info, addend = struct.unpack_from("<QQq", raw, start + k * 24)
            if info & 0xffffffff in (1, 11):
                sym = sections[link][4] + (info >> 32) * 24
                target, value = struct.unpack_from("<HQ", raw, sym + 6)
                if info & 0xffffffff == 11:
                    if target == sec and addend >= 0:
                        immediates[sec, value + addend].append((offset, number, k))
                    continue
                relocs[sec, offset].append((target, value + addend, number, k, addend))

    phoff, = struct.unpack_from("<Q", linked, 32)
    stride, count = struct.unpack_from("<HH", linked, 54)
    headers = [struct.unpack_from("<IIQQQQ", linked, phoff + i * stride) for i in range(count)]

    def match(table, offset, name):
        if any(n not in before or n not in after for n in (table, name)):
            return None
        tab0, index0, sec, base, size, ty = before[table]
        code0, entry0, dest, value, extent0, kind = before[name]
        if ty != 1 or kind != 2 or offset + 8 > size or code0 != tab0:
            return None
        hits = relocs[sec, base + offset]
        if len(hits) != 1 or hits[0][:2] != (dest, value):
            return None
        _, _, rela, k, addend = hits[0]
        tab, slot, _, addr, length, _ = after[table]
        code, entry, _, pc, extent, _ = after[name]
        address = addr + offset
        found = [(i, o + address - va) for i, (pt, _, o, va, _, n) in enumerate(headers)
                 if pt == 1 and va <= address and address + 8 <= va + n]
        if len(found) != 1 or offset + 8 > length or addend < 0:
            return None
        ph, off = found[0]
        if struct.unpack_from("<Q", linked, off)[0] != pc:
            return None
        return dict(rela=rela, index=k, ph=ph, file_offset=off, pc=pc, slot=address,
                    input_object=[tab0, index0, base, size], input_function=[code0, entry0, value, extent0],
                    object=[tab, slot, addr, length], function=[code, entry, pc, extent])

    for row in rows:
        for site in row["sites"]:
            if site["targets"] and site.get("slots"):
                records = [match(table, off, rows[j]["name"])
                           for (table, off), j in zip(site["slots"], site["initial"], strict=True)]
                if all(records):
                    site["relocations"] = records


    # Signed immediates embedded in a named installer. Local symbols
    # with the same spelling are distinguished by both relocation value
    # and final PC, with the same section displacement from the installer.
    def immediate(writer, name):
        if writer not in before or writer not in after:
            return None
        tab, slot, sec, base, size, kind = before[writer]
        tab1, slot1, _, addr, length, kind1 = after[writer]
        if kind != 2 or kind1 != 2:
            return None
        hits = []
        for sym, number, dest, value, extent, ty in input_names.get(name, []):
            if sym != tab or ty != 2 or dest != sec:
                continue
            for pos, rela, k in immediates.get((sec, value), []):
                delta = pos - base
                if not 0 <= delta or delta + 4 > min(size, length):
                    continue
                loc = addr + delta
                files = [(i, o + loc - va) for i, (pt, _, o, va, _, n) in enumerate(headers)
                         if pt == 1 and va <= loc and loc + 4 <= va + n]
                if len(files) != 1:
                    continue
                ph, file = files[0]
                pc = struct.unpack_from("<i", linked, file)[0] % (1 << 64)
                for out, entry, _, target, span, code in linked_names.get(name, []):
                    if code == 2 and target == pc and target - addr == value - base:
                        hits.append(dict(rela=rela, index=k, ph=ph, file_offset=file, offset=delta,
                                         input_object=[tab, slot, base, size],
                                         input_function=[sym, number, value, extent],
                                         object=[tab1, slot1, addr, length], function=[out, entry, pc, span]))
        return hits[0] if len(hits) == 1 else None

    for i, ordinal, writer, reg, off, targets in candidates:
        records = [immediate(rows[writer]["name"], rows[j]["name"]) for j in targets]
        if all(records):
            site = rows[i]["sites"][ordinal]
            site.update(installation=dict(writer=writer, phi=reg, field=off, records=records),
                        abi=rows[targets[0]]["abi_id"], initial=targets, targets=sorted(set(targets)),
                        updates=[], needs_ownership=True)
            # Keep the unknown-call effects: another value may reach the load.


def identity_report(rows):
    """One site per source identity. A property needs every alternative."""
    callees, sites, families = {}, [], defaultdict(list)
    for i, row in enumerate(rows):
        for ordinal, s in enumerate(row["sites"]):
            if not s["indirect"] or not s["targets"]:
                continue
            ids = s["targets"]
            for j in ids:
                target = rows[j]
                callees[j] = dict(name=target["name"], implementation=target["implementation"],
                                  unit=target["unit"], read_only="read_only" in target,
                                  step_bound=target.get("step_bound", {}).get("limit"),
                                  own_steps=target.get("own_steps"),
                                  own_read_only=target.get("own_read_only", False),
                                  write_frame="write" not in target["effects"],
                                  resource_frame="resource" not in target["effects"])
            if a := s.get("installation"):
                writer = rows[a["writer"]]
                family = f'{writer["name"]}+{a["field"]}'
                resolution = "installed"
            elif "relocations" in s:
                family = ", ".join(sorted({name for name, _ in s["slots"]}))
                resolution = "initializer"
            else:
                family = ", ".join(callees[j]["name"] for j in ids)
                resolution = "symbolic"
            key = f'{row["implementation"]}:{s["block"]}:{s["index"]}'
            families[resolution, family, tuple(ids)].append(key)
            sites.append(dict(id=key, caller=row["name"], row=i, ordinal=ordinal, targets=ids,
                              resolution=resolution, family=family,
                              ownership=s["needs_ownership"],
                              read_only=s.get("read_only_discharged", False),
                              step_bound=s.get("step_bound_discharged", False),
                              caller_read_only="read_only" in row, caller_step_bound="step_bound" in row,
                              own_steps=all(callees[j]["own_steps"] is not None for j in ids),
                              own_read_only=all(callees[j]["own_read_only"] for j in ids),
                              write_frame=all(callees[j]["write_frame"] for j in ids),
                              resource_frame=all(callees[j]["resource_frame"] for j in ids)))
    metrics = ("ownership", "read_only", "step_bound", "caller_read_only", "caller_step_bound",
               "own_steps", "own_read_only", "write_frame", "resource_frame")
    totals = {}
    for kind in ("initializer", "installed", "symbolic", "all"):
        selected = [s for s in sites if kind == "all" or s["resolution"] == kind]
        totals[kind] = dict(sites=len(selected), **{k: sum(s[k] for s in selected) for k in metrics})
    return dict(totals=totals, callees=callees, sites=sites,
                families=[dict(resolution=k, family=f, targets=js, sites=keys)
                          for (k, f, js), keys in families.items()])


def linked_graph(path, raw, loads, root):
    """Propose edges and table reads at link addresses."""
    import subprocess
    import tempfile
    from pathlib import Path
    from solver.isa import elf_projection, pointers

    base, widths = elf_projection.boundaries(path)
    text = pointers.locate(loads, base, len(widths))
    if not widths or not text or not text[2] & 1:
        raise ValueError("expected .text in a file-backed executable segment")
    segment, offset, _ = text
    # Stream from an IO entry point. Embedding a multi-megabyte width
    # string in a metaprogram makes repeated indexing prohibitively slow.
    with tempfile.TemporaryDirectory(dir=root / ".lake") as tmp:
        driver, lengths = Path(tmp) / "Scan.lean", Path(tmp) / "widths"
        driver.write_text(LINKED_SCAN.replace("BASE", str(base)).replace("OFFSET", str(offset)))
        lengths.write_bytes(widths.encode("ascii"))
        scan = subprocess.run(["lake", "env", "lean", "-j1", "--run", driver, path, lengths],
                              text=True, cwd=root, stdout=subprocess.PIPE)
    if scan.returncode:
        raise ValueError(scan.stdout[-2048:])
    edges, calls, decoded, bases, indexed = {}, {}, set(), {}, {}
    # Object extents and register provenance are search hints only. The
    # effective address bound remains explicit in every indexed theorem.
    symbols = subprocess.check_output(["readelf", "-Ws", path], text=True)
    sizes = {}
    for line in symbols.splitlines():
        fields = line.split()
        if len(fields) >= 7 and fields[3] == "OBJECT" and fields[6].isdigit():
            sizes.setdefault(int(fields[1], 16), set()).add(int(fields[2], 0))
    for line in scan.stdout.splitlines():
        address, kind, *operand = line.split()
        pc = int(address)
        decoded.add(pc)
        after = pc + ord(widths[pc - base]) - 65
        if kind == "base":
            bases[operand[0]] = int(operand[1])
            edges[pc] = (after,)
        elif kind == "next":
            edges[pc] = (after,)
        elif kind == "ret":
            edges[pc] = ()
        elif kind == "jump":
            edges[pc] = (int(operand[0]),)
        elif kind == "branch":
            edges[pc] = (after, int(operand[0]))
        elif kind == "call":
            target = int(operand[0])
            edges[pc] = (after, target)
            calls[pc] = (after, target, None, segment)
        elif kind == "slot":
            slot = int(operand[0])
            data = pointers.locate(loads, slot, 8)
            if data:
                idx, pos, _ = data
                calls[pc] = (after, int.from_bytes(raw[pos:pos+8], "little"), slot, idx)
            else:
                calls[pc] = None
        elif kind == "indexed":
            calls[pc] = None
            if operand[0] in bases:
                addr = (bases[operand[0]] + int(operand[1])) % (1 << 64)
                extents = sizes.get(addr, set())
                if len(extents) == 1 and (size := next(iter(extents))) and size % 8 == 0:
                    data = pointers.locate(loads, addr, size)
                    if data:
                        idx, pos, _ = data
                        slots = [(addr+j, int.from_bytes(raw[pos+j:pos+j+8], "little"))
                                 for j in range(0, size, 8)]
                        indexed[pc] = after, slots, idx
        elif kind == "unknown":
            calls[pc] = None
        if kind not in ("next", "base"):
            bases.clear()

    def chunk(pc):
        i = pc - base
        return list(raw[offset+i:offset+i+ord(widths[i])-65])

    return segment, decoded, calls, edges, chunk, indexed
