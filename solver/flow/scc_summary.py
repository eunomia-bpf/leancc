"""Infer property-relative SCC summaries from a snapshot of Clang LLVM IR.

  klean-solve flow scc --linked executable --out-lean calls.lean --json calls.json
  klean-solve flow scc --snapshot --work-dir ir --slot-elf object image --json identities.json
  klean-solve flow scc --work-dir ir --json graph.json --out-lean graph.lean
  klean-solve flow scc --dispatch --work-dir ir --json results.json --out-lean results.lean

Across a --work-dir snapshot, external constant tables can import symbolic
targets from a unique matching definition, including its private callbacks.
Indirect sites may follow internal or private function aliases within that
definition's unit. Direct imports still require the original function name.
Use --memory to replay read-before-write and defined shared store contracts.
The separate return_stores count covers callers with imports on a stack
that restores the caller's registers and binds the actual scalar result.
It overlaps defined_stores, which permits an arbitrary resumed register file.
The projected graph retains binding premises. The read_only and step_bound replays
check emitted SSA bodies with symbolic imports, including every member
of each immutable dispatch table. Step replay also bounds saved SSA
continuations at every reachable state. The separate --linked mode checks call
sites in the loaded ELF at link addresses, without any SSA assumptions.
Use --slot-elf OBJECT IMAGE to check ordered symbolic slots against both
absolute ELF64 relocations and linked words. A mismatch leaves the symbolic
result without a linked receipt. The ranked counts are separate from Budget:
depth bounds self-call nesting, block_bound also charges local loops and
continuations. Both use the SSA control projection with atomic imports.
Structural proofs quantify over a checked topological order of the field
loads, including loads after atomic callbacks. In --snapshot mode, installed
sites require the load to observe the named phi store. The own_steps and
own_read_only columns use the returning-call machine: they exclude callee
steps, assembly execution and device effects. Frame columns use the graph
projection and its binding obligations. Cached proposals are checked again.
"""
import argparse
from collections import defaultdict, deque
from contextlib import closing
from dataclasses import dataclass
from functools import reduce
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import tempfile

import barrier
import indirect_targets as indirect
import object_frame
import summary
from cache import fingerprint
from summary import digest, extract

ROOT = Path(__file__).resolve().parents[2]
VERSION = "callgraph-3"


def ssa_body(fn, layout, edges):
    """Use the scalar emitter for all properties, retaining symbolic imports."""
    ops = {"add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "sdiv",
           "urem", "srem", "icmp", "select", "zext", "sext", "trunc", "gep", "load",
           "alloca", "phi", "freeze", "call", "extractvalue", "ptrtoint", "inttoptr", "store"}
    blocks = fn["blocks"]
    if not blocks or blocks[0][0] != "entry":
        return None
    for _, block in blocks:
        if not block or block[-1]["op"] not in ("ret", "br", "cbr", "switch", "unreachable"):
            return None
        if any(i["op"] not in ops or "site" in i for i in block[:-1]):
            return None

    def lower(ins):
        # Dynamic record selection followed by a constant field path.
        # Materialize both displacements using the module allocation layout.
        if ins["op"] != "gep" or ins.get("addrspace") or "stride_bytes" in ins:
            return [ins]
        array = re.fullmatch(r"\[\d+ x (.+)\]", ins["elem"])
        steps = ins["steps"]
        if (not array or len(steps) < 2 or steps[0][1] != "0"
                or not steps[1][1].startswith("%") or not ins.get("result")):
            return [ins]
        offset = layout.fixed_gep(ins["elem"], [steps[0], (steps[1][0], "0"), *steps[2:]])
        shape = layout.layout(array[1])
        if offset is None or not shape or shape["size_bits"] % 8:
            return [ins]
        scaled = dict(ins, steps=[steps[1]], stride_bytes=shape["size_bits"] // 8)
        if not offset:
            return [scaled]
        # A quote in the middle of an unquoted name truncates its use.
        name = ins["result"][1:]
        tmp = "%table." + (extract.lean_symbol(name) if name.startswith('"') else name)
        while tmp in names:
            tmp += "."
        names.add(tmp)
        return [dict(scaled, result=tmp), dict(ins, base=tmp, byte_offset=offset)]

    if any(i.get("indirect") for _, _, i in extract.instructions(fn)):
        names = set(fn["pnames"]) | {i.get("result") for _, _, i in extract.instructions(fn)}
        fn = dict(fn, blocks=[(label, [x for i in block for x in lower(i)]) for label, block in blocks])
    out = StringIO()
    extract.emit_lean_fn(out, fn)
    definition, marker, _ = out.getvalue().partition("\ndef asmSites_")
    if not marker or extract.has_extram(definition) or extract.open_operand(definition):
        return None
    # The emitter narrows a register immediately before a narrow switch.
    cfg = []
    for label, block in fn["blocks"]:
        term = block[-1]
        extra = term["op"] == "switch" and term["v"].startswith("%") and int(term["ty"][1:]) < 64
        cfg.append((label, len(block) + int(extra), sorted(edges(term))))
    return (definition, cfg), fn


def tarjan(graph):
    """Iterative DFS, returning components in callee-first order."""
    number, low, stack, active = {}, {}, [], set()
    for root in graph:
        if root in number:
            continue
        work = [(root, None)]
        while work:
            v, edges = work[-1]
            if edges is None:
                number[v] = low[v] = len(number)
                stack.append(v)
                active.add(v)
                edges = iter(graph[v])
                work[-1] = (v, edges)
            for w in edges:
                if w not in number:
                    work.append((w, None))
                    break
                if w in active:
                    low[v] = min(low[v], number[w])
            else:
                work.pop()
                if work:
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[v])
                if low[v] == number[v]:
                    component = []
                    while True:
                        w = stack.pop()
                        active.remove(w)
                        component.append(w)
                        if w == v:
                            break
                    yield sorted(component)


def signature(head, args):
    """Compare the scalar ABI subset including extension attributes and CC."""
    head = re.sub(r"^(?:(?:dso_local|internal|private|hidden|protected)\s+)*", "", head)
    cc = re.match(r"(fastcc|coldcc|ccc)\s+", head)
    sig = [cc[1] if cc else "ccc"]
    head = head[cc.end():] if cc else head
    items = [head] + (extract.split_top(args) if args.strip() else [])
    for i, item in enumerate(items):
        item = item.strip()
        if re.search(r"\b(?:sret|byval|byref|inreg|nest|swiftself|swifterror|inalloca|preallocated)\b", item):
            return None
        ty = extract.strip_attrs(item) if not i else extract.read_ty(item, 0)[0]
        if not re.fullmatch(r"void|i\d+|ptr|float|double", ty):
            return None
        sig.append([ty, re.findall(r"\b(?:signext|zeroext)\b", item)])
    return sig


def call_info(fn, attrs):
    """Retain the call-site ABI and memory restriction lost by SSA lowering.
    Reject alignment ambiguity and unsupported multiline signatures."""
    calls = []
    for line in fn["body"]:
        if extract.DEBUG_CALL.match(line.strip()):
            continue
        m = re.match(rf"\s*(?:%{extract.SYMBOL}\s*=\s*)?(?:musttail |notail |tail )?"
                     r"(?:call|invoke|callbr)\s+(.*)", line)
        if not m:
            continue
        body = m[1]
        target = next((x for x in extract.CALL_TARGET.finditer(body) if x[1]), None)
        if not target or " asm " in body[:target.start()]:
            continue
        end = extract.closing_paren(body, target.end())
        if end is None:
            return []
        sig = signature(body[:target.start()].strip(), body[target.end():end])
        suffix = body[end+1:].split(",", 1)[0].strip()
        tail = re.sub(extract.QUOTED, "", attrs.get(suffix, suffix))
        readonly = bool(re.search(r"(?:^| )memory\((?:read|none)\)(?: |$)", tail))
        calls.append((target[1], sig, readonly))
    return calls


def scan(unit, path, owned, rules, ambiguous=frozenset(), text=None, *, memory=False,
         table_imports=(), closed_dso=False):
    text = path.read_text() if text is None else text
    # The forward solver also uses the shared scanner through reduced_product.
    # Keep its raw call inventory intact and specialize only this replay.
    import forward

    def prepare(fn, row, layout):
        imports, internal = [], []
        for site in row["sites"]:
            ins = fn["blocks"][site["block"]][1][site["index"]]
            if ins["op"] == "call" and ("checked" in ins or forward.lifetime_marker(ins) or
                                        forward.intrinsic(ins)):
                internal.append({k: site[k] for k in ("operand", "block", "index")})
            else:
                imports.append(site)
        if internal:
            row["direct"] = sorted(set(row["direct"]) | {"result"})
        body, lowered = ssa_body(fn, layout, forward.edges) or (None, None)
        row.update(sites=imports, scalar_sites=internal, body=body,
                   callback_scope=bool(re.match(r"define (internal|private|hidden) ", fn["header"])) or
                   (closed_dso and fn["header"].startswith("define dso_local ")))

        if body and not memory and any(s["operand"] == "@" + fn["name"] for s in imports):
            row["recursion"] = (recursion_plan(fn, body[1]) or guarded_reset(fn, body[1])
                                or structural_plan(fn, body[1]))
        if memory and body:
            # Imports use original instruction indices. A split table GEP
            # needs both bindings from the function given to the emitter.
            row["memory"] = memory_input(fn, row, lowered)

    yield from scan_functions(unit, text, extract.iter_functions(text), owned, rules, ambiguous,
                              prepare=prepare, table_imports=table_imports)


def implementation_id(unit, module_digest, fn):
    """Bind a call-graph row to its snapshot path, complete module and definition."""
    return digest([unit, module_digest, fn["header"]])


def scan_functions(unit, text, functions, owned, rules, ambiguous=frozenset(), *, prepare=None,
                   table_imports=()):
    """Share a single parsed snapshot with clients that also need SSA bodies."""
    module = digest(text)
    data_layout = extract.DataLayout(text, {"%" + n: ty for n, ty in extract.parse_types(text)})
    layout = indirect.target_layout(text)
    nulls = set()
    tables = indirect.initializers(text, owned, ambiguous, table_imports, nulls=nulls)
    attrs = dict(re.findall(r"^attributes (#\d+) = \{ (.*) \}$", text, re.M))
    for fn in functions:
        name = fn["name"]
        if not name:
            raise ValueError(f"unrecognized definition in {unit}")
        head, _, rest = fn["header"].partition("@" + name + "(")
        end = extract.closing_paren(rest, 0)
        abi = signature(head[7:].strip(), rest[:end]) if end is not None else None
        points = indirect.points_to(fn, tables, data_layout, nulls)
        sites, direct = [], set()
        info = call_info(fn, attrs)
        if rules:
            try:
                actions, _ = summary.project(fn, rules, set())
                if any(a != "ret" for _, a in actions):
                    direct.add("resource")
            except ValueError:
                direct.add("resource")
        for b, (_, block) in enumerate(fn["blocks"]):
            for i, ins in enumerate(block):
                op = ins["op"]
                if op == "ret" and ins["v"] is not None:
                    direct.add("result")
                if op in ("store", "atomicrmw", "cmpxchg"):
                    direct.add("write")
                if op in ("extram", "va_arg") or "site" in ins:
                    direct.update(("result", "write", "resource"))
                if op not in ("call", "callbr", "invoke") or "site" in ins:
                    continue
                target = (points.get((b, i)) if ins["indirect"] else
                          indirect.Targets.single(ins["callee"]))
                sites.append(dict(block=b, index=i, operand=ins["operand"], indirect=ins["indirect"],
                                  args=ins["args"], target=target))
                if ins["indirect"] and target and not target.needs_ownership:
                    paths = sorted(path for path, _ in target.entries)
                    if paths and all(paths):
                        offsets = [indirect.slot_offset(data_layout, tables[0], path) for path in paths]
                        if None not in offsets:
                            sites[-1]["slots"] = [(path[0][1:], offset)
                                                  for path, offset in zip(paths, offsets)]
        if len(info) != len(sites) or any(s["operand"] != c[0] for s, c in zip(sites, info)):
            info = [(None, None, False)] * len(sites)
        for site, (_, sig, readonly) in zip(sites, info):
            site.update(signature=[layout, sig] if sig else None, readonly=readonly)
        row = dict(unit=unit, name=name, implementation=implementation_id(unit, module, fn),
                   local=bool(re.match(r"define (?:private|internal) ", head)),
                   abi=[layout, abi] if abi else None, direct=sorted(direct), sites=sites)
        if prepare:
            prepare(fn, row, data_layout)
        yield row


def resolve(rows, rules, frames, *, symbols=None):
    """Local linkage wins. A unique definition and matching ABI are necessary
    even for direct calls. Actual linkage remains in the binding premise."""
    public, local, abis = defaultdict(list), {}, {}
    ruled = {name for kind, name in rules if kind == "calls"}
    for i, row in enumerate(rows):
        identity = extract.symbol_identity(row["name"])
        key = row["unit"], identity
        if key in local:
            raise ValueError(f'duplicate definition: {(row["unit"], row["name"])}')
        local[key] = i
        # Only its own unit can name a numbered slot.
        if not row["local"] and not identity[0]:
            public[identity].append(i)
        row["abi_id"] = abis.setdefault(digest(row["abi"]), len(abis))

    graph = {}
    unused = set(frames)
    for i, row in enumerate(rows):
        edges = set()
        for site in row["sites"]:
            proposal = site.pop("target")
            sig = site.pop("signature")
            resolved = {}
            if proposal and sig:
                sources = set()
                aliases = set()
                for ref in proposal.initial | proposal.updates:
                    if isinstance(ref, indirect.CallbackTarget):
                        unit, name = ref.unit, ref.name
                    elif isinstance(ref, indirect.ImportedTarget):
                        unit, name = ref.unit, ref.name
                        sources.add((unit, ref.table, ref.module))
                    else:
                        unit, name = row["unit"], ref
                    alias_key = unit, extract.symbol_identity(name)
                    if symbols and site["indirect"] and alias_key in symbols.aliases:
                        _, (ret, _), *args = sig[1]
                        types = f"{ret} ({', '.join(ty for ty, _ in args)})"
                        binding = symbols.alias_chain(unit, name, types)
                        if not binding or (unit, extract.symbol_identity(binding[0])) not in local:
                            break
                        name, chain = binding
                        aliases.update((unit, n, t) for n, t in chain.items())
                    identity = extract.symbol_identity(name)
                    idx = local.get((unit, identity))
                    if idx is None or not (rows[idx]["local"] or identity[0]):
                        # A ptr relocation can name data, an ifunc or an
                        # unsupported alias. Only import declared functions.
                        if symbols and (identity in symbols.conflicts or
                                        (idx is None and (unit, identity) not in symbols.declarations)):
                            break
                        if len(public.get(identity, ())) != 1:
                            break
                        idx = public[identity][0]
                    if rows[idx]["abi"] != sig:
                        break
                    resolved[ref] = idx
                else:
                    ids = sorted(set(resolved.values()))
                    site.update(targets=ids, abi=abis[digest(sig)], needs_ownership=proposal.needs_ownership,
                                initial=proposal.ordered_initial(resolved),
                                updates=sorted({resolved[n] for n in proposal.updates}))
                    if sources:
                        site["imported_tables"] = [dict(unit=u, table=t, module=m)
                                                   for u, t, m in sorted(sources)]
                    if aliases:
                        site["aliases"] = [dict(unit=u, name=n, target=t) for u, n, t in sorted(aliases)]
                    edges.update(ids)
                    called = [rows[j]["name"] for j in ids] + [n for _, n, _ in aliases]
                    if any(extract.global_name(n) in ruled for n in called):
                        row["direct"] = sorted(set(row["direct"]) | {"resource"})
                    continue
            site.pop("callback_inputs", None)
            site.pop("callback_ports", None)
            site["targets"] = []
            if site["indirect"] and sig:
                site["call_abi"] = sig
            # Narrowing creates an ExternalsBound premise at this exact
            # implementation and instruction. No contract is discharged here.
            key = f'{row["implementation"]}:{site["block"]}:{site["index"]}'
            fallback = ["result"]
            for effect in ("write", "resource"):
                obligation = f"{key}:{effect}"
                if obligation in frames:
                    unused.discard(obligation)
                elif effect != "write" or not site["readonly"]:
                    fallback.append(effect)
            site["fallback"] = fallback
        graph[i] = sorted(edges)
    if unused:
        raise ValueError(f"unmatched external frame obligation: {min(unused)}")
    return graph


def infer(rows, graph, version, db):
    """All members share the union at the least fixpoint of a may analysis.
    Include the complete transitive dependency identity in each cache key."""
    components = []
    hits = 0
    for rank, members in enumerate(tarjan(graph)):
        inside = set(members)
        outgoing = {j for i in members for j in graph[i] if j not in inside}
        deps = sorted({rows[j]["rank"] for j in outgoing})
        key = digest([version, [rows[i] for i in members], [components[d]["key"] for d in deps]])
        cached = db.execute("SELECT effects FROM summaries WHERE id=?", (key,)).fetchone()
        if cached:
            effects = json.loads(cached[0])
            hits += 1
        else:
            joined = set()
            for i in members:
                joined.update(rows[i]["direct"])
                for site in rows[i]["sites"]:
                    joined.update(site.get("fallback", []))
            for d in deps:
                joined.update(components[d]["effects"])
            effects = sorted(joined)
        # Keep rank as the JSON component index. Lean only needs an order,
        # so use the longest outgoing chain in edges as its row rank.
        # This bounds saved calls only where Budget checks strict descent.
        height = max((rows[j]["component_height"] + 1 for j in outgoing), default=0)
        for i in members:
            rows[i].update(rank=rank, component_height=height, effects=effects)
        components.append(dict(members=members, dependencies=deps, effects=effects, key=key,
                               recursive=len(members) > 1 or members[0] in graph[members[0]]))
    return components, hits


@dataclass
class MemoryInput:
    events: dict
    direct: set
    literals: bool
    leaves: dict
    params: set
    results: dict
    definitions: list
    stores: list
    returns: list


def memory_input(fn, row, lowered):
    """Retain the order of accesses and imports, including across joins."""
    import forward

    if "Val.undef" in row["body"][0]:
        return None
    sites = {(s["block"], s["index"]): n for n, s in enumerate(row["sites"])}
    events, direct, stores, returns = {}, set(), [], []
    results = {}
    for b, (label, block) in enumerate(fn["blocks"]):
        events[label] = []
        for i, ins in enumerate(block):
            if ins["op"] in ("load", "store"):
                events[label].append(ins["op"])
                direct.add(ins["op"])
                if ins["op"] == "store":
                    match = re.match(r"store (?:volatile )?(?:i\d+|ptr) ([-%@\w.$]+), ptr ", ins["raw"])
                    stores.append(match[1] if match else None)
            elif (b, i) in sites:
                events[label].append(sites[b, i])
                if ins.get("result"):
                    results[sites[b, i]] = ins["result"]
            elif ins["op"] == "ret" and ins["v"] is not None:
                returns.append(ins["v"])
    definitions = forward.store_definitions(lowered)
    leaves = forward.solve(fn) if not sites and "store" in direct else {}
    params = {v for v in fn["pnames"] if v.startswith("%")}
    return MemoryInput(events, direct, all(forward.known(set(), v) for v in stores), leaves,
                       params, results, definitions, stores, returns)


def payload_group(rows, members, inputs, checked, footprint):
    """Withdraw recursive word guarantees until every return supports them.
    A poison result may still be ignored or frozen. Lean checks all bindings
    of every proposed register, including unreachable blocks and back edges.
    """
    import forward

    words = set(members)
    while True:
        group = {}
        for i in members:
            facts = inputs[i]
            keys = facts.params.copy()
            for n, name in facts.results.items():
                if all(j in words or (j in checked and checked[j]["word_candidate"])
                       for j in rows[i]["sites"][n]["targets"]):
                    keys.add(name)
            keys = forward.store_sources(keys, facts.definitions)
            if not all(forward.known(keys, v) for v in facts.stores):
                return {}
            group[i] = dict(marked=[], sources=sorted(v[1:] for v in keys), footprint=sorted(footprint),
                            local=sorted(facts.direct), relevant=bool(rows[i]["sites"]) and "store" in footprint,
                            baseline=None, word_candidate=all(forward.known(keys, v) for v in facts.returns))
        updated = {i for i in words if group[i]["word_candidate"]}
        if updated == words:
            return group
        words = updated


def order_marks(cfg, events, calls, reads):
    """Propagate the may-write phase to every successor, including back edges."""
    edges = {b: dst for b, _, dst in cfg}
    if len(edges) != len(cfg) or any(t not in edges for dst in edges.values() for t in dst):
        return None
    if not reads:
        return sorted(edges)  # Also callable after a write.
    effects = {**calls, "load": {"load"}, "store": {"store"}}
    pending = [dst for b, body in events.items() if any("store" in effects[x] for x in body)
               for dst in edges[b]]
    marked = set()
    while pending:
        b = pending.pop()
        if b not in marked:
            marked.add(b)
            pending.extend(edges[b])
    for b, body in events.items():
        late = b in marked
        for event in body:
            if late and "load" in effects[event]:
                return None
            late |= "store" in effects[event]
    return sorted(marked)


def memory_plans(rows, graph, components, cfgs, inputs):
    """Compute SCC-wide footprints first. Reject a whole component when
    any member fails, independently for each property. Keep only roots
    with relevant effects and the implementations they actually import.
    """
    footprints = {}
    plans = {"AccessOrder": {}, "DefinedStores": {}, "Payload": {}}
    for component in components:
        members = component["members"]
        inside = set(members)
        deps = {j for i in members for j in graph[i]} - inside
        if (not deps <= footprints.keys() or any(not inputs[i] for i in members)
                or any(not s["targets"] or s["needs_ownership"] for i in members for s in rows[i]["sites"])):
            continue
        footprint = set().union(*(inputs[i].direct for i in members), *(footprints[j] for j in deps))
        footprints.update(dict.fromkeys(members, footprint))
        for key, checked in plans.items():
            if not deps <= checked.keys():
                continue
            if key == "Payload":
                checked.update(payload_group(rows, members, inputs, checked, footprint))
                continue
            group = {}
            for i in members:
                facts = inputs[i]
                sources = None
                if key == "AccessOrder":
                    calls = {n: set().union(*(footprints[j] for j in site["targets"]))
                             for n, site in enumerate(rows[i]["sites"])}
                    marked = order_marks(cfgs[i], facts.events, calls, "load" in footprint)
                    if marked is None:
                        break
                else:
                    # A resumed register file is arbitrary. Only a fresh leaf
                    # entry can use a register-dependent payload certificate.
                    if not facts.literals:
                        sources = facts.leaves.get(key)
                        if sources is None:
                            break
                    marked = sorted(facts.events)
                relevant = "store" in footprint and (key == "DefinedStores" or "load" in footprint)
                group[i] = dict(marked=marked, sources=sources, footprint=sorted(footprint),
                                local=sorted(facts.direct), relevant=relevant, baseline=facts.leaves.get(key))
            else:
                checked.update(group)

    for key, checked in plans.items():
        pending = [i for i, plan in checked.items() if plan["relevant"]]
        needed = {}
        while pending:
            i = pending.pop()
            if i not in needed:
                needed[i] = checked[i]
                pending.extend(graph[i])
        plans[key] = needed
    return plans


def memory_uses(rows, checked):
    # Audit every import of a counted caller. In open callers count only
    # discharges where every alternative has the relevant footprint.
    roots = {i for i, plan in checked.items() if plan["relevant"]}
    return [(i, s) for i, s in discharged(rows, checked)
            if i in roots or all(j in roots for j in s["targets"])]


def memory_coverage(rows, plans, uses):
    stats = {}
    for key, checked in plans.items():
        name, title = {
            "AccessOrder": ("access_order", "read before write"),
            "DefinedStores": ("defined_stores", "defined shared stores"),
            "Payload": ("return_stores", "defined shared stores in callers with saved registers"),
        }[key]
        roots = [i for i, plan in checked.items() if plan["relevant"]]
        for i, plan in checked.items():
            rows[i][name] = dict(**{k: v for k, v in plan.items() if k != "word_candidate"}, residual=[])
        for _, site in uses[key]:
            site[name + "_discharged"] = True
        sites = [s for i in roots for s in rows[i]["sites"]]
        stats[name] = dict(property=title + " on emitted SSA with symbolic imports",
                           machine="Solver.CallGraph.ReadOnly.machine", theorem="Solver.CallGraph.Memory.verified",
                           before=dict(ClosedForProperty=sum(checked[i]["baseline"] is not None for i in roots)),
                           after=dict(Extracted=len(rows), LocallyCertified=len(roots),
                                      ConditionallyMachineVerified=len(roots), ClosedForProperty=len(roots),
                                      callers_with_imports=sum(bool(rows[i]["sites"]) for i in roots),
                                      discharged_sites=len(uses[key]),
                                      sites_in_closed_callers=len(sites),
                                      indirect_in_closed_callers=sum(s["indirect"] for s in sites),
                                      supporting_bodies=len(checked) - len(roots)))
        if key == "Payload":
            overlap = sum(i in plans["DefinedStores"] for i in roots)
            stats[name].update(machine="Solver.CallGraph.Payload.machine",
                               theorem="Solver.CallGraph.Payload.verified",
                               before=dict(also_in_defined_stores=overlap))
    return stats


def read_only_plan(rows, components, definitions):
    """Reject a whole SCC on any missing body, open import or unproved dependency.
    A projected frame (including memory attributes) cannot supply an implementation.
    """
    closed = set()
    for component in components:
        members = component["members"]
        if "write" in component["effects"] or any(i not in definitions or rows[i].get("binding_only") for i in members):
            continue
        inside = set(members)
        if all(s["targets"] and not s["needs_ownership"] and
               all(j in closed or j in inside for j in s["targets"])
               for i in members for s in rows[i]["sites"]):
            closed.update(inside)
    return sorted(closed)


def guarded_reset(fn, cfg):
    """Check the additional two-stage and parameter reset shapes."""
    blocks = dict(fn["blocks"])
    defs = {ins["result"]: ins for _, _, ins in extract.instructions(fn) if ins.get("result")}
    calls = [(b, ins) for b, body in blocks.items() for ins in body if ins.get("callee") == fn["name"]]
    if len(calls) != 1:
        return None
    target, call = calls[0]
    first = blocks["entry"][-1]
    if first["op"] != "cbr":
        return None
    graph = {label: out for label, _, out in cfg}
    if any("entry" in out for out in graph.values()):
        return None
    for label in ("entry", first["f"][1:]):
        term = blocks[label][-1]
        if term["op"] != "cbr" or term["t"] == term["f"] or term["f"][1:] != target:
            continue
        if any(target in out and b != label or label in out and b != "entry" for b, out in graph.items()):
            continue
        if any(a["op"] in ("store", "call", "extram") for b in {"entry", label} for a in blocks[b]):
            continue
        cmp = defs.get(term["cond"], {})
        if cmp.get("pred") != "eq" or cmp["ty"] != "ptr":
            continue

        def loaded(v):
            load = defs.get(v, {})
            if load.get("op") == "load" and (parts := extract.memory_operands(load["raw"])):
                gep = defs.get(parts[2], {})
                if parts[0] == "ptr" and gep.get("base") in fn["pnames"]:
                    base = gep["base"]
                    if (off := indirect.byte_field(gep, base)) is not None:
                        return fn["pnames"].index(base), parts[2], off

        left = loaded(cmp["lhs"])
        if not left or left[0] >= len(call["args"]) or call["args"][left[0]] != fn["pnames"][left[0]]:
            continue
        prefix = blocks[target][:blocks[target].index(call)]
        if label == "entry" and cmp["rhs"] in fn["pnames"]:
            arg = fn["pnames"].index(cmp["rhs"])
            if (arg >= len(call["args"]) or call["args"][arg] != cmp["lhs"]
                    or any(a["op"] in ("call", "store", "extram") for a in prefix)):
                continue
            measure = f"fieldArgument {left[0]}"
        elif label != "entry" and (right := loaded(cmp["rhs"])):
            if (left[0] != right[0] or abs(left[2] - right[2]) < 8 or len(prefix) != 1
                    or extract.memory_operands(prefix[0].get("raw", "")) != ("ptr", cmp["rhs"], left[1])):
                continue
            arg, measure = left[0], "guardedGap"
        else:
            continue
        parts = list(tarjan(graph))
        order = [c[0] for c in parts] if all(len(c) == 1 and c[0] not in graph[c[0]] for c in parts) else []
        return dict(arg=arg, measure=measure, positive=[target], order=order, loop=None)


def structural_plan(fn, cfg):
    """Propose field descent for direct self calls. Local cycles keep nesting only."""
    graph = {label: out for label, _, out in cfg}
    parts = list(tarjan(graph))
    if any(len(c) != 1 or c[0] in graph[c[0]] for c in parts):
        parts = []
    defs, calls = {}, []
    for _, block in fn["blocks"]:
        count = 0
        for ins in block:
            if ins["op"] == "store":
                return None
            if ins.get("result"):
                defs[ins["result"]] = ins
            if ins.get("callee") == fn["name"]:
                calls.append(ins["args"])
                count += 1
        if count > 2:
            return None

    def child(value, base):
        load = defs.get(value, {})
        if load.get("op") != "load":
            return None
        parts = extract.memory_operands(load["raw"])
        if not parts or parts[0] != "ptr":
            return None
        if parts[2] == base:
            return 0
        return indirect.byte_field(defs.get(parts[2], {}), base)

    for i, (base, ty) in enumerate(zip(fn["pnames"], fn["ptypes"])):
        if ty == "ptr" and base and calls and all(i < len(a) for a in calls):
            fields = [child(a[i], base) for a in calls]
            if None not in fields:
                return dict(arg=i, measure="structural", fields=fields, order=[c[0] for c in parts])


def recursion_plan(fn, cfg):
    """Find a parameter whose positive arm dominates every direct self call.
    The kernel re-reads the argument, comparison, CFG and latch from the Fn.
    """
    blocks = dict(fn["blocks"])
    calls, defs = {}, {}
    for label, block in blocks.items():
        for ins in block:
            if ins.get("result"):
                defs[ins["result"]] = ins
            if ins.get("indirect"):
                return None
            if ins.get("callee") == fn["name"]:
                if label in calls:
                    return None
                calls[label] = ins["args"]
    if not calls:
        return None
    edges = {label: set(out) for label, _, out in cfg}

    def order(skip=None):
        graph = {b: [d for d in sorted(dst) if (b, d) != skip] for b, dst in edges.items()}
        parts = list(tarjan(graph))
        if all(len(c) == 1 and c[0] not in graph[c[0]] for c in parts):
            return [c[0] for c in parts]
        return []

    def counted():
        for latch, block in blocks.items():
            term = block[-1]
            if term["op"] != "cbr":
                continue
            cmp = defs.get(term["cond"], {})
            if cmp.get("pred") != "eq" or not cmp["rhs"].isdigit() or int(cmp["rhs"]) == 0:
                continue
            # The checker requires one width for the test, increment and
            # phi, in 1..64, with the bound below 2^w.
            if not re.fullmatch(r"i\d+", cmp.get("ty", "")):
                continue
            width = int(cmp["ty"][1:])
            if not 1 <= width <= 64 or int(cmp["rhs"]) >= 1 << width:
                continue
            inc = defs.get(cmp["lhs"], {})
            if inc.get("op") != "add" or inc["rhs"] != "1" or inc.get("ty") != cmp["ty"] or inc not in block:
                continue
            header = term["f"].lstrip("%")
            phi = defs.get(inc["lhs"], {})
            if (phi.get("op") == "phi" and phi.get("ty") == cmp["ty"] and phi in blocks[header] and header != "entry"
                    and term["t"] != term["f"] and len(phi["incoming"]) == 2
                    and (cmp["lhs"], "%" + latch) in phi["incoming"]
                    and any(v == "0" and p != "%" + latch for v, p in phi["incoming"])
                    and (labels := order((latch, header)))):
                return labels, (header, latch, int(cmp["rhs"]))
        return [], None

    for arg, (param, ty) in enumerate(zip(fn["pnames"], fn["ptypes"])):
        if not param or not all(arg < len(args) for args in calls.values()):
            continue
        values = [args[arg] for args in calls.values()]
        if ty == "ptr" and all(v.startswith("@") for v in values):
            measure = "isNull"
        elif re.fullmatch(r"i\d+", ty):
            ops = [defs.get(v, {}) for v in values]
            if not all(op.get("lhs") == param and op["ty"] == ty for op in ops):
                continue
            if all((op["op"], op["rhs"]) in {("add", "-1"), ("sub", "1")} or
                   (op["op"] == "lshr" and op["rhs"].isdigit() and 0 < int(op["rhs"]) < int(ty[1:]))
                   for op in ops):
                measure = "unsigned"
            elif all((op["op"], op["rhs"]) == ("add", "1") for op in ops):
                measure = "distance"
            else:
                continue
        else:
            continue
        for label, block in blocks.items():
            term = block[-1]
            if term["op"] != "cbr" or term["t"] == term["f"]:
                continue
            cmp = defs.get(term["cond"], {})
            if cmp.get("op") != "icmp" or cmp["lhs"] != param or cmp["ty"] != ty:
                continue
            pred, k = cmp["pred"], cmp["rhs"]
            if measure == "isNull" and (pred, k) == ("eq", "null"):
                arm = "t"
            elif measure == "unsigned" and pred in ("ne", "eq") and k == "0":
                arm = "t" if pred == "ne" else "f"
            elif measure == "unsigned" and pred == "ugt" and k.isdigit():
                arm = "t"
            elif (measure == "distance" and pred == "sgt" and k.isdigit()
                  and int(k) + 1 < 2 ** (int(ty[1:]) - 1)):
                arm = "f"
            else:
                continue
            # Remove only the proving edge, not the entire branch block.
            pending, seen = ["entry"], set()
            while pending:
                b = pending.pop()
                if b not in seen:
                    seen.add(b)
                    pending.extend(d for d in edges[b] if b != label or d != term[arm].lstrip("%"))
            if calls.keys() & seen:
                continue
            labels, loop = order(), None
            if not labels:
                labels, loop = counted()
            plan = dict(arg=arg, measure=measure + (" " + k if measure == "distance" else ""),
                        positive=sorted(blocks.keys() - seen), order=labels, loop=loop)
            if measure == "isNull":
                # Premise of any execution-level reading; Lean re-derives the list.
                plan["nonnull_globals"] = [v[1:] for v in values]
            return plan


def render_ranked(rows, ranked):
    if not ranked:
        return ""
    lines = ["namespace Recursion", "open Solver.CallGraph.Ranked"]
    for i, plan in ranked.items():
        name = f'Input{i}.fn_{extract.lean_symbol(rows[i]["name"])}'
        if plan["measure"] == "structural":
            cert = f'{plan["arg"]} {json.dumps(plan["order"])}'
            prop, proof = "Verified", "verified"
            if not plan["order"]:
                prop, proof, cert = "DepthVerified", "depthVerified", str(plan["arg"])
            lines.extend([f"theorem ranked{i} : Solver.CallGraph.Structural.{prop} {name} {cert} :=",
                          f"  Solver.CallGraph.Structural.{proof} (by decide +kernel)",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``ranked{i} do",
                          '  throwError "recursive proof failed"'])
            continue
        loop = "none"
        if plan["loop"]:
            h, b, n = plan["loop"]
            loop = f'(some ⟨{json.dumps(h)}, {json.dumps(b)}, {n}⟩)'
        spec = f'⟨{plan["arg"]}, .{plan["measure"]}⟩'
        cert = f'⟨{json.dumps(plan["positive"])}, {json.dumps(plan["order"])}⟩'
        steps = str(bool(plan["order"])).lower()
        lines.extend([f"theorem ranked{i} : Solver.CallGraph.Ranked.Verified {name} {spec} {loop} {cert} {steps} :=",
                      "  Solver.CallGraph.Ranked.verified (by decide +kernel)",
                      f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``ranked{i} do",
                      '  throwError "recursive proof failed"'])
        if "nonnull_globals" in plan:
            names = ", ".join(map(json.dumps, plan["nonnull_globals"]))
            lines.extend([f"theorem resets{i} : Solver.CallGraph.Ranked.resetNames {name} {spec} = [{names}] :=",
                          "  by decide +kernel",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``resets{i} do",
                          '  throwError "binding premise replay failed"'])
    return "\n".join([*lines, "end Recursion"])


def rank_blocks(cfg, sites, plans):
    """Longest path including all nested invocations, one pop per call."""
    labels = [b for b, _, _ in cfg]
    lengths = {b: n for b, n, _ in cfg}
    if len(lengths) != len(labels):
        return None
    for site in sites:
        if not site["targets"] or site["needs_ownership"] or not all(j in plans for j in site["targets"]):
            return None
        # The original instruction already pays for entry.
        lengths[labels[site["block"]]] += 1 + max(plans[j][1] for j in site["targets"])
    pending, incoming, degree = deque(), defaultdict(list), {}
    for b, _, targets in cfg:
        degree[b] = len(targets)
        if not targets:
            pending.append(b)
        for dst in targets:
            incoming[dst].append(b)
    credit = dict.fromkeys(labels, 0)
    seen = 0
    while pending:
        b = pending.popleft()
        seen += 1
        for src in incoming[b]:
            credit[src] = max(credit[src], lengths[b] + credit[b])
            degree[src] -= 1
            if not degree[src]:
                pending.append(src)
    if seen != len(labels):
        return None
    return [(b, n) for b, n in credit.items() if n], lengths["entry"] + credit["entry"]


def step_plan(rows, components, cfgs):
    plans = {}
    for component in components:
        if component["recursive"]:
            continue
        i = component["members"][0]
        if i in cfgs and not rows[i].get("binding_only") and (plan := rank_blocks(cfgs[i], rows[i]["sites"], plans)):
            plans[i] = plan
    return plans


def discharged(rows, indices):
    closed = set(indices)
    return [(i, s) for i, r in enumerate(rows) for s in r["sites"] if s["targets"]
            and not s["needs_ownership"] and all(j in closed for j in s["targets"])]


def baseline(row, key):
    return not row["sites"] and (key == "step_bound" or not row["scalar_sites"])


def coverage(rows, components, indices, uses, plans=None):
    key, title, ns = (("step_bound", "selected CPU step bound", "Budget") if plans is not None
                      else ("read_only", "per-CPU write exclusion", "ReadOnly"))
    closed = set(indices)
    for _, site in uses:
        site[key + "_discharged"] = True
    before = sum(baseline(rows[i], key) for i in indices)
    for i in indices:
        rows[i][key] = dict(residual=[], baseline=baseline(rows[i], key))
        if plans is not None:
            rows[i][key].update(ranks=plans[i][0], limit=plans[i][1],
                                saved_continuations=rows[i]["component_height"])
    return dict(property=title + " on emitted SSA with symbolic imports",
                machine="Solver.CallGraph.ReadOnly.machine", theorem=f"Solver.CallGraph.{ns}.verified",
                before=dict(ClosedForProperty=before, discharged_sites=0),
                after=dict(Extracted=len(rows), LocallyCertified=len(closed),
                           ConditionallyMachineVerified=len(closed), ClosedForProperty=len(closed),
                           discharged_sites=len(uses), indirect_sites=sum(s["indirect"] for _, s in uses),
                           sites_in_closed_callers=sum(i in closed for i, _ in uses),
                           callers_with_imports=sum(bool(rows[i]["sites"]) for i in indices),
                           indirect_in_closed_callers=sum(i in closed and s["indirect"] for i, s in uses),
                           longest_component_chain=max((rows[i]["component_height"] + 1
                                                        for i in indices), default=0),
                           recursive_components=sum(c["recursive"] and c["members"][0] in closed
                                                    for c in components)))


def render_property(rows, indices, uses, plans=None, *, memory=None):
    """Share the program partition, leaf comparison and site audits."""
    import forward

    if not indices:
        return ""
    mode = ""
    if memory:
        key, plans = memory
        ns = "Payload" if key == "Payload" else "Memory"
        ty = "Memory.Code"
        if key != "Payload":
            mode = " .order" if key == "AccessOrder" else " .defined"
        before = [i for i in indices if plans[i]["baseline"] is not None]
    else:
        key, ns, ty = (("step_bound", "Budget", "Code") if plans is not None
                       else ("read_only", "ReadOnly", "Image"))
        before = [i for i in indices if baseline(rows[i], key)]
        ty = f"{ns}.{ty}"
    namespace = "Replay" + (key if memory else ns)
    lines = [f"namespace {namespace}"]
    for i in before:
        name = f'Input{i}.fn_{extract.lean_symbol(rows[i]["name"])}'
        if memory:
            lines.append(forward.statement(i, name, key, plans[i]["baseline"]))
        elif plans is not None:
            lines.append(forward.statement(i, name, "StepBound", plans[i]))
        else:
            lines.append(f"theorem cert_{i} : Solver.EndToEnd.ReadOnly.Verified {name} :=\n"
                         "  Solver.EndToEnd.ReadOnly.verified (by decide +kernel)")

    def leaf(i):
        row = rows[i]
        name = f'Input{i}.fn_{extract.lean_symbol(row["name"])}'
        links = {}
        for s in row["sites"]:
            if links.setdefault(s["operand"], s["initial"]) != s["initial"]:
                raise ValueError("ambiguous SSA import")
        imports = ", ".join(f"({json.dumps(k)}, {v})" for k, v in links.items())
        body = f'⟨0x{row["implementation"]}, {name}, [{imports}]⟩'
        if memory:
            plan = plans[i]
            writes = str("store" in plan["footprint"]).lower()
            keys = "none" if plan["sources"] is None else "some " + json.dumps(plan["sources"])
            body = f'⟨{body}, {writes}, {json.dumps(plan["marked"])}, {keys}⟩'
        elif plans is not None:
            ranks, limit = plans[i]
            body = f"⟨{body}, {forward.pairs(ranks)}, {limit}⟩"
        return f"(.leaf {i} {body})"

    proofs = []

    def tree(lo, hi):
        if hi - lo == 1:
            return leaf(indices[lo])
        mid = (lo + hi) // 2
        return f"(.fork {indices[mid]} {tree(lo, mid)}\n{tree(mid, hi)})"

    checker = f"{ns}.checkPart{mode}"

    def split(lo, hi):
        if hi - lo <= 32:
            lines.append(f"def code{lo} : {ty} := {tree(lo, hi)}")
            proofs.append(f"theorem checked{lo} : {checker} graph program code{lo} = true "
                          ":= by decide +kernel")
            return f"code{lo}", f"checked{lo}"
        mid = (lo + hi) // 2
        a, ha = split(lo, mid)
        b, hb = split(mid, hi)
        return (f"(.fork {indices[mid]} {a} {b})",
                f"({ns}.combine {indices[mid]} {ha} {hb})")

    program, proof = split(0, len(indices))
    claim = f"{ns}.Verified{mode}"
    term = (f"ReadOnly.verified graphOK {proof} (by decide +kernel)" if ns == "ReadOnly"
            else f"{ns}.verified {proof}")
    lines.extend([f"def program : {ty} := {program}", *proofs,
                  f"theorem closed : {claim} program := {term}"])
    audits = ["``closed"]
    if ns == "Budget":
        lines.append(f"theorem depth : Budget.DepthVerified graph program := Budget.depthVerified {proof}")
        audits.append("``depth")
    for offset in range(0, len(uses), 64):
        entries = ", ".join(f'⟨{i}, {s["initial"]}⟩' for i, s in uses[offset:offset+64])
        lines.append(f"def uses{offset} : List ReadOnly.Use := [{entries}]\n"
                     f"theorem sites{offset} : {ns}.Discharged{mode} program uses{offset} :=\n"
                     f"  {ns}.discharge (g := graph) closed (by decide +kernel)")
        audits.append(f"``sites{offset}")
    lines.append("run_meta do\n  let env ← Lean.getEnv\n"
                 f"  unless (Klean.badAxiomsOf env [{', '.join(audits)}]).isEmpty do\n"
                 '    throwError "SSA audit failed"')
    if before:
        lines.append(f"  for i in ({before} : List Nat) do\n"
                     f'    unless Klean.constantOk env (Lean.Name.str (Lean.Name.mkSimple "{namespace}") s!"cert_{{i}}") do\n'
                     '      throwError "leaf audit failed"')
    lines.append(f"end {namespace}")
    return "\n".join(lines)


def result_scan(loaded, owned, rules):
    """Keep the exact same parsed SSA snapshot for linkage and return proofs."""
    functions, rows = [], []
    ambiguous, imports, symbols = indirect.table_imports({unit: text for unit, _, text in loaded})
    for unit, _, text in loaded:
        parsed = list(extract.iter_functions(text))
        rows.extend(scan_functions(unit, text, parsed, owned, rules, ambiguous, table_imports=imports[unit]))
        for fn in parsed:
            del fn["header"], fn["body"]
        functions.extend(parsed)
    return functions, rows, symbols


def result_bindings(rows):
    """The effect interface has a single name per direct import. Two
    occurrences with different ABIs cannot share a result guarantee."""
    bindings, edges = [], {}
    for i, row in enumerate(rows):
        names = {}
        for site in row["sites"]:
            if site["indirect"]:
                continue
            name = site["operand"][1:]
            ids = site["targets"]
            dst = ids[0] if len(ids) == 1 else None
            names[name] = dst if names.get(name, dst) == dst else None
        bindings.append(names)
        edges[i] = sorted({j for j in names.values() if j is not None})
    return bindings, edges


def result_plan(functions, rows):
    """Find direct dependencies bottom up, then require every alternative at
    each result-consuming site. Keep selector safety and returns independent."""
    import reduced_product as rp

    bindings, edges = result_bindings(rows)
    posts, plans, ranks = rp.analyze(functions, bindings, edges)
    consumers = []
    selectors = {}
    for i, (fn, row) in enumerate(zip(functions, rows, strict=True)):
        if any(ins["op"] in ("cbr", "switch") for _, _, ins in extract.instructions(fn)):
            proof = rp.dispatch(i, functions, bindings, posts, plans)
            if proof:
                selectors[i] = proof
        for site in row["sites"]:
            ins = fn["blocks"][site["block"]][1][site["index"]]
            if (ins["op"] == "call" and ins.get("result") and "checked" not in ins
                    and site["targets"] and all(posts[j] is not None for j in site["targets"])):
                consumers.append((i, site))

    returns = {}
    for i in sorted({j for _, site in consumers for j in site["targets"]}):
        if not re.fullmatch(r"ptr|i[1-9]\d*", functions[i]["ret"]):
            continue
        selected = rp.closure(i, plans[i], functions, bindings, plans)
        if selected:
            returns[i] = rp.compact(functions, selected)
    uses = [(i, s) for i, s in consumers if all(j in returns for j in s["targets"])]
    linked = {}
    routes = defaultdict(dict)
    for i, site in uses:
        if (site["indirect"] and not site["needs_ownership"] and site["operand"].startswith("%")
                and i not in selectors):
            routes[i][site["operand"]] = site
    for i, imports in routes.items():
        fn = functions[i]
        if not any(ins["op"] in ("cbr", "switch") for _, _, ins in extract.instructions(fn)):
            continue
        # One SSA register can occur at several sites. All must agree, including
        # unresolved occurrences. The checker rewrites the original body itself.
        if any(s["targets"] != imports[s["operand"]]["targets"] or s.get("needs_ownership")
               for s in rows[i]["sites"] if s["operand"] in imports):
            continue

        # Keep the full-word hull separate for each register. The reduced
        # product applies the effect response width after joining the slots.
        ports = {operand: "#indirect.result." + operand[1:] for operand in imports}
        reserved = {"#indirect.result", *ports.values()}
        if fn["name"] in reserved or not reserved.isdisjoint(bindings[i]):
            continue
        bounds = {operand: reduce(rp.hull, (returns[j][j].post for j in site["targets"]))
                  for operand, site in imports.items()}

        def substitute(ins):
            if ins["op"] == "call" and ins["operand"] in imports:
                return dict(ins, callee=ports[ins["operand"]], indirect=False)
            return ins

        linked_fn = dict(fn, blocks=[(label, list(map(substitute, block))) for label, block in fn["blocks"]])
        cuts = rp.infer(linked_fn, {ports[k]: v for k, v in bounds.items()})
        if cuts is not None and not extract.open_operand(rp.declaration(linked_fn)):
            linked[i] = (imports, cuts, bounds)
    for i in selectors.keys() | returns.keys() | linked.keys():
        rows[i]["definition_sha256"] = sha256(rp.declaration(functions[i]).encode()).hexdigest()
    return ranks, selectors, returns, uses, linked


def render_results(functions, rows, ranks, selectors, returns, uses, linked):
    import reduced_product as rp

    chunks, lines, audits = [], [], []

    def flush():
        if not audits:
            return
        for j in range(0, len(audits), 128):
            lines.append("run_meta do\n  let env ← Lean.getEnv\n"
                         f"  unless (Klean.badAxiomsOf env [{', '.join(audits[j:j+128])}]).isEmpty do\n"
                         '    throwError "return summary audit failed"')
        chunks.append("namespace ResultReplay\n" + "\n".join(lines) + "\nend ResultReplay")
        lines.clear()
        audits.clear()

    def record(name):
        audits.append(f"``{name}")
        if len(audits) >= 64 or sum(map(len, lines)) >= 750_000:
            flush()

    for i, selected in selectors.items():
        decls, names = rp.table(f"S{i}", functions, selected, ranks)
        lines.append(decls)
        lines.append(f"theorem selector{i} : Returns.Stable {names[0]}.fn [{', '.join(names)}] :=\n"
                     "  Returns.stable (by decide +kernel)")
        record(f"selector{i}")
    flush()
    first_result = len(chunks)
    for i, selected in returns.items():
        decls, names = rp.table(f"R{i}", functions, selected, ranks)
        lines.append(decls)
        lines.append(f"def body{i} : Returns.Body := ⟨{i}, 0x{rows[i]['implementation']}, "
                     f"{{ {names[0]} with selectors := false }}, [{', '.join(names[1:])}]⟩\n"
                     f"theorem result{i} : Returns.Verified graph body{i} :=\n"
                     "  Returns.verified (by decide +kernel)")
        record(f"result{i}")
    flush()
    first_use = len(chunks)
    groups = {}
    for i, site in uses:
        ids = site["targets"]
        slots = f'⟨{site["initial"]}, {site["updates"]}, {ids}⟩'
        key = (i, site["abi"], slots)
        if key in groups:
            continue
        k = groups[key] = len(groups)
        bodies = ", ".join(f"⟨body{j}, result{j}⟩" for j in ids)
        lines.append(f"def group{k} : Returns.Group graph := ⟨{i}, {site['abi']}, {slots}, [{bodies}]⟩\n"
                     f"theorem supplies{k} : Returns.Supplies group{k} :=\n"
                     "  Returns.supplies (by decide +kernel)")
        audits.append(f"``supplies{k}")
    for i, (imports, cuts, _) in linked.items():
        routes = []
        for operand, site in imports.items():
            slots = f'⟨{site["initial"]}, {site["updates"]}, {site["targets"]}⟩'
            k = groups[i, site["abi"], slots]
            routes.append(f"⟨{json.dumps(operand[1:])}, group{k}, supplies{k}⟩")
        fn = functions[i]
        name = f"Indirect{i}.fn_{extract.lean_symbol(fn['name'])}"
        lines.append(f"namespace Indirect{i}\n{rp.declaration(fn)}end Indirect{i}\n"
                     f"def routes{i} : List (Returns.Route graph) := [{', '.join(routes)}]\n"
                     f"theorem routed{i} : Returns.Linked routes{i} {name} {rp.certificate(cuts)} :=\n"
                     "  Returns.linked (by decide +kernel)")
        audits.append(f"``routed{i}")
    flush()
    return chunks, range(first_result, first_use)


def replay_results(header, chunks, results):
    """Replay the graph once. Only result proofs must be imported by later
    site proofs. A fresh module directory prevents reuse across snapshots."""
    prelude = ("open Solver.CallGraph Klean.Llvm\n"
               "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temp:
        directory = Path(temp)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [temp, env.get("LEAN_PATH")]))

        def check(name, code, export):
            path = directory / f"{name}.lean"
            path.write_text(code)
            cmd = ["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", "-R", temp]
            if export:
                cmd.extend(["-o", str(path.with_suffix(".olean"))])
            subprocess.run([*cmd, str(path)], cwd=ROOT, env=env, check=True)

        check("ResultGraph", header, True)
        imports = "import ResultGraph\n"
        for i, chunk in enumerate(chunks):
            name = f"ReturnPart{i}"
            deps = imports if i >= results.stop else "import ResultGraph\n"
            check(name, deps + prelude + chunk, i in results)
            if i in results:
                imports += f"import {name}\n"


def result_coverage(rows, ranks, selectors, returns, uses, linked):
    for i, (imports, _, bounds) in linked.items():
        rows[i]["symbolic_dispatch"] = dict(
            imports=list(imports), residual=[],
            return_ranges={k: dict(lower=v.lo, upper=v.hi) for k, v in bounds.items()})
    for i, plan in selectors.items():
        rows[i]["dispatch"] = dict(dependencies=list(plan)[1:], residual=[])
    for i, plan in returns.items():
        post = plan[i].post
        rows[i]["defined_return"] = dict(dependencies=list(plan)[1:], rank=ranks[i],
                                         lower=post.lo, upper=post.hi)
    for _, site in uses:
        site["defined_result"] = "requires_ownership" if site["needs_ownership"] else "symbolic"
    return dict(symbolic_dispatch=dict(property="defined selectors with symbolic table imports",
                                       theorem="Solver.CallGraph.Returns.linked",
                                       additional_callers=len(linked)),
                dispatch=dict(property="defined SSA selectors under poison refinement",
                              theorem="Solver.CallGraph.Returns.stable",
                              Extracted=len(rows), LocallyCertified=len(selectors),
                              ConditionallyMachineVerified=len(selectors), ClosedForProperty=len(selectors),
                              using_summaries=sum(bool(plan[i].dependencies) for i, plan in selectors.items())),
                defined_return=dict(property="successful SSA returns of referenced scalar implementations",
                                    theorem="Solver.CallGraph.Returns.verified",
                                    LocallyCertified=len(returns),
                                    using_summaries=sum(bool(plan[i].dependencies) for i, plan in returns.items()),
                                    symbolic_sites=sum(not s["needs_ownership"] for _, s in uses),
                                    indirect_sites=sum(s["indirect"] and not s["needs_ownership"] for _, s in uses),
                                    ownership_sites=sum(s["needs_ownership"] for _, s in uses)))


def replay(args, db, components, code, parts=None):
    if not args.propose_only:
        if parts is not None:
            replay_results(*parts)
        else:
            subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", "--stdin"],
                           input=code, text=True, cwd=ROOT, check=True)
        with db:
            db.executemany("INSERT OR REPLACE INTO summaries VALUES (?, ?)",
                           [(c["key"], json.dumps(c["effects"])) for c in components])


def write_report(args, stats, version, components, rows):
    report = dict(stats=stats, version=version, components=components,
                  required_frames=args.require_frame, owned=args.owned, rows=rows)
    if "ranked" in stats:
        report["identities"] = identities(rows, {i: r["ranked"] for i, r in enumerate(rows) if "ranked" in r})
    args.json.write_text(json.dumps(report, indent=1))


def dispatch_main(ap, args, paths, rules):
    import reduced_product as rp

    loaded = [(unit, path, path.read_text()) for unit, path in paths]
    functions, rows, symbols = result_scan(loaded, set(args.owned), rules)
    del loaded
    if not rows:
        ap.error("no definitions in input")
    for row in rows:
        row.pop("definition", None)
    try:
        graph = resolve(rows, rules, set(args.require_frame), symbols=symbols)
    except ValueError as err:
        ap.error(str(err))
    sources = [__file__, barrier.__file__, rp.__file__, indirect.__file__, summary.__file__, extract.__file__,
               summary.flow.__file__, ROOT / "lean-toolchain", ROOT / "lake-manifest.json",
               ROOT / "solver/Solver/Flow/SSA.lean", ROOT / "solver/Solver/Flow/Dispatch.lean",
               *sorted((ROOT / "solver/Solver/Llvm").glob("*.lean")),
               *sorted((ROOT / "solver/Solver/Core").glob("*.lean")),
               *sorted((ROOT / "solver/Solver/CallGraph").glob("*.lean"))]
    if args.pack:
        sources.append(args.pack)
    version = digest([VERSION, "dispatch", fingerprint(sources), sorted(args.owned), sorted(args.require_frame)])
    with closing(sqlite3.connect(args.cache or ":memory:")) as db:
        db.execute("CREATE TABLE IF NOT EXISTS summaries (id TEXT PRIMARY KEY, effects TEXT NOT NULL)")
        components, hits = infer(rows, graph, version, db)
        results = result_plan(functions, rows)
        header = "import Solver.CallGraph.Returns\n" + render(rows)
        chunks, exports = render_results(functions, rows, *results)
        code = "\n".join([header, "open Klean.Llvm", *chunks])
        if args.out_lean:
            args.out_lean.write_text(code)
        replay(args, db, components, code, (header, chunks, exports) if len(chunks) > 1 else None)
    stats = dict(functions=len(rows), components=len(components), cache_hits=hits,
                 recursive=sum(c["recursive"] for c in components), replayed=not args.propose_only)
    if not args.propose_only:
        stats.update(result_coverage(rows, *results))
    if args.json:
        write_report(args, stats, version, components, rows)
    print(json.dumps(stats))


def render(rows):
    def effects(names):
        if not set(names) <= {"write", "resource", "result"}:
            raise ValueError("unknown cached effect")
        return "[" + ", ".join("." + name for name in names) + "]"

    callbacks = []

    def call(site):
        if not site["targets"]:
            flags = [str(e in site["fallback"]).lower() for e in ("write", "resource")]
            return ".unknown " + " ".join(flags)
        if not site["indirect"]:
            return f'singletonSite {site["abi"]} {site["targets"][0]}'
        if "callback_inputs" in site:
            name = f"callback{len(callbacks)}"
            callbacks.append(object_frame.render(site, name))
            return f'.known {site["abi"]} {name}'
        return (f'.known {site["abi"]} ⟨{site["initial"]}, {site["updates"]}, '
                f'{site["targets"]}⟩')

    def body(row):
        # The checker uses site membership, so repeated identical effects
        # need only one witness. Relocation receipts address a call-site
        # ordinal, so rows that carry one keep every occurrence.
        calls = list(map(call, row["sites"]))
        if not any("relocations" in s or "installation" in s for s in row["sites"]):
            calls = dict.fromkeys(calls)
        sites = ", ".join(calls)
        return (f'⟨0x{row["implementation"]}, {row["component_height"]}, {row["abi_id"]}, {effects(row["direct"])}, '
                f'[{sites}], {effects(row["effects"])}⟩')

    def tree(lo, hi):
        if hi - lo == 1:
            return f"(.leaf {lo} {body(rows[lo])})"
        mid = (lo + hi) // 2
        return f"(.fork {mid} {tree(lo, mid)}\n{tree(mid, hi)})"

    parts, proofs = [], []

    def split(lo, hi):
        if hi - lo <= 128:
            parts.append(f"def part{lo} : Graph := {tree(lo, hi)}")
            proofs.append(f"theorem pass{lo} : checkPart graph part{lo} = true := by decide +kernel")
            return f"part{lo}", f"pass{lo}"
        mid = (lo + hi) // 2
        a, ha = split(lo, mid)
        b, hb = split(mid, hi)
        return f"(.fork {mid} {a} {b})", f"(combine {mid} {ha} {hb})"

    graph, proof = split(0, len(rows))
    return "\n".join(["""import Solver.CallGraph.Budget
import Solver.CallGraph.ObjectFrame
import Solver.AxiomGate
open Solver.CallGraph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def singletonSite (abi j : Nat) : Site := .known abi ⟨[j], [], [j]⟩
""", *callbacks, *parts, f"def graph : Graph := {graph}", *proofs,
        f"theorem graphOK : check graph = true := {proof}",
        "theorem replay : Verified graph := verified graphOK", """
run_meta do
  unless Klean.constantOk (← Lean.getEnv) ``replay do
    throwError "call graph audit failed"
"""])


def linked_plan(calls, edges, decoded, indexed):
    """Compute ranks and stack peaks on the reachable instruction graph.
    A call needs a summary for both its target and the resumed caller.
    A cycle with positive stack growth has no finite peak in this domain.
    """
    graph = {}
    todo = [c[1] for c in calls.values() if c]
    todo.extend(dst for _, slots, _ in indexed.values() for _, dst in slots)
    while todo:
        pc = todo.pop()
        if pc not in graph:
            graph[pc] = edges.get(pc, ())
            todo.extend(graph[pc])
    marks, cycles = {}, set()
    for rank, component in enumerate(tarjan(graph)):
        group = set(component)
        if any(pc not in edges or (pc in calls and edges[pc][1] in group) for pc in group):
            continue
        deps = [(dst, 8 if pc in calls and i == 1 else 0)
                for pc in group for i, dst in enumerate(edges[pc]) if dst not in group]
        if any(dst not in marks for dst, _ in deps):
            continue
        depth = max((marks[dst][1] + push for dst, push in deps), default=0)
        if len(group) > 1 or component[0] in graph[component[0]]:
            cycles.update(group)
        for pc in component:
            marks[pc] = rank, depth
    plans = {}
    for site, call in calls.items():
        if site in indexed:
            after, slots, data = indexed[site]
            targets = sorted({dst for _, dst in slots})
        elif call:
            after, dst, slot, data = call
            slots = [] if slot is None else [(slot, dst)]
            targets = [dst]
        else:
            continue
        if after not in decoded:
            continue
        nodes = set()
        if all(dst in marks for dst in targets):
            for dst in targets:
                if dst not in plans:
                    seen, todo = set(), [dst]
                    while todo:
                        pc = todo.pop()
                        if pc not in seen:
                            seen.add(pc)
                            todo.extend(edges[pc])
                    plans[dst] = seen
                nodes.update(plans[dst])
        complete = bool(nodes) and site not in nodes and after not in nodes
        if not complete:
            # Keep the entry proof for a checked table. Do not use it to
            # discharge a return path or silently drop a difficult target.
            if not slots or after in targets or site in targets:
                continue
            nodes = set()
        depth = max(marks[dst][1] for dst in targets) if complete else 0
        yield dict(site=site, continuation=after, targets=targets, slots=slots, data=data,
                   stack_bytes=8+depth, cyclic=complete and bool(cycles & nodes),
                   through_return=complete, requires_selector=site in indexed,
                   nodes=[(pc, *marks[pc]) for pc in sorted(nodes)])


def linked_replay(lines, text, plans, chunk):
    def render(plan):
        pc = plan["site"]
        rows = ", ".join(f"({a}, {rank}, {depth}, {chunk(a)})" for a, rank, depth in plan["nodes"])
        selector = str(plan["requires_selector"]).lower()
        return (f"⟨{pc}, {chunk(pc)}, {chunk(plan['continuation'])}, {plan['slots']}, {plan['targets']}, "
                f"{plan['stack_bytes']}, [{rows}], {selector}⟩")

    lines.insert(0, "import Solver.CallGraph.Linked")
    lines.append("open Solver.CallGraph.Linked")
    groups = defaultdict(list)
    for plan in plans:
        groups[plan["data"], str(plan["through_return"]).lower()].append(plan)
    batch = 0
    for (data, mode), rows in groups.items():
        for start in range(0, len(rows), 16):
            part = rows[start:start+16]
            cert = f"calls{batch}"
            for plan in part:
                plan["theorem"] = cert
            vals = ",\n  ".join(map(render, part))
            lines += [f"def cuts{batch} : List Call := [\n  {vals}]",
                      f"theorem {cert} : ∀ r ∈ cuts{batch}, Solver.CallGraph.Linked.Receipt binary image r {mode} :=",
                      f"  Solver.CallGraph.Linked.batch {mode} parsed ok{text} mem{text} ok{data} mem{data} (by decide +kernel)",
                      f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{cert} do "
                      'throwError "linked call audit failed"']
            batch += 1
    return "\n".join(lines) + "\n"


def linked_main(ap, args):
    if args.pack or args.dispatch or args.owned or args.require_frame or args.cache or getattr(args, "memory", False):
        ap.error("--linked consumes ELF bytes only")
    sys.path.insert(0, str(ROOT))
    from solver.isa import pointers

    path = args.linked.resolve()
    raw = path.read_bytes()
    loads, lines = pointers.header(raw, path)
    text, decoded, calls, edges, chunk, indexed = indirect.linked_graph(path, raw, loads, ROOT)
    base, _, length, _ = loads[text]
    proposals = [r for r in linked_plan(calls, edges, decoded, indexed)
                 if all(base <= pc < base + length for pc in r["targets"])]
    proposals.sort(key=lambda r: (not r["slots"], not r["through_return"], -r["stack_bytes"], not r["cyclic"], r["site"]))
    plans = proposals[:args.max_sites]
    code = linked_replay(lines, text, plans, chunk)
    if args.out_lean:
        args.out_lean.write_text(code)
    if not args.propose_only:
        subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", "--stdin"],
                       input=code, text=True, cwd=ROOT, check=True)
    if raw != path.read_bytes():
        raise ValueError("ELF changed during replay")
    stats = dict(property="sequential call prefixes through the saved continuation at link addresses",
                 sha256=sha256(raw).hexdigest(), Extracted=len(calls), proposed=len(proposals),
                 selected=len(plans), replayed=not args.propose_only)
    if not args.propose_only:
        verified = [r for r in plans if r["through_return"]]
        closed = [r for r in verified if not r["requires_selector"]]
        stats.update(LocallyCertified=len(verified), ConditionallyMachineVerified=len(verified),
                     ClosedForProperty=len(closed), indirect=sum(bool(r["slots"]) for r in closed),
                     nested=sum(r["stack_bytes"] > 8 for r in closed), cyclic=sum(r["cyclic"] for r in closed),
                     entry_only=len(plans)-len(verified),
                     indexed_with_selector_premise=sum(r["requires_selector"] for r in plans))
    if args.json:
        args.json.write_text(json.dumps(dict(stats=stats, calls=plans), indent=1))
    print(json.dumps(stats))


def slot_targets(rows, definitions):
    """Graph indices whose definitions bind relocation names. A column with a
    target lacking an emitted definition loses its relocation receipt."""
    targets = set()
    for row in rows:
        for site in row["sites"]:
            if "relocations" not in site:
                continue
            if any(j not in definitions for j in site["initial"]):
                del site["relocations"]
            else:
                targets.update(site["initial"])
    for i, row in enumerate(rows):
        for site in row["sites"]:
            if binding := site.get("installation"):
                targets.update((i, binding["writer"], *site["initial"]))
    return sorted(targets)


def render_targets(rows):
    """The extracted definitions every relocation column selects by graph index."""
    indices = sorted({j for row in rows for site in row["sites"] if "relocations" in site
                      for j in site["initial"]})

    return target_image(rows, indices, "targets")


def target_image(rows, indices, label):
    def tree(lo, hi):
        if hi - lo == 1:
            i = indices[lo]
            name = f'Input{i}.fn_{extract.lean_symbol(rows[i]["name"])}'
            return f'(.leaf {i} ⟨0x{rows[i]["implementation"]}, {name}, []⟩)'
        mid = (lo + hi) // 2
        return f"(.fork {indices[mid]} {tree(lo, mid)}\n{tree(mid, hi)})"

    return f"def {label} : Solver.CallGraph.ReadOnly.Image := {tree(0, len(indices))}"


def render_relocations(rows, paths):
    """One kernel-checked receipt per (caller, call-site ordinal) column."""
    obj, image = paths
    lines = ["namespace SlotReplay", "open Solver.Binary.Artifact Solver.CallGraph.Relocation",
             f"noncomputable def obj : File := load_map% {json.dumps(str(obj.resolve()))}",
             f"noncomputable def linked : File := load_map% {json.dumps(str(image.resolve()))}"]
    # Reads come from extraction alone, before any relocation is matched.
    reads = [f'⟨{i}, {ordinal}, [' +
             ", ".join(f'({list(table.encode())}, {offset})' for table, offset in site["slots"]) + ']⟩'
             for i, row in enumerate(rows) for ordinal, site in enumerate(row["sites"])
             if site.get("relocations")]
    lines.append(f'def reads : List Read := [{", ".join(reads)}]')
    if reads:
        lines.append(render_targets(rows))
    count = 0
    for i, row in enumerate(rows):
        for ordinal, site in enumerate(row["sites"]):
            if not site.get("relocations"):
                continue
            entries = []
            for (table, offset), j, r in zip(site["slots"], site["initial"], site["relocations"], strict=True):
                entries.append(render_entry(rows, table, offset, j, r))
            key = f'{i}_{ordinal}'
            lines.append(f'def column{key} : Column := ⟨{i}, {ordinal}, [{", ".join(entries)}]⟩')
            lines.append(f'theorem bound{key} : column{key}.Bound graph targets reads obj linked :=\n'
                         f'  Column.bound (by decide +kernel)')
            count += 1
    lines.append("end SlotReplay")
    return "\n".join(lines) if count else ""


def installed_modules(rows, inputs):
    """Share the installer proof across all reads of one field."""
    groups = defaultdict(list)
    indices = set()
    for i, r in enumerate(rows):
        for k, s in enumerate(r["sites"]):
            if a := s.get("installation"):
                groups[a["writer"], a["phi"], a["field"]].append((i, k, s))
                indices.update((i, a["writer"], *s["initial"]))
    if not groups:
        return
    prelude = ("open Solver.CallGraph.Relocation\nnamespace SlotReplay\n"
               "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
    lines = [f"import {inputs}\nimport Images\n" + prelude, target_image(rows, sorted(indices), "installed")]
    uses = []
    for number, ((writer, reg, field), sites) in enumerate(groups.items()):
        site = sites[0][2]
        entries = [render_entry(rows, rows[writer]["name"], r["offset"], j, r)
                   for j, r in zip(site["initial"], site["installation"]["records"], strict=True)]
        lines.append(f'def family{number} : Installation := '
                     f'⟨{writer}, {json.dumps(reg)}, {field}, [{", ".join(entries)}]⟩')
        lines.append(f"theorem stored{number} : family{number}.Bound graph installed obj linked := "
                     "Installation.bound (by decide +kernel)")
        for i, k, _ in sites:
            uses.append(f"theorem use{i}_{k} : Use.Bound graph installed obj linked family{number} "
                        f"⟨{i}, {k}⟩ := Use.bound stored{number} (by decide +kernel)")
    yield "InstallProof", "\n".join(lines) + "\nend SlotReplay\n"
    for i in range(0, len(uses), 32):
        yield f"UseProof{i}", ("import InstallProof\n" + prelude +
                               "\n".join(uses[i:i+32]) + "\nend SlotReplay\n")


def render_entry(rows, table, offset, j, r):
    symbols = ", ".join("⟨" + ", ".join(map(str, r[key])) + "⟩" for key in
                        ("input_object", "input_function", "object", "function"))
    return (f'⟨{j}, {list(table.encode())}, {list(rows[j]["name"].encode())}, {offset}, '
            f'{r["rela"]}, {r["index"]}, {symbols}, {r["ph"]}, {r["file_offset"]}⟩')


def check_module(output, name, code):
    path = output / (name + ".lean")
    path.write_text(code)
    subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true",
                    "-R", output, "-o", path.with_suffix(".olean"), path],
                   env={**os.environ, "LEAN_PATH": str(output)}, cwd=ROOT, check=True)


def snapshot_inputs(units, elf):
    """Reuse the partitioned replay's graph, static discovery and rankings."""
    from solver.Solver.CallGraph import replay as modules

    rows, components, bodies, ranked = modules.propose(units, None)
    if not elf:
        return rows, components, bodies, ranked
    indirect.relocation_slots(*elf, rows, indirect.installed_fields(units, rows))
    graph = {i: sorted({j for s in r["sites"] for j in s["targets"]}) for i, r in enumerate(rows)}
    needed = set()
    for i, r in enumerate(rows):
        for key in ("rank", "component_height", "effects"):
            del r[key]
        for s in r["sites"]:
            s.pop("call_abi", None)
            if "installation" in s:
                needed.update((i, s["installation"]["writer"]))
            if "installation" in s or "relocations" in s:
                needed.update(s["initial"])
    with closing(sqlite3.connect(":memory:")) as db:
        db.execute("CREATE TABLE summaries (id TEXT PRIMARY KEY, effects TEXT NOT NULL)")
        components, _ = infer(rows, graph, VERSION, db)
    single = {c["members"][0] for c in components if c["recursive"] and len(c["members"]) == 1}
    ranked = {i: plan for i, plan in ranked.items() if i in single}

    # Identity evidence can use extracted definitions with assembly and
    # unsupported statements. Never put them into an execution closure.
    missing = defaultdict(dict)
    for i in needed - bodies.keys():
        missing[rows[i]["unit"]][rows[i]["name"]] = i
    for unit, names in missing.items():
        for fn in extract.iter_functions(units[unit]):
            if fn["name"] in names:
                i = names[fn["name"]]
                out = StringIO()
                extract.emit_lean_fn(out, fn)
                definition = out.getvalue().split("\ndef asmSites_")[0]
                cfg = []
                if len(fn["blocks"]) == 1 and not extract.has_extram(definition) and not extract.open_operand(definition):
                    label, block = fn["blocks"][0]
                    if label == "entry" and block and block[-1]["op"] == "ret":
                        cfg = [(label, len(block), [])]
                bodies[i] = (definition, cfg)
                rows[i]["binding_only"] = True
    return rows, components, bodies, ranked


def own_properties(rows, bodies, inputs):
    """Returning-call properties charge only the selected invocation."""
    lines = [f"import {inputs}", "open Solver.EndToEnd", "set_option maxRecDepth 100000",
             "set_option maxHeartbeats 0"]
    for j in sorted({j for r in rows for s in r["sites"]
                     if "relocations" in s or "installation" in s for j in s["targets"]}):
        if j not in bodies:
            continue
        row = rows[j]
        name = f'Input{j}.fn_{extract.lean_symbol(row["name"])}'
        _, cfg = bodies[j]
        if not cfg:
            continue
        if plan := rank_blocks(cfg, [], {}):
            ranks = ", ".join(f"({json.dumps(b)}, {n})" for b, n in plan[0])
            lines.append(f"theorem steps{j} : StepBound.VerifiedReturning {name} [{ranks}] {plan[1]} := "
                         "StepBound.verifiedReturning (by decide +kernel)")
            row["own_steps"] = plan[1]
        if (not row.get("binding_only") and "write" not in row["direct"]
                and not any(s["operand"].startswith("@llvm.") for s in row["sites"])):
            lines.append(f"theorem quiet{j} : ReadOnly.VerifiedReturning {name} := "
                         "ReadOnly.verifiedReturning (by decide +kernel)")
            row["own_read_only"] = True
    return "\n".join(lines)


def identities(rows, ranked):
    return dict(scope=dict(structural="checked acyclic input covering all recursive field loads",
                           installed="load observes the indicated installation on this receiver",
                           initializer="linked initial contents, subject to selector and preservation",
                           symbolic="no ELF receipt",
                           own="returning SSA invocation only, excluding callees and assembly execution",
                           frame="projected effects under table, external and execution bindings"),
                recursive=[dict(row=i, name=rows[i]["name"], unit=rows[i]["unit"],
                                implementation=rows[i]["implementation"], measure=p["measure"],
                                fields=p.get("fields"), block_bound=bool(p["order"]),
                                theorem=("Solver.CallGraph.Structural.depthVerified"
                                         if p["measure"] == "structural" and not p["order"]
                                         else "Solver.CallGraph.Structural.verified" if p["measure"] == "structural"
                                         else "Solver.CallGraph.Ranked.verified"))
                           for i, p in sorted(ranked.items())],
                indirect=indirect.identity_report(rows))


def snapshot_modules(rows, components, bodies, ranked, elf):
    from solver.Solver.CallGraph import replay as modules

    inputs = "GraphProof"
    images = False
    for name, code in modules.replay_modules(rows, components, bodies, ranked, elf):
        if name.startswith("Inputs"):
            inputs = name
        if name == "Images":
            images = True
        yield name, code
    if not images and any("installation" in s for r in rows for s in r["sites"]):
        obj, linked = elf
        yield "Images", ("import Solver.Certificate.LoadMap\nimport Solver.CallGraph.Relocation\n"
                         "namespace SlotReplay\nopen Solver.Binary.Artifact\n"
                         f"noncomputable def obj : File := load_map% {json.dumps(str(obj.resolve()))}\n"
                         f"noncomputable def linked : File := load_map% {json.dumps(str(linked.resolve()))}\n"
                         "end SlotReplay\n")
    yield from installed_modules(rows, inputs)
    yield "OwnProof", own_properties(rows, bodies, inputs)


def snapshot_report(rows, components, ranked):
    from solver.Solver.CallGraph import replay as modules

    report = modules.report(rows, components, ranked)
    report["identities"] = identities(rows, ranked)
    totals = report["identities"]["indirect"]["totals"]
    stats = report["stats"]
    stats["indirect_properties"] = totals
    stats["elf_bound_sites"] = totals["initializer"]["sites"] + totals["installed"]["sites"]
    stats["ranked"]["structural"] = sum(p["measure"] == "structural" for p in ranked.values())
    return report


def snapshot_main(args, paths):
    sys.path.insert(0, str(ROOT))
    units = {unit: path.read_text() for unit, path in paths}
    rows, components, bodies, ranked = snapshot_inputs(units, args.slot_elf)
    del units
    if not rows:
        raise ValueError("no definitions in input")
    with tempfile.TemporaryDirectory() as tmp:
        for name, code in snapshot_modules(rows, components, bodies, ranked, args.slot_elf):
            check_module(Path(tmp), name, code)
    report = snapshot_report(rows, components, ranked)
    if args.json:
        args.json.write_text(json.dumps(report, indent=1))
    print(json.dumps(report["stats"]))


def main():
    import forward

    ap = argparse.ArgumentParser(description=__doc__)
    inputs = ap.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--linked", type=Path, help="replay linked x86-64 call sites in .text")
    ap.add_argument("--max-sites", type=int, help="limit linked replay, prioritizing indirect and nested calls")
    inputs.add_argument("--work-dir", type=Path, help="snapshot of .ll translation units")
    inputs.add_argument("--ir", type=Path, help="one .ll translation unit")
    ap.add_argument("--snapshot", action="store_true",
                    help="partitioned whole-snapshot replay with static fields and identity breakdown")
    ap.add_argument("--slot-elf", type=Path, nargs=2, metavar=("OBJECT", "IMAGE"),
                    help="also replay matched x86-64 ELF64 relocation and linked slot bytes")
    ap.add_argument("--pack", type=Path)
    ap.add_argument("--dispatch", action="store_true",
                    help="replay scalar return summaries and selector proofs on emitted SSA")
    ap.add_argument("--closed-dso", action="store_true",
                    help="assume all incoming calls to dso_local definitions are in this SSA snapshot")
    ap.add_argument("--owned", action="append", default=[], help="mutable global with ownership obligation")
    ap.add_argument("--require-frame", action="append", default=[],
                    metavar="IMPLEMENTATION:BLOCK:INDEX:EFFECT",
                    help="require an external resource or write frame as a theorem premise "
                         "at an unresolved site identified by --json")
    ap.add_argument("--memory", action="store_true",
                    help="replay access order and defined stores across symbolic imports")
    ap.add_argument("--cache", type=Path, help="SQLite summary cache")
    ap.add_argument("--json", type=Path)
    ap.add_argument("--out-lean", type=Path)
    ap.add_argument("--propose-only", action="store_true", help="skip replay and cache writes")
    args = ap.parse_args()
    if args.slot_elf and (args.dispatch or args.linked or args.memory):
        ap.error("--slot-elf requires the default SSA replay")
    if args.closed_dso and (args.dispatch or args.linked):
        ap.error("--closed-dso requires SSA summary replay")
    if args.max_sites is not None and (not args.linked or args.max_sites < 1):
        ap.error("--max-sites expects a positive count and --linked")
    if args.snapshot and (not args.work_dir or args.dispatch or args.memory or args.pack or args.owned
                          or args.require_frame or args.closed_dso or args.out_lean or args.propose_only or args.cache):
        ap.error("--snapshot takes --work-dir and optional --slot-elf and --json")
    if args.linked:
        return linked_main(ap, args)
    paths = ([(args.ir.name, args.ir)] if args.ir else
             [(p.relative_to(args.work_dir).as_posix(), p) for p in sorted(args.work_dir.rglob("*.ll"))])
    rules = summary.load_pack(args.pack) if args.pack else {}
    if args.snapshot:
        return snapshot_main(args, paths)
    if args.dispatch:
        return dispatch_main(ap, args, paths, rules)
    loaded = [(unit, path, path.read_text()) for unit, path in paths]
    ambiguous, imports, symbols = indirect.table_imports({unit: text for unit, _, text in loaded})
    rows = [r for unit, path, text in loaded
            for r in scan(unit, path, set(args.owned), rules, ambiguous, text, memory=args.memory,
                          table_imports=imports[unit], closed_dso=args.closed_dso)]
    object_frame.propose(rows, {unit: text for unit, _, text in loaded})
    for row in rows:
        del row["callback_scope"]
    del loaded, imports
    if not rows:
        ap.error("no definitions in input")
    definitions, cfgs, candidates = {}, {}, {}
    for i, r in enumerate(rows):
        if candidate := r.pop("recursion", None):
            candidates[i] = candidate
        if body := r.pop("body"):
            definition, cfgs[i] = body
            definitions[i] = definition
            r["definition_sha256"] = sha256(definition.encode()).hexdigest()
    try:
        graph = resolve(rows, rules, set(args.require_frame), symbols=symbols)
    except ValueError as err:
        ap.error(str(err))
    sources = [__file__, barrier.__file__, forward.__file__, indirect.__file__, object_frame.__file__,
               summary.__file__, extract.__file__, summary.flow.__file__,
               ROOT / "lean-toolchain", ROOT / "lake-manifest.json",
               ROOT / "solver/Solver/Machine/Relocation.lean",
               ROOT / "solver/Solver/Flow/ReadOnly.lean",
               ROOT / "solver/Solver/Flow/StepBound.lean",
               ROOT / "solver/Solver/Flow/DefinedStores.lean",
               ROOT / "solver/Solver/Flow/AccessOrder.lean",
               ROOT / "solver/Solver/Certificate/Cutpoint.lean",
               ROOT / "solver/Solver/Flow/SSA.lean",
               ROOT / "solver/Solver/Llvm/Private.lean",
               ROOT / "solver/Solver/Llvm/Memory.lean",
               ROOT / "solver/Solver/Llvm/Effect.lean",
               ROOT / "solver/Solver/Llvm/Semantics.lean",
               *sorted((ROOT / "solver/Solver/Core").glob("*.lean")),
               *sorted((ROOT / "solver/Solver/CallGraph").glob("*.lean"))]
    if args.slot_elf:
        sys.path.insert(0, str(ROOT))
        indirect.relocation_slots(*args.slot_elf, rows)
    if args.memory:
        import reduced_product
        sources.append(reduced_product.__file__)
    if args.pack:
        sources.append(args.pack)
    version = digest([VERSION, fingerprint(sources), args.memory, args.closed_dso,
                      sorted(args.owned), sorted(args.require_frame)])
    if args.memory:
        # Keep the transient search facts out of cached effect summaries.
        facts = {i: row.pop("memory", None) for i, row in enumerate(rows)}
    with closing(sqlite3.connect(args.cache or ":memory:")) as db:
        db.execute("CREATE TABLE IF NOT EXISTS summaries (id TEXT PRIMARY KEY, effects TEXT NOT NULL)")
        components, hits = infer(rows, graph, version, db)
        if args.memory:
            memory = memory_plans(rows, graph, components, cfgs, facts)
            chosen = set().union(*memory.values())
            header = "import Solver.CallGraph.Payload\n" + render(rows)
            memory_sites = {key: memory_uses(rows, plan) for key, plan in memory.items()}
            proofs = [render_property(rows, sorted(plan), memory_sites[key], memory=(key, plan))
                      for key, plan in memory.items()]
        else:
            indices = read_only_plan(rows, components, definitions)
            plans = step_plan(rows, components, cfgs)
            uses = discharged(rows, indices)
            bounded_uses = discharged(rows, plans)
            ranked = {c["members"][0]: candidates[c["members"][0]] for c in components
                      if c["recursive"] and len(c["members"]) == 1 and c["members"][0] in candidates}
            chosen = set(indices) | plans.keys() | ranked.keys()
            if args.slot_elf:
                chosen |= set(slot_targets(rows, definitions))
            header = render(rows)
            proofs = [render_property(rows, indices, uses), render_property(rows, sorted(plans), bounded_uses, plans),
                      render_ranked(rows, ranked)]
        inputs = [f"namespace Input{i}\n{definitions[i]}\nend Input{i}" for i in sorted(chosen)]
        code = "\n".join([header, "open Klean.Llvm", *inputs, *proofs])
        if args.slot_elf:
            code = "import Solver.Certificate.LoadMap\nimport Solver.CallGraph.Relocation\n" + code + "\n" + render_relocations(rows, args.slot_elf)
        if args.out_lean:
            args.out_lean.write_text(code)
        replay(args, db, components, code)
    stats = dict(functions=len(rows), components=len(components), cache_hits=hits,
                 recursive=sum(c["recursive"] for c in components),
                 resolved_indirect=sum(bool(s["targets"]) and s["indirect"]
                                       for r in rows for s in r["sites"]),
                 callback_sites=sum("callback_inputs" in s for r in rows for s in r["sites"]),
                 scalar_sites=sum(len(r["scalar_sites"]) for r in rows),
                 open_sites=sum(not s["targets"] for r in rows for s in r["sites"]),
                 frames={e: sum(e not in r["effects"] for r in rows) for e in ("resource", "write")},
                 replayed=not args.propose_only)
    stats["indirect_sites"] = sum(s["indirect"] for r in rows for s in r["sites"])
    if args.slot_elf and not args.propose_only:
        stats["relocated_sites"] = sum("relocations" in s for r in rows for s in r["sites"])
    if args.closed_dso:
        stats["assumes_closed_dso"] = True
    if args.memory and not args.propose_only:
        stats.update(memory_coverage(rows, memory, memory_sites))
    elif not args.propose_only:
        stats["read_only"] = coverage(rows, components, indices, uses)
        stats["step_bound"] = coverage(rows, components, plans, bounded_uses, plans)
        for i, plan in ranked.items():
            rows[i]["ranked"] = plan
        stats["ranked"] = dict(theorem="Solver.CallGraph.Ranked.verified",
                               structural_theorem="Solver.CallGraph.Structural.verified",
                               structural=sum(p["measure"] == "structural" for p in ranked.values()),
                               property="SSA control projection with atomic non-self imports",
                               candidates=sum(len(c["members"]) for c in components if c["recursive"]),
                               depth=len(ranked), block_bound=sum(bool(p["order"]) for p in ranked.values()))
        stats["step_bound"]["depth_theorem"] = "Solver.CallGraph.Budget.depthVerified"
    if args.json:
        write_report(args, stats, version, components, rows)
    print(json.dumps(stats))


if __name__ == "__main__":
    main()
