"""Sparse forward search. Only audited, empty-ledger SSA certificates get receipts."""
from collections import Counter, deque
from dataclasses import dataclass, replace
from hashlib import sha256
import json
import os
import re
import subprocess

import cache
import reduced_product
import scc_summary
from summary import extract

TERMS = {"br", "cbr", "switch", "ret", "unreachable"}
BINARY = {"add", "sub", "mul", "and", "or", "xor", "icmp"}
CAST = {"zext", "sext", "trunc", "inttoptr", "ptrtoint"}
TITLES = ("Dispatch", "DefinedStores", "AccessOrder", "StepBound")
HEADER = "import Solver.Certificate.InductiveBound\n" + reduced_product.HEADER


def edges(term):
    return set(reduced_product.successors(term)) | {l.lstrip("%") for l in term.get("other", ())}


def cycles(graph):
    return [c for c in scc_summary.tarjan(graph) if len(c) > 1 or c[0] in graph[c[0]]]


def cyclic(fn):
    """Count functions, including rejected bodies and unreachable cycles."""
    blocks = dict(fn["blocks"])
    return bool(cycles({l: edges(b[-1]) & blocks.keys() if b else set()
                        for l, b in blocks.items()}))


def known(words, value):
    return value in words or (value and not value.startswith("%") and
                              extract.lean_val(value) not in
                              ("Val.undef", "Val.poison", extract.UNSUPPORTED, extract.UNSIZED))


def produces(words, ins):
    op = ins["op"]
    if op == "freeze":
        return True
    if any(ins.get("flags", {}).values()):
        return False
    if op in BINARY:
        fields = ("lhs", "rhs")
    elif op in CAST:
        fields = ("v",)
    elif op == "select":
        fields = ("cond", "t", "f")
    else:
        return False
    return all(known(words, ins[k]) for k in fields)


@dataclass(frozen=True)
class State:
    words: frozenset
    written: bool = False

    def join(self, other):
        # A register must be defined on every edge. A write on any
        # predecessor makes a following read unsafe for this projection.
        return State(self.words & other.words, self.written or other.written)

    def advance(self, body):
        words = set(self.words)
        written = self.written
        ordered = True
        for ins in body[:-1]:
            if ins["op"] == "store":
                written = True
            if ins["op"] == "load" and written:
                ordered = False
            if name := ins.get("result"):
                good = produces(words, ins)
                words.discard(name)
                if good:
                    words.add(name)
        return State(frozenset(words), written), ordered


def lifetime_marker(ins):
    """Mirror Klean.Llvm.lifetimeMarker on a direct call."""
    return ins["op"] == "call" and not ins.get("indirect") and "checked" not in ins and \
        re.match(r"llvm\.lifetime\.(start|end)", ins.get("callee") or "") is not None


def intrinsic(ins):
    """Propose only direct calls handled internally by the word evaluator.

    Covers Klean.Llvm.scalarCall intrinsics, llvm.assume and lifetime
    markers. A marker has no result, so it never enters store_definitions.
    """
    if ins["op"] != "call" or ins.get("indirect") or "checked" in ins:
        return False
    if lifetime_marker(ins):
        return True
    # The emitter writes an assumption as a step which changes nothing.
    if ins.get("callee") == "llvm.assume":
        return True
    match = re.fullmatch(r"llvm\.(fshl|fshr|umin|umax|smin|smax|abs|uadd\.sat|usub\.sat|sadd\.sat|ssub\.sat|ctlz|cttz|ctpop|bitreverse|bswap)\.i([1-9][0-9]*)",
                         ins.get("callee") or "")
    return match is not None and (match[1] != "bswap" or int(match[2]) % 16 == 0)


def store_definitions(fn):
    """Keep only word-producing candidates for the store checkers."""
    ops = BINARY | CAST | {"select", "freeze", "gep"}
    return [ins for _, _, ins in extract.instructions(fn) if ins.get("result") and
            (ins["op"] in ops or (intrinsic(ins) and
                                  reduced_product.TOTAL_INTRINSIC.fullmatch(ins["callee"])))]


def store_sources(initial, definitions):
    """Close over definitions in any block order. These facts are not
    Dispatch cutpoints. Lean checks every binding of each proposed key."""
    keys = set(initial)
    while True:
        size = len(keys)
        for ins in definitions:
            if ins["result"] in keys:
                continue
            if ins["op"] == "gep":
                defined = known(keys, ins["base"]) and all(known(keys, v) for _, v in ins["steps"])
            elif ins["op"] == "call":
                # Only word-preserving internal calls enter store_definitions.
                defined = all(known(keys, arg) for arg in ins["args"])
            else:
                defined = produces(keys, ins)
            if defined:
                keys.add(ins["result"])
        if len(keys) == size:
            return keys


def solve(fn, *, loop_visits=0, calls=False, product=None, step_only=False):
    """With calls, only a ranked StepBound is proposed, for the returning-call machine."""
    blocks = dict(fn["blocks"])
    if "entry" not in blocks or len(blocks) != len(fn["blocks"]):
        return {}
    graph, lengths = {}, {}
    ops = Counter()
    stores = []
    for b, body in blocks.items():
        if not body or body[-1]["op"] not in TERMS:
            return {}
        for ins in body[:-1]:
            op = ins["op"]
            if op in TERMS or op in {"invoke", "extram", "callbr"} | (set() if calls else {"call_asm"}):
                return {}
            if op == "call":
                if "checked" in ins:
                    ops["checked"] += 1
                elif lifetime_marker(ins):
                    # A marker runs no code and binds no callee, like a scalar.
                    ops["marker"] += 1
                elif not intrinsic(ins) and not calls:
                    if ins.get("indirect"):
                        return {}
                    ops["external"] += 1
            ops[op] += 1
            if op == "store":
                match = re.match(r"store (?:volatile )?(?:i\d+|ptr) ([-%@\w.$]+), ptr ", ins["raw"])
                stores.append(match[1] if match else None)
        term = body[-1]
        ops[term["op"]] += 1
        graph[b] = edges(term)
        if not graph[b] <= blocks.keys():
            return {}
        lengths[b] = block_cost(body)

    if ops["external"]:
        # Only the caller budget quantifies over arbitrary direct call replies.
        if plan := linear_bound(fn, blocks, graph):
            return {"CallerBound": plan}
        return {}

    if calls or step_only:
        # The sweep already has entry states indexed by incoming edge.
        # Use their reachable blocks instead of running the separate
        # word/write analysis, which serves other properties. Narrowing
        # can omit infeasible edges, so complete the static CFG as needed.
        if not cycles(graph):
            return {}
        product = product or reduced_product.ReducedProduct(fn)
        reached = {dst for _, dst in product.step_cuts or ()} or {"entry"}
        if reached != blocks.keys():
            todo = list(reached)
            while todo:
                new = graph[todo.pop()] - reached
                reached.update(new)
                todo.extend(new)
            if reached != blocks.keys():
                return {}
        ranked = inductive_bound(fn, blocks, graph, product)
        plan = ranked[0] if ranked else linear_bound(fn, blocks, graph)
        if not plan and not calls:
            plan = pointer_bound(blocks)
        return {"StepBound": plan} if plan else {}

    entry = State(frozenset(v for v in fn["pnames"] if v.startswith("%")))
    incoming = {"entry": entry}
    pending = deque(incoming)
    while pending:
        b = pending.popleft()
        out, _ = incoming[b].advance(blocks[b])
        for dest in graph[b]:
            old = incoming.get(dest)
            new = old.join(out) if old else out
            if new != old:
                incoming[dest] = new
                pending.append(dest)
    # The static checkers inspect even unreachable blocks. The path
    # checker starts at entry and checks each feasible visit instead.
    if incoming.keys() != blocks.keys():
        return {"StepBound": {"visits": loop_visits}} if loop_visits else {}
    selectors, ordered = True, True
    sources = set(entry.words)
    for b, body in blocks.items():
        out, ok = incoming[b].advance(body)
        ordered &= ok
        sources.update(out.words)
        term = body[-1]
        if term["op"] in ("cbr", "switch"):
            selectors &= bool(known(out.words, term.get("cond", term.get("v"))))

    plans = {}
    if not ops["call"] and selectors and (ops["cbr"] or ops["switch"]) and not ops["unreachable"]:
        plans["Dispatch"] = [(b, sorted(v[1:] for v in incoming[b].words))
                             for b in blocks if incoming[b].words]
    if not ops["call"] and stores:
        if ops["gep"] and not all(known(sources, v) for v in stores):
            sources = store_sources(sources, store_definitions(fn))
        if all(known(sources, v) for v in stores):
            plans["DefinedStores"] = sorted(v[1:] for v in sources)
    # Scalar calls preserve the write phase. Keep checked arithmetic out of this search.
    if not ops["checked"] and stores and ops["load"] and ordered:
        plans["AccessOrder"] = sorted(b for b in blocks if incoming[b].written)

    # Reuse sink-first ranking for acyclic graphs and the residual graph after induction.
    cfg = [(b, lengths[b], graph[b]) for b in blocks]
    if bound := scc_summary.rank_blocks(cfg, [], {}):
        plans["StepBound"] = bound
    elif ranked := inductive_bound(fn, blocks, graph, product):
        plans["StepBound"], cuts = ranked
        # Reuse the same fixed point when its weaker entry assumptions
        # also suffice for Dispatch. Otherwise search with the full arity.
        if "Dispatch" not in plans and all(
                reduced_product.transfer(blocks[label], pred, fn.get("entry_slot"), env, {},
                                         check=True) is not None
                for (pred, label), env in cuts.items()):
            plans["Dispatch"] = {"cuts": reduced_product.certificate(cuts)}
    elif linear := linear_bound(fn, blocks, graph):
        plans["StepBound"] = linear
    elif walk := pointer_bound(blocks):
        plans["StepBound"] = walk
    elif loop_visits:
        plans["StepBound"] = {"visits": loop_visits}
    return plans


def induction_variables(label, body, slot):
    """Find a phi fed by a contracting unsigned recurrence on the latch."""
    if body[-1]["op"] != "cbr":
        return
    definitions = {i["result"]: i for i in body if i.get("result")}
    for phi in body:
        if phi["op"] != "phi":
            break
        key = reduced_product.incoming(phi, label, slot)
        update = definitions.get(key, {})
        if (update.get("op") not in ("lshr", "udiv") or update["lhs"] != phi["result"]
                or not update["rhs"].isdigit()):
            continue
        if int(update["rhs"]) >= (1 if update["op"] == "lshr" else 2):
            yield key


def split_points(label, body, slot, env, key):
    """Tighten the upper endpoint until the guard excludes the latch.
    Each nonterminal interval must contract. No path or trip-count fuel."""
    span = env.get(key)
    points = []
    while span and span.hi is not None:
        snapshot = {**env, key: span}
        edges = reduced_product.transfer(body, label, slot, snapshot, {})
        incoming = []
        for dst, out in edges:
            if dst != label:
                continue
            if key not in out or out[key].hi is None:
                return None
            incoming.append(out[key].hi)
        if not incoming:
            return points
        hi = max(incoming)
        if not span.lo <= hi < span.hi:
            return None
        points.append(hi + 1)
        span = reduced_product.Span(span.lo, hi)


def inductive_bound(fn, blocks, graph, product=None):
    """One indexed row per incoming edge. Rank the residual DAG with
    the same cost calculation as static StepBound, paying once per band."""
    slot = fn.get("entry_slot")
    loops = {}
    for label, body in blocks.items():
        if body[-1]["op"] == "switch":
            return None
        if label in graph[label]:
            keys = list(induction_variables(label, body, slot))
            if not keys:
                return None
            loops[label] = keys
    if not loops:
        return None

    # Unlike selector safety the step contract allows short argument lists.
    cuts = (product or reduced_product.ReducedProduct(fn)).step_cuts
    if not cuts:
        return None
    ranks = {}
    for label, keys in loops.items():
        if (label, label) not in cuts:
            return None
        for key in keys:
            points = split_points(label, blocks[label], slot, cuts[label, label], key)
            if points is not None:
                ranks[label, label] = (key[1:], points)
                break
        else:
            return None

    ids = {edge: i for i, edge in enumerate(cuts)}
    cfg, links, costs = [], {}, {}
    for edge in cuts:
        pred, label = edge
        body = blocks[label]
        targets = [(label, dst) for dst in reduced_product.successors(body[-1])]
        if any(t not in ids for t in targets):
            return None
        links[edge] = [ids[t] for t in targets]
        costs[edge] = len(body) * (1 + len(ranks[edge][1]) if edge in ranks else 1)
        cfg.append(("entry" if not pred else edge, costs[edge], {t for t in targets if t != edge}))
    result = scc_summary.rank_blocks(cfg, [], {})
    if not result:
        return None
    credits, limit = result
    credit = dict(credits)
    rows = []
    for edge, env in cuts.items():
        pred, label = edge
        cut = reduced_product.cutpoint(pred, label, env)
        total = costs[edge] + credit.get("entry" if not pred else edge, 0)
        yes, no = (links[edge] + [0, 0])[:2]
        rank = "none"
        if edge in ranks:
            key, points = ranks[edge]
            rank = f"some ({json.dumps(key)}, {points})"
        rows.append(f"⟨{cut}, {total}, {yes}, {no}, {rank}⟩")
    return dict(limit=limit, rows="#[" + ", ".join(rows) + "]", induction=len(ranks)), cuts


@dataclass(frozen=True)
class CounterLoop:
    targets: frozenset
    latch: str
    phi: str
    result: str
    bits: int
    floor: int
    update: int
    scale: int
    # The cut can precede the phi, or follow a test of the old value.
    result_blocks: frozenset = frozenset()
    unchecked: frozenset = frozenset()
    live: frozenset = frozenset()
    signed: bool | None = None
    stop: str | None = None


def updates(body, test, side):
    """Propose the source and final SSA result. The checker verifies the
    cast, displacement, masking operation and lack of intervening writes."""
    for pos, op in enumerate(body[:-1]):
        if op["op"] == "gep":
            if pos >= len(body) - 2:
                continue
            cast = body[-3]
            if (cast["op"] != "ptrtoint" or cast.get("pointer_bits") != 64
                    or cast["to"] != "i64" or cast["v"] != op["base"]
                    or cast["result"] != test["lhs"] or test["ty"] != "i64"
                    or (test["pred"], side) not in (("ult", True), ("uge", False))):
                continue
            delta = op.get("byte_offset")
            if ("byte_offset" not in op and len(op["steps"]) == 1
                    and op["elem"] in ("i8", "i16", "i32", "i64")
                    and op["steps"][0][1].isdigit()):
                delta = int(op["steps"][0][1]) * (int(op["elem"][1:]) // 8)
            end = test["rhs"]
            if delta and delta > 0 and (delta == 1 or (end.lstrip("-").isdigit()
                    and int(end) % (1 << 64) + delta <= 1 << 64)):
                yield pos, op["base"], op["result"], 64, 0
            continue
        if op["op"] not in ("add", "sub", "lshr", "udiv"):
            continue
        result = op["result"]
        floor = reduced_product.counter_floor(op, test, side)
        if floor is None:
            continue
        if op["lhs"] == test["lhs"]:
            yield pos, op["lhs"], result, int(op["ty"][1:]), -floor
            continue
        if result != test["lhs"]:
            mask = body[pos + 1]
            if (not floor or mask["op"] != "and" or mask["ty"] != op["ty"]
                    or result not in (mask["lhs"], mask["rhs"]) or mask["result"] != test["lhs"]):
                continue
            result = mask["result"]
        yield pos, op["lhs"], result, int(op["ty"][1:]), floor


def block_cost(body):
    term = body[-1]
    # Narrow switch selectors acquire an explicit truncation during emission.
    return len(body) + int(term["op"] == "switch" and term["v"].startswith("%")
                           and int(term["ty"][1:]) < 64)


def until(starts, stop, members, graph):
    """Blocks reached before executing stop, including stop itself."""
    seen, todo = set(), list(starts)
    while todo:
        label = todo.pop()
        if label in seen:
            continue
        seen.add(label)
        if label != stop:
            todo.extend(graph[label] & members)
    return frozenset(seen)


def continuing_tests(body, members):
    """Comparisons forced by the branch remaining in this component."""
    term = body[-1]
    if term["op"] != "cbr":
        return
    yes, no = reduced_product.successors(term)
    side = yes in members
    if side == (no in members):
        return
    keys = {term["cond"]}
    for ins in reversed(body[:-1]):
        if ins.get("result") not in keys:
            continue
        if ins["op"] == "icmp" and not ins.get("samesign"):
            yield ins, side
        if ins.get("ty") != "i1":
            continue
        if ins["op"] == ("and" if side else "or"):
            keys.update((ins["lhs"], ins["rhs"]))
        elif ins["op"] == "select":
            if side and ins["f"] == "false":
                keys.update((ins["cond"], ins["t"]))
            elif not side and ins["t"] == "true":
                keys.update((ins["cond"], ins["f"]))


def demanded_words(body):
    """Values forced by executed addresses and the branch, never by a
    load result or an unselected arm. The certificate checks each use."""
    live = {body[-1]["cond"]} if body[-1]["op"] == "cbr" else set()
    forced = set()
    for i in reversed(body[:-1]):
        op, dst = i["op"], i.get("result")
        if dst in live:
            forced.add(dst)
            live.remove(dst)
            if op == "gep" and i["steps"]:
                live.add(i["base"])
                live.update(v for _, v in i["steps"])
            elif op in BINARY | {"shl", "lshr", "ashr", "udiv"}:
                live.update((i["lhs"], i["rhs"]))
            elif op in ("trunc", "sext", "zext") or (op == "ptrtoint" and "pointer_bits" in i):
                live.add(i["v"])
            elif op == "select":
                live.add(i["cond"])
        if op in ("load", "store"):
            addr = re.search(r", ptr (%[-\w.$]+)(?:,|$)", i["raw"])
            if addr:
                live.add(addr[1])
    return forced | live


def counter_loops(component, blocks, graph, slot):
    """Cut all continuing edges of the update block. Carry the result
    until its phi, then the phi until the next update. A test in a
    separate block can establish the precondition for that update."""
    members = frozenset(component)
    scale = sum(block_cost(blocks[b]) for b in component)
    phis = {}
    tests = {}
    for label in sorted(members):
        tests[label] = list(continuing_tests(blocks[label], members))
        for phi in blocks[label]:
            if phi["op"] != "phi":
                break
            sources = {reduced_product.incoming(phi, b, slot) for b in members if label in graph[b]}
            if len(sources) == 1:
                phis[phi["result"], sources.pop()] = label

    guards = [(b, test, side) for b, facts in tests.items() for test, side in facts]
    for latch in sorted(members):
        body = blocks[latch]
        targets = members & graph[latch]
        for test, side in tests[latch]:
            for pos, src, result, bits, floor in updates(body, test, side):
                join = phis.get((src, result))
                if join is None:
                    continue
                carried = until(targets, join, members, graph)
                if join in carried and (latch == join or latch not in carried):
                    yield CounterLoop(targets, latch, src[1:], result[1:], bits, abs(floor),
                                      pos, scale, carried, members if floor < 0 else frozenset())

            for pos, op in enumerate(body[:-1]):
                up = reduced_product.signed_increment(op, test)
                if up is None:
                    continue
                src, result = op["lhs"], op["result"]
                join = phis.get((src, result))
                if join is None:
                    continue
                carried = until(targets, join, members, graph)
                if join in carried and (latch == join or latch not in carried):
                    yield CounterLoop(targets, latch, src[1:], result[1:], int(op["ty"][1:]),
                                      0, pos, scale, carried, signed=up)

        # A stable equality endpoint gives modular distance. A stride
        # other than one could skip it on every revolution.
        for test, side in tests[latch]:
            stop = test["rhs"]
            if (test is not body[-2] or not stop.startswith("%")
                    or (test["pred"], side) not in (("eq", False), ("ne", True))
                    or any(i.get("result") == stop for b in members for i in blocks[b])):
                continue
            for pos, op in enumerate(body[:-2]):
                if (op["op"] != "add" or op["rhs"] != "1" or op["ty"] != test["ty"]
                        or op["result"] != test["lhs"]):
                    continue
                src, result = op["lhs"], op["result"]
                join = phis.get((src, result))
                if join is None:
                    continue
                carried = until(targets, join, members, graph)
                if join in carried and (latch == join or latch not in carried):
                    yield CounterLoop(targets, latch, src[1:], result[1:], int(op["ty"][1:]),
                                      0, pos, scale, carried, stop=stop[1:])

        for pos in range(len(body) - 4):
            rise = reduced_product.selected_rise(body, pos)
            if not rise or (join := phis.get(rise)) is None:
                continue
            src, result = rise
            carried = until(targets, join, members, graph)
            if join not in carried or (latch != join and latch in carried):
                continue
            for guard in sorted(members):
                key = result if guard in carried - {join} else src
                if key not in demanded_words(blocks[guard]):
                    continue
                unchecked = until(targets, guard, members, graph)
                if guard == latch or latch not in unchecked:
                    yield CounterLoop(targets, latch, src[1:], result[1:], 64, 0, pos,
                                      scale, carried, live=members - unchecked)
                    break

        for pos, op in enumerate(body[:-1]):
            if op["op"] not in ("add", "sub", "lshr", "udiv"):
                continue
            src, result = op["lhs"], op["result"]
            join = phis.get((src, result))
            if join is None:
                continue
            carried = until(targets, join, members, graph)
            if join not in carried or (latch != join and latch in carried):
                continue
            for guard, test, side in guards:
                if guard == latch or test["lhs"] != (result if guard in carried - {join} else src):
                    continue
                floor = reduced_product.counter_floor(op, test, side)
                if floor is None:
                    continue
                unchecked = until(targets, guard, members, graph)
                if latch in unchecked:
                    continue
                yield CounterLoop(targets, latch, src[1:], result[1:], int(op["ty"][1:]),
                                  floor, pos, scale, carried,
                                  unchecked if floor else frozenset(),
                                  frozenset() if floor else members - unchecked)

            if (op["op"] != "add" or not op["rhs"].lstrip("-").isdigit()
                    or not op["ty"].startswith("i") or not op["ty"][1:].isdigit()):
                continue
            width = int(op["ty"][1:])
            step = int(op["rhs"]) % (1 << width)
            if not step:
                continue
            flags = op.get("flags", {})
            if not flags.get("nuw") and not flags.get("nsw"):
                continue
            signed = None if flags.get("nuw") else step < 1 << (width - 1)
            if {src, result} & demanded_words(body):
                yield CounterLoop(targets, latch, src[1:], result[1:], width, 0, pos,
                                  scale, carried, signed=signed)
            else:
                for guard in sorted(members - {latch}):
                    key = result if guard in carried - {join} else src
                    if key not in demanded_words(blocks[guard]):
                        continue
                    unchecked = until(targets, guard, members, graph)
                    if latch not in unchecked:
                        yield CounterLoop(targets, latch, src[1:], result[1:], width, 0, pos,
                                          scale, carried, live=members - unchecked, signed=signed)


def regions(component, blocks, graph, slot):
    """Cut one latch and recursively price each remaining cyclic component."""
    members = set(component)
    for loop in counter_loops(component, blocks, graph, slot):
        residual = {b: graph[b] & members for b in sorted(members)}
        residual[loop.latch].clear()
        inner = []
        for sub in cycles(residual):
            if loop.targets.intersection(sub) or loop.latch in sub:
                break
            children = regions(sub, blocks, graph, slot)
            if not children:
                break
            inner.extend(children)
        else:
            extra = sum(c.scale + (c.scale << c.bits) for c, _ in inner)
            return [(replace(loop, scale=loop.scale + extra), members), *inner]


def linear_bound(fn, blocks, graph, *, acyclic=False):
    """Price incoming edges in the residual DAG. The first traversal
    of each region pays to initiate the invariant at its back edge."""
    areas, major = {}, set()
    for component in cycles(graph):
        group = regions(component, blocks, graph, fn.get("entry_slot"))
        if not group:
            return None
        major.update(c for c, area in group if any(sub < area for _, sub in group))
        areas.update(group)
    if not areas and not acyclic:
        return None

    # A back edge activates its own axis.
    # Leaving a region forgets the rank even on a non-latch exit.
    start = ("", "entry", frozenset())
    ids = {start: 0}
    pending = deque([start])
    links, deps, incoming = {}, {}, {}
    backs = {(c.latch, dst): c for c in areas for dst in c.targets}
    while pending:
        edge = pending.popleft()
        _, label, active = edge
        links[edge], deps[edge] = [], set()
        for dst in reduced_product.successors(blocks[label][-1]):
            back = backs.get((label, dst))
            carried = frozenset(c for c in active if dst in areas[c])
            target = (label, dst, carried | {back} if back else carried)
            if target not in ids:
                ids[target] = len(ids)
                pending.append(target)
            links[edge].append(ids[target])
            if back not in active:
                deps[edge].add(target)
                continue
            # Reserve all exits from the next traversal. A child exit
            # may retain the enclosing rank, including on an early exit.
            for b in areas[back]:
                for out in graph[b] - areas[back]:
                    left = frozenset(c for c in active if out in areas[c])
                    deps[edge].add((b, out, left))
    for edge in ids:
        for target in deps[edge]:
            incoming.setdefault(target, []).append(edge)

    ready = deque(edge for edge in ids if not deps[edge])
    rows = [None] * len(ids)
    base = {}
    while ready:
        edge = ready.popleft()
        pred, label, active = edge
        cost = block_cost(blocks[label]) + base.get(edge, 0)
        minor, outer = '0, "", 0, 0, 0', []
        for loop in sorted(active, key=lambda c: -len(areas[c])):
            key = loop.result if label in loop.result_blocks else loop.phi
            direction = "(.down 0)" if label in loop.unchecked else str(loop.floor)
            if loop.signed is not None:
                direction = f"(.signed {str(loop.signed).lower()})"
            if loop.stop is not None:
                direction = f"(.distance {json.dumps(loop.stop)})"
            if label in loop.live:
                direction = ".live" if loop.signed is None else f"(.signedLive {str(loop.signed).lower()})"
            axis = f"{loop.scale}, {json.dumps(key)}, {loop.bits}, {direction}, {loop.update}"
            if loop in major:
                outer.append(f"⟨{axis}⟩")
            else:
                minor = axis
        yes, no = (links[edge] + [0, 0])[:2]
        if blocks[label][-1]["op"] == "switch":
            yes = no = 0
            for target in reversed(links[edge]):
                yes = yes * len(ids) + target
        rows[ids[edge]] = (f"⟨{json.dumps(pred)}, {json.dumps(label)}, {cost}, "
                           f"{minor}, {yes}, {no}, [{', '.join(outer)}]⟩")
        for src in incoming.get(edge, ()):
            reserve = sum(c.scale << c.bits for c in active - src[2])
            base[src] = max(base.get(src, 0), cost + reserve)
            deps[src].remove(edge)
            if not deps[src]:
                ready.append(src)
    reached = {label for _, label, _ in ids}
    if None in rows or any(c.latch not in reached for c in areas):
        return None
    return dict(limit=block_cost(blocks["entry"]) + base.get(start, 0),
                rows="#[" + ", ".join(rows) + "]", points=len(rows), induction=len(areas),
                ranking="lexicographic" if major else "linear")


def pointer_bound(blocks):
    """A variable-length byte range with an end derived from the start.
    The continuation of the header must establish pointer inequality."""
    entry = blocks["entry"]
    if entry[-1]["op"] != "br":
        return None
    head, = reduced_product.successors(entry[-1])
    header = blocks[head]
    if len(header) < 2:
        return None
    cmp, term = header[-2:]
    if (term["op"] != "cbr" or cmp["op"] != "icmp" or cmp["ty"] != "ptr"
            or cmp["result"] != term["cond"] or cmp["pred"] not in ("eq", "ne")):
        return None
    exits, latch = reduced_product.successors(term)
    if cmp["pred"] == "ne":
        latch, exits = exits, latch
    body, end = blocks[latch], blocks[exits]
    if (body[-1]["op"] != "br" or reduced_product.successors(body[-1]) != [head]
            or end[-1]["op"] not in ("ret", "unreachable")):
        return None
    cur, stop = cmp["lhs"], cmp["rhs"]
    phi = next((i for i in header if i["op"] == "phi" and i["result"] == cur), None)
    if not phi:
        return None
    base = reduced_product.incoming(phi, "entry", None)
    nxt = reduced_product.incoming(phi, latch, None)
    if not all(v.startswith("%") for v in (base, stop, cur, nxt)):
        return None
    for init, op in enumerate(entry):
        if (op["op"] != "gep" or op["base"] != base or op["result"] != stop
                or op.get("unsupported_index_width")
                or op.get("unsupported_addrspace")):
            continue
        for step, inc in enumerate(body):
            if (inc["op"] == "gep" and inc["base"] == cur and inc["result"] == nxt
                    and not inc.get("unsupported_index_width")
                    and not inc.get("unsupported_addrspace")
                    and inc["elem"] == "i8" and len(inc["steps"]) == 1
                    and inc["steps"][0][1] == "1"):
                args = (head, latch, exits, base[1:], stop[1:], cur[1:], nxt[1:], init, step)
                limit = len(entry) + (len(header) + len(body)) * (2**64 + 1) + len(end)
                return dict(limit=limit, induction=1, ranking="pointer-distance",
                            rows="⟨" + ", ".join(map(json.dumps, args)) + "⟩")


pairs = reduced_product.pairs


def linear_statement(i, fn, plan, prop, theorem):
    ns = "Solver.Certificate.InductiveBound.Linear"
    claim = f"Solver.Certificate.LoopBound.{prop} {fn} {plan['limit']}"
    points = plan.get("points", 0)
    if points <= 128:
        return (f"theorem cert_{i} : {claim} := {ns}.{theorem} (a := {plan['rows']}) "
                "(by decide +kernel)\n")

    # Keep each kernel reduction small for large, deeply nested CFGs.
    # Every piece uses the original array. The last one ends at its size.
    name = f"plan_{i}"
    code = [f"def {name} : {ns}.Plan := {plan['rows']}\n"]
    proofs = []
    for lo in range(0, points, 128):
        hi = str(lo + 128) if lo + 128 < points else f"{name}.size"
        proof = f"rows_{i}_{lo}"
        code.append(f"theorem {proof} : {name}.all ({ns}.checkPoint {fn} {name}) "
                    f"{lo} {hi} = true := by decide +kernel\n")
        proofs.append(proof)
    joined = proofs.pop()
    for proof in reversed(proofs):
        joined = f"({ns}.joinChecks {proof} {joined})"
    code.append(f"theorem cert_{i} : {claim} := {ns}.{theorem} (a := {name}) "
                f"(Bool.and_eq_true_iff.mpr ⟨by decide +kernel, "
                f"Bool.and_eq_true_iff.mpr ⟨{joined}, by decide +kernel⟩⟩)\n")
    return "".join(code)


def statement(i, fn, key, plan, *, returns=False):
    ns = "Solver.EndToEnd." + key
    prop, proof, args = "Verified", "verified", ""
    if key == "Dispatch":
        if isinstance(plan, dict):
            return (f"theorem cert_{i} : {ns}.Verified {fn} false := "
                    f"Klean.Llvm.Reduced.verified (cs := {plan['cuts']}) (by decide +kernel)\n")
        args, proof = " false", f"verified (facts := {pairs(plan)})"
    elif key == "DefinedStores":
        args = f" {{ keys := {json.dumps(plan)}, loads := false }}"
    elif key == "AccessOrder":
        proof = f"verified (m := {json.dumps(plan)})"
    elif key in ("StepBound", "CallerBound") and isinstance(plan, dict):
        ns = "Solver.Certificate.LoopBound"
        args = f" {plan['limit']}"
        prop, theorem = (("VerifiedReturning", "verifiedReturning") if returns
                         else ("Verified", "verified"))
        if key == "CallerBound" and plan.get("returning"):
            prop, theorem = "VerifiedReturning", "verifiedReturning"
        elif key == "CallerBound":
            return linear_statement(i, fn, plan, "Responding", "responding_sound")
        if plan.get("ranking") == "pointer-distance":
            return (f"theorem cert_{i} : {ns}.Verified {fn}{args} := "
                    f"Solver.Certificate.InductiveBound.Linear.Walk.verified (w := {plan['rows']}) "
                    "(by decide +kernel)\n")
        if plan.get("ranking") in ("linear", "lexicographic"):
            return linear_statement(i, fn, plan, prop, theorem)
        if "rows" in plan:
            return (f"theorem cert_{i} : {ns}.{prop} {fn}{args} := "
                    f"Solver.Certificate.InductiveBound.{theorem} (rows := {plan['rows']}) "
                    "(by decide +kernel)\n")
        proof = f"verified (fuel := {plan['visits']})"
    else:
        ns, prop, proof = "Solver.Certificate.Cutpoint", "Ranked", "ranked"
        args = f" {pairs(plan[0])} {plan[1]}"
    return f"theorem cert_{i} : {ns}.{prop} {fn}{args} := {ns}.{proof} (by decide +kernel)\n"


def search(fn, *, loop_visits=0):
    product = reduced_product.ReducedProduct(fn)
    plans = solve(fn, loop_visits=loop_visits, product=product)
    # A join can lose the predecessor required to interpret a parallel
    # phi copy. Retry those selectors with per-edge word intervals.
    if "Dispatch" not in plans and any(
            body and body[-1]["op"] in ("cbr", "switch") for _, body in fn["blocks"]):
        if plan := product.project(selectors=True):
            plans["Dispatch"] = plan
    return plans


def local_cycles(fn):
    """Propose a nonincreasing component number, strictly decreasing
    whenever a block can make an external call. Lean checks every edge."""
    blocks = dict(fn["blocks"])
    graph = {label: edges(body[-1]) for label, body in blocks.items()}
    levels = []
    emitted = None
    for n, component in enumerate(scc_summary.tarjan(graph)):
        if len(component) > 1 or component[0] in graph[component[0]]:
            for label in component:
                body = blocks[label]
                if any(i["op"] == "call_asm" or
                       (i["op"] == "call" and "checked" not in i and not intrinsic(i))
                       for i in body):
                    return None
            # `Cutpoint.internalBody` also refuses a cyclic block whose
            # emitted form carries an `extram` or a `callbr` terminator
            # (fences, atomics, `invoke`, unmodelled forms). Decide from
            # the emitted text itself so the search cannot propose
            # levels Lean rejects. Only cyclic blocks matter: a
            # non-cyclic block's edge drops in level regardless.
            if emitted is None:
                from io import StringIO
                cyclic = [(label, blocks[label]) for comp in
                          scc_summary.tarjan(graph)
                          if len(comp) > 1 or comp[0] in graph[comp[0]]
                          for label in comp]
                out = StringIO()
                extract.emit_lean_fn(out, {**fn, "blocks": cyclic})
                emitted = out.getvalue()
            if extract.has_extram(emitted) or "Term.callbr" in emitted:
                return None
        levels.extend((label, n) for label in component)
    return levels


def sentinel_plan(fn):
    """One private byte load controls a unit-stride self edge."""
    if fn["ptypes"] != ["ptr"]:
        return None
    blocks = dict(fn["blocks"])
    entry = blocks.get("entry", [])
    if len(entry) != 1 or entry[0]["op"] != "br":
        return None
    head, = reduced_product.successors(entry[0])
    body = blocks.get(head, [])
    if [i["op"] for i in body] != ["phi", "load", "icmp", "gep", "cbr"]:
        return None
    phi, load, test, step, term = body
    cur, val, flag, inc = (i["result"] for i in body[:-1])
    base, = fn["pnames"]
    exit_label, back = reduced_product.successors(term)
    if (len({cur, val, flag, inc}) != 4 or head == "entry" or back != head or exit_label == head
            or exit_label not in blocks or blocks[exit_label][-1]["op"] != "ret"
            or phi["ty"] != "ptr" or phi["incoming"] != [
                (base, fn.get("entry_slot") or "%entry"), (inc, "%" + head)]
            or not re.fullmatch(r"load i8, ptr " + re.escape(cur) + r"(, align 1)?", load["raw"])
            or test["pred"] != "eq" or test["ty"] != "i8" or test.get("samesign")
            or (test["lhs"], test["rhs"]) != (val, "0") or term["cond"] != flag
            or step["elem"] != "i8" or step["base"] != cur or step["steps"] != [("i64", "1")]):
        return None
    fields = [head, exit_label, *(v[1:] for v in (base, cur, val, flag, inc))]
    return dict(head=head, exit=exit_label, rows="⟨" + ", ".join(map(json.dumps, fields)) + "⟩")


def direct_plan(fn, caller, definitions):
    """Bind all external sites to a single in-unit definition. Require an
    actual call in a cyclic component and an independent internal budget."""
    graph = {l: edges(body[-1]) for l, body in fn["blocks"]}
    cyclic_blocks = set().union(*cycles(graph))
    sites = [(l, i.get("callee")) for l, body in fn["blocks"] for i in body
             if i["op"] == "call" and "checked" not in i and not intrinsic(i)]
    names = {name for _, name in sites}
    if len(names) != 1 or not any(l in cyclic_blocks for l, _ in sites):
        return None
    leaf = definitions.get(names.pop())
    if not leaf or leaf is fn or cyclic(leaf):
        return None
    # A used result must reach the caller unchanged. The extractor records a
    # call's type only for integers that fit in one reply word.
    if any(i.get("result") and (not i.get("ret_ty") or i["ret_ty"] != leaf["ret"])
           for _, body in fn["blocks"] for i in body
           if i["op"] == "call" and "checked" not in i and not intrinsic(i)):
        return None
    ranked = solve(leaf).get("StepBound")
    if not isinstance(ranked, tuple):
        return None
    code = reduced_product.declaration(leaf)
    if extract.has_extram(code) or extract.unresolved(code):
        return None
    blocks = dict(leaf["blocks"])
    graph = {l: edges(body[-1]) for l, body in blocks.items()}
    plan = linear_bound(leaf, blocks, graph, acyclic=True)
    if not plan:
        return None
    return code, dict(callee=leaf["name"], calleeLimit=plan["limit"], rows=plan["rows"],
                      callee_sha256=sha256(code.encode()).hexdigest(),
                      limit=caller["limit"] * (plan["limit"] + 2))


def step_plans(fn, loop_visits, is_loop):
    plans = {k: v for k, v in solve(fn, loop_visits=loop_visits).items()
             if k in ("StepBound", "CallerBound")}
    if is_loop and not plans and any(
            i["op"] == "call_asm" or (i["op"] == "call" and i.get("indirect"))
            for _, _, i in extract.instructions(fn)):
        # The returning-call machine quantifies over arbitrary replies.
        if plan := solve(fn, calls=True).get("StepBound"):
            plans["CallerBound"] = dict(plan, returning=True)
    return plans


def candidates(work, build, counts, loop_visits=0, *, step_only=False):
    for unit, path in cache.inputs(work, build):
        text = path.read_text()
        # Caller budgets cover one resume per call.
        excluded = extract.repeated_returns(text)
        functions = list(extract.iter_functions(text))
        definitions = {f["name"]: f for f in functions}
        expanded = None
        for fn in functions:
            counts["total"] += 1
            is_loop = step_only and cyclic(fn)
            if is_loop:
                counts["cyclic"] += 1
            plans = (step_plans(fn, loop_visits, is_loop) if step_only
                     else search(fn, loop_visits=loop_visits))
            definition = reduced_product.declaration(fn).removesuffix("\n") if plans else ""
            retry_address = not plans or extract.UNSUPPORTED in definition or extract.unresolved(definition)
            if is_loop and not loop_visits and retry_address:
                # Keep prior proofs on their exact SSA. Retry missing bounds
                # with address expressions made explicit at their use sites.
                if expanded is None:
                    expanded = {f["name"]: f for f in extract.iter_functions(text, expand_addresses=True)}
                alt = expanded[fn["name"]]
                if alt["blocks"] != fn["blocks"]:
                    code = reduced_product.declaration(alt).removesuffix("\n")
                    if (not extract.has_extram(code) and extract.UNSUPPORTED not in code
                            and not extract.unresolved(code)):
                        if retry := step_plans(alt, 0, True):
                            fn, plans, definition = alt, retry, code
                            for plan in plans.values():
                                plan["explicitAddresses"] = True
            if is_loop and not plans and (scan := sentinel_plan(fn)):
                plans["Sentinel"] = scan
                definition = reduced_product.declaration(fn).removesuffix("\n")
            if "CallerBound" in plans:
                if excluded and excluded(fn):
                    del plans["CallerBound"]
                elif step_only and (levels := local_cycles(fn)) is not None:
                    plans["CallerBound"]["localCycles"] = levels
            if not plans or extract.has_extram(definition) or extract.UNSUPPORTED in definition:
                continue
            if extract.unresolved(definition):
                for key in ("StepBound", "CallerBound", "Sentinel"):
                    plans.pop(key, None)
                if not plans:
                    continue
            if "Val.undef" in definition:
                # Dispatch checks the actual selector operands. Unrelated
                # undef values cannot contribute a concrete word to it.
                plans = {k: v for k, v in plans.items() if k in ("StepBound", "CallerBound", "Dispatch")}
                if not plans:
                    continue
            identity = sha256(definition.encode()).hexdigest()
            # A conditional exit proof still refers to the compact original.
            original = definitions[fn["name"]]
            if fn is not original and (scan := sentinel_plan(original)):
                raw = reduced_product.declaration(original)
                plans["Sentinel"] = dict(scan, original=True)
                definition += f"\nnamespace Original\n{raw}end Original\n"
            caller = plans.get("CallerBound")
            if caller and not caller.get("returning") and (pair := direct_plan(fn, caller, definitions)):
                code, plans["Transitive"] = pair
                definition += "\n" + code
            yield definition, dict(unit=unit, name=fn["name"], plans=plans, ssa_sha256=identity)


def loop_bounds(batch):
    """Evaluate all pending walks together. Only the later proof earns credit."""
    code = ["import Lean\n", HEADER]
    pending = []
    for i, (definition, row) in enumerate(batch):
        plan = row["plans"].get("StepBound")
        if not isinstance(plan, dict) or "visits" not in plan:
            continue
        pending.append(row["plans"])
        name = f"Input{i}.fn_{extract.lean_symbol(row['name'])}"
        code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n"
                    f"#eval IO.println (Lean.toJson (Solver.Certificate.LoopBound.bound "
                    f"{name} {plan['visits']})).compress\n")
    if not pending:
        return batch
    result = subprocess.run(["lean", "-j1", f"-M{cache.MEMORY_MIB}", "--stdin"],
                            input="".join(code), text=True, capture_output=True, cwd=cache.ROOT,
                            env=dict(os.environ, LEAN_PATH=str(cache.LIB)))
    if result.returncode:
        raise ValueError("loop search failed:\n" + result.stdout + result.stderr)
    for plans, line in zip(pending, result.stdout.splitlines(), strict=True):
        limit = json.loads(line)
        if limit is None:
            del plans["StepBound"]
        elif type(limit) is int and limit > 0:
            plans["StepBound"]["limit"] = limit
        else:
            raise ValueError(f"invalid loop bound: {line}")
    return [(definition, row) for definition, row in batch if row["plans"]]


def replay(work, build, output, *, loop_visits=None, step_only=False):
    if loop_visits is None:
        loop_visits = 384
    counts = Counter()
    receipts = output.with_suffix(".jsonl")
    if output == receipts:
        raise ValueError("use a .json report path")
    items = candidates(work, build, counts, loop_visits, step_only=step_only)
    with receipts.open("w") as stream:
        for chunk in cache.shards(items, 32):
            batch = loop_bounds(chunk)
            if not batch:
                continue
            code = [HEADER]
            n = 0
            for i, (definition, row) in enumerate(batch):
                code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n")
                name = f"Input{i}.fn_{extract.lean_symbol(row['name'])}"
                for key, plan in row["plans"].items():
                    if key == "Sentinel":
                        ns = "Solver.Certificate.InductiveBound.Sentinel"
                        scan_name = name.replace(".", ".Original.", 1) if plan.get("original") else name
                        code.append(f"theorem cert_{n} : {ns}.Verified {scan_name} "
                                    f"{json.dumps(plan['head'])} {json.dumps(plan['exit'])} := "
                                    f"{ns}.verified (w := {plan['rows']}) rfl rfl rfl "
                                    "⟨by decide, by decide, by decide, by decide⟩ (by decide)\n")
                    elif key == "Transitive":
                        ns = "Solver.Certificate.LoopBound.Direct"
                        leaf = f"Input{i}.fn_{extract.lean_symbol(plan['callee'])}"
                        code.append(f"theorem cert_{n} : {ns}.Verified {name} {leaf} {plan['limit']} := "
                                    f"{ns}.verified (cost := {plan['calleeLimit']}) cert_{caller_id} "
                                    "(by decide +kernel) (by decide +kernel) "
                                    "(Solver.Certificate.InductiveBound.Linear.directEntry "
                                    f"(a := {plan['rows']}) (by decide +kernel))\n")
                    else:
                        if key == "CallerBound":
                            caller_id = n
                        code.append(statement(n, name, key, plan))
                    n += 1
                    if key == "CallerBound" and "localCycles" in plan:
                        ns = "Solver.Certificate.LoopBound"
                        code.append(f"theorem cert_{n} : {ns}.LocalCycles {name} := "
                                    f"{ns}.localCycles_of_check (levels := {pairs(plan['localCycles'])}) "
                                    "(by decide +kernel)\n")
                        n += 1
            cache.run_lean("".join(code), n, cache.MEMORY_MIB)
            for _, row in batch:
                counts.update(row["plans"].keys())
                for key in ("StepBound", "CallerBound"):
                    step = row["plans"].get(key)
                    if isinstance(step, dict) and step.get("induction"):
                        counts["inductive"] += 1
                        kind = ("Internal" if key == "StepBound" else
                                "Returning" if step.get("returning") else "Direct")
                        counts[kind] += 1
                        nested = step.get("ranking") == "lexicographic"
                        counts["nested"] += nested
                        counts["Nested" + kind] += nested
                        counts["PointerDistance"] += step.get("ranking") == "pointer-distance"
                        if "localCycles" in step:
                            counts["OutsideOnly"] += 1
                            counts["NestedOutsideOnly"] += nested
                print(json.dumps(row, sort_keys=True), file=stream)
    if not counts["total"]:
        raise ValueError("no SSA definitions in snapshot")
    result = {k: dict(Extracted=counts["total"], LocallyCertified=counts[k],
                      ConditionallyMachineVerified=counts[k], ClosedForProperty=counts[k])
              for k in (("StepBound",) if step_only else TITLES)}
    # Full reports are consumed as uniform property tiers. Keep the
    # independent CFG denominator in the step-only measurement.
    if step_only:
        result["Loops"] = dict(Cyclic=counts["cyclic"], Inductive=counts["inductive"],
                               Internal=counts["Internal"], Responding=counts["CallerBound"],
                               Nested=counts["nested"])
        for field in ("Direct", "Returning", "NestedInternal", "NestedDirect", "NestedReturning",
                      "OutsideOnly", "NestedOutsideOnly", "PointerDistance", "Sentinel", "Transitive"):
            result["Loops"][field] = counts[field]
    output.write_text(json.dumps(result, indent=2) + "\n")
    return result
