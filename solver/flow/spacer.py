"""Untrusted Horn-clause proposals for cyclic scalar selector certificates.

One relation per incoming CFG edge holds a definedness bit and an unsigned
value for every live register. A pinned external Spacer looks for an
invariant under which no branch reads a possibly poisoned selector. Only
interval hulls leave this module, in the existing cutpoint format, and
`Klean.Llvm.Reduced.verified` replays them against the extracted function.
A solver verdict carries no credit. Every failure proposes nothing.

Memory, calls and rankings are outside this search. Their results, like
every other unmodeled value, count as possibly poisoned. A pointer keeps
only its definedness.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import time

import cache
import forward
import reduced_product as rp
from summary import extract

VERSION = "4.15.4"
TIMEOUT_MS = 5000
# Keep the Horn system small enough to finish within the timeout.
MAX_BLOCKS = 64
MAX_LIVE = 24
RELAX_ROUNDS = 8

BINARY = {"add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "urem"}
COPIES = {"phi", "freeze", "select"}
POINTERS = {"gep", "alloca", "inttoptr"}
# Their results are forgotten; memory and callees are never modeled.
OPAQUE = {"load", "store", "call", "call_asm", "extractvalue", "insertvalue",
          "extractelement", "insertelement", "shufflevector", "bitcast", "fneg"}
FLAGS = {"add": {"nuw", "nsw"}, "sub": {"nuw", "nsw"}, "mul": {"nuw", "nsw"},
         "shl": {"nuw", "nsw"}, "trunc": {"nuw", "nsw"}, "zext": {"nneg"},
         "lshr": {"exact"}, "ashr": {"exact"}, "udiv": {"exact"},
         "or": {"disjoint"}, "icmp": {"samesign"}}
INTEGER = re.compile(r"i([1-9]\d*)")


class Unsupported(ValueError):
    pass


def load():
    """The pinned solver, or None when it is absent or has another version."""
    try:
        import z3
    except ImportError:
        return None
    return z3 if z3.get_version_string() == VERSION else None


def width(ty):
    match = INTEGER.fullmatch(ty or "")
    if not match or int(match[1]) > 64:
        raise Unsupported("type")
    return int(match[1])


def result_width(ins):
    """Bits of a tracked result, 0 for a pointer, None when forgotten."""
    op = ins["op"]
    if op in POINTERS:
        return 0
    if op == "icmp":
        return 1
    if op in COPIES and ins.get("ty") == "ptr":
        return 0
    if op in BINARY | COPIES | {"zext", "sext", "trunc", "ptrtoint"}:
        match = INTEGER.fullmatch(ins.get("to" if "to" in ins else "ty") or "")
        if match and int(match[1]) <= 64:
            return int(match[1])


def literal(value, bits):
    value = {"true": "1", "false": "0", "null": "0", "zeroinitializer": "0"}.get(value, value)
    if value.lstrip("-").isdigit():
        return int(value) % (1 << bits)


def shape(fn):
    """Blocks, register widths and live registers of a supported cyclic function."""
    blocks = dict(fn["blocks"])
    if "entry" not in blocks or len(blocks) != len(fn["blocks"]) or len(blocks) > MAX_BLOCKS:
        raise Unsupported("shape")
    widths, defined = {}, set()
    for body in blocks.values():
        if not body or body[-1]["op"] not in rp.TERMS:
            raise Unsupported("shape")
        if any(dst not in blocks or dst == "entry" for dst in rp.successors(body[-1])):
            raise Unsupported("shape")
        past_phi = False
        for ins in body[:-1]:
            op = ins["op"]
            if op not in BINARY | COPIES | POINTERS | OPAQUE | {"icmp", "zext", "sext",
                                                               "trunc", "ptrtoint"}:
                raise Unsupported(op)
            if past_phi and op == "phi":
                raise Unsupported("shape")
            past_phi |= op != "phi"
            if op not in OPAQUE and {k for k, v in ins.get("flags", {}).items() if v} - FLAGS.get(op, set()):
                raise Unsupported("flag")
            name = ins.get("result")
            if not name:
                continue
            if name in defined:
                raise Unsupported("result")
            defined.add(name)
            if (bits := result_width(ins)) is not None:
                widths[name] = bits
    live = rp.live_inputs(blocks)
    for name, ty in zip(fn["pnames"], fn["ptypes"], strict=True):
        if name in live["entry"]:
            defined.add(name)
            widths[name] = 0 if ty == "ptr" else width(ty)
    if any(n not in defined for names in live.values() for n in names):
        raise Unsupported("register")
    live = {label: {n for n in names if n in widths} for label, names in live.items()}
    if any(len(names) > MAX_LIVE for names in live.values()):
        raise Unsupported("live")
    # Only a cycle needs an invariant the worklist could have lost.
    done, active = set(), set()
    stack = [("entry", False)]
    cyclic = False
    while stack:
        label, leaving = stack.pop()
        if leaving:
            active.discard(label)
            done.add(label)
        elif label in active:
            cyclic = True
        elif label not in done:
            active.add(label)
            stack.append((label, True))
            stack.extend((d, False) for d in rp.successors(blocks[label][-1]))
    if not cyclic:
        raise Unsupported("acyclic")
    return blocks, widths, {label: sorted(names) for label, names in live.items()}


class Encoding:
    """Mirror the emitted semantics over integers. A register is a pair
    (defined, unsigned value); the value of an undefined register is zero."""
    def __init__(self, z3, fn):
        self.z3 = z3
        self.fn = fn
        self.blocks, self.widths, self.live = shape(fn)
        edges = [("", "entry")]
        for label, body in self.blocks.items():
            edges.extend((label, dst) for dst in dict.fromkeys(rp.successors(body[-1])))
        self.relations = {
            edge: z3.Function(f"cut{i}", *[s for _ in self.live[edge[1]]
                                          for s in (z3.BoolSort(), z3.IntSort())], z3.BoolSort())
            for i, edge in enumerate(edges)}
        self.bad = z3.Function("bad", z3.BoolSort())

    def variables(self, prefix, label):
        z3 = self.z3
        return {n: (z3.Bool(f"{prefix}.d.{n}"), z3.Int(f"{prefix}.v.{n}"))
                for n in self.live[label]}

    def signed(self, value, bits):
        return self.z3.If(value >= 1 << (bits - 1), value - (1 << bits), value)

    def read(self, env, value, bits):
        z3 = self.z3
        if value.startswith("%"):
            if value not in env:
                return z3.BoolVal(False), z3.IntVal(0)
            defined, term = env[value]
            # Registers are read at the instruction's width.
            return defined, term if self.widths[value] <= bits else term % (1 << bits)
        number = literal(value, bits)
        if number is not None:
            return z3.BoolVal(True), z3.IntVal(number)
        # Any other constant counts as possibly poisoned.
        if bits == 0 and value.startswith("@"):
            return z3.BoolVal(True), z3.IntVal(0)
        return z3.BoolVal(False), z3.IntVal(0)

    def evaluate(self, ins, env, snapshot, pred, fresh, constraints):
        z3 = self.z3
        op = ins["op"]
        flags = ins.get("flags", {})
        bits = result_width(ins)
        if op == "gep":
            operands = [self.read(env, ins["base"], 0)]
            operands.extend(self.read(env, v, 0 if v.startswith("%") else 64) for _, v in ins["steps"])
            return z3.And(*[d for d, _ in operands]), z3.IntVal(0)
        if op == "alloca":
            return z3.BoolVal(True), z3.IntVal(0)
        if op == "inttoptr":
            return self.read(env, ins["v"], 0)[0], z3.IntVal(0)
        if op == "ptrtoint":
            return self.read(env, ins["v"], 0)[0], fresh() % (1 << bits)
        modulus = 1 << bits
        half = modulus // 2
        if op == "phi":
            return self.read(snapshot, rp.incoming(ins, pred, self.fn.get("entry_slot")), bits)
        if op == "freeze":
            defined, value = self.read(env, ins["v"], bits)
            other = fresh()
            return z3.BoolVal(True), z3.If(defined, value, other % modulus)
        if op in ("zext", "sext", "trunc"):
            source = width(ins["from"])
            defined, value = self.read(env, ins["v"], source)
            if op == "zext":
                if flags.get("nneg"):
                    defined = z3.And(defined, value < 1 << (source - 1))
                return defined, value
            if op == "sext":
                return defined, self.signed(value, source) % modulus
            if flags.get("nuw"):
                defined = z3.And(defined, value < modulus)
            if flags.get("nsw"):
                x = self.signed(value, source)
                defined = z3.And(defined, x >= -half, x < half)
            return defined, value % modulus
        if op == "select":
            cd, c = self.read(env, ins["cond"], 1)
            ad, a = self.read(env, ins["t"], bits)
            bd, b = self.read(env, ins["f"], bits)
            return z3.And(cd, z3.If(c != 0, ad, bd)), z3.If(c != 0, a, b)
        if op == "icmp" and ins["ty"] == "ptr":
            ad, bd = (self.read(env, ins[k], 0)[0] for k in ("lhs", "rhs"))
            return z3.And(ad, bd), fresh() % 2
        if op == "icmp":
            operand = width(ins["ty"])
            ad, a = self.read(env, ins["lhs"], operand)
            bd, b = self.read(env, ins["rhs"], operand)
            pred_name = ins["pred"]
            defined = z3.And(ad, bd)
            if flags.get("samesign"):
                sign = 1 << (operand - 1)
                defined = z3.And(defined, (a >= sign) == (b >= sign))
            if pred_name[0] == "s":
                a, b = self.signed(a, operand), self.signed(b, operand)
            test = {"eq": lambda: a == b, "ne": lambda: a != b,
                    "lt": lambda: a < b, "le": lambda: a <= b,
                    "gt": lambda: a > b, "ge": lambda: a >= b}.get(
                        pred_name if pred_name in ("eq", "ne") else pred_name[1:])
            if test is None:
                raise Unsupported("predicate")
            return defined, z3.If(test(), 1, 0)
        ad, a = self.read(env, ins["lhs"], bits)
        bd, b = self.read(env, ins["rhs"], bits)
        defined = z3.And(ad, bd)
        amount = literal(ins["rhs"], bits)

        def between(low, high):
            """An unmodeled result, kept only within bounds the checker also knows."""
            other = fresh()
            constraints.extend((other >= 0, other < modulus,
                                z3.Implies(defined, z3.And(*low(other), *high(other)))))
            return defined, other

        if op in ("add", "sub", "mul", "shl"):
            if op in ("mul", "shl") and amount is None:
                if flags.get("nuw") or flags.get("nsw") or op == "shl":
                    # Poison depends on a product or a shift count left unmodeled.
                    defined = z3.BoolVal(False)
                return between(lambda _: [], lambda _: [])
            if op in ("mul", "shl"):
                if op == "shl":
                    if amount >= bits:
                        return z3.BoolVal(False), z3.IntVal(0)
                    amount = 1 << amount
                    b = z3.IntVal(amount)
                raw = a * amount
                # `shl` scales by a positive power of two, even into the sign bit.
                scale = amount - modulus if op == "mul" and amount >= half else amount
                exact = self.signed(a, bits) * scale
            else:
                raw = a + b if op == "add" else a - b
                x, y = self.signed(a, bits), self.signed(b, bits)
                exact = x + y if op == "add" else x - y
            if flags.get("nuw"):
                defined = z3.And(defined, raw >= 0, raw < modulus)
            if flags.get("nsw"):
                defined = z3.And(defined, exact >= -half, exact < half)
            return defined, raw % modulus
        if op in ("udiv", "urem"):
            defined = z3.And(defined, b != 0)
            if flags.get("exact"):
                defined = z3.And(defined, a % amount == 0) if amount else z3.BoolVal(False)
            if amount:
                return defined, a % amount if op == "urem" else a / amount
            if op == "urem":
                return between(lambda v: [v < b], lambda v: [v <= a])
            return between(lambda _: [], lambda v: [v <= a])
        if op in ("sdiv", "srem"):
            minimum = z3.And(a == half, b == modulus - 1)
            defined = z3.And(defined, b != 0, z3.Not(minimum))
            if flags.get("exact"):
                defined = z3.BoolVal(False)
            return between(lambda _: [], lambda _: [])
        if op in ("lshr", "ashr"):
            defined = z3.And(defined, b < bits)
            if amount is None or amount >= bits:
                if flags.get("exact"):
                    defined = z3.BoolVal(False)
                return between(lambda _: [], lambda v: [v <= a] if op == "lshr" else [])
            if flags.get("exact"):
                defined = z3.And(defined, a % (1 << amount) == 0)
            if op == "lshr":
                return defined, a / (1 << amount)
            return defined, (self.signed(a, bits) / (1 << amount)) % modulus
        # Bit operations stay linear: exact for a low mask, bounds otherwise.
        if op == "and":
            if amount is not None and amount & (amount + 1) == 0:
                return defined, a % (amount + 1)
            return between(lambda _: [], lambda v: [v <= a, v <= b])
        if flags.get("disjoint"):
            defined = z3.BoolVal(False)
        if op == "or":
            return between(lambda v: [v >= a, v >= b], lambda v: [v <= a + b])
        return between(lambda _: [], lambda v: [v <= a + b])

    def step(self, pred, label):
        """Constraints of one block, its successor edges and its selector."""
        z3 = self.z3
        snapshot = self.variables("in", label)
        env = dict(snapshot)
        bound, constraints = [], []
        for name, (defined, value) in snapshot.items():
            bound.extend((defined, value))
            constraints.extend((value >= 0, value < 1 << self.widths[name],
                                z3.Implies(z3.Not(defined), value == 0)))

        def fresh():
            bound.append(z3.Int(f"free{len(bound)}"))
            return bound[-1]

        for ins in self.blocks[label][:-1]:
            if (name := ins.get("result")) not in self.widths:
                env.pop(name, None)
                continue
            defined, value = self.evaluate(ins, env, snapshot, pred, fresh, constraints)
            d, v = z3.Bool(f"d.{ins['result']}"), z3.Int(f"v.{ins['result']}")
            bound.extend((d, v))
            constraints.extend((d == defined, v == z3.If(defined, value, 0)))
            env[ins["result"]] = (d, v)
        term = self.blocks[label][-1]
        selector, edges = None, []
        if term["op"] == "br":
            edges = [(rp.successors(term)[0], z3.BoolVal(True))]
        elif term["op"] == "cbr":
            selector, value = self.read(env, term["cond"], 1)
            yes, no = rp.successors(term)
            edges = [(yes, value != 0), (no, value == 0)]
        elif term["op"] == "switch":
            bits = width(term["ty"])
            selector, value = self.read(env, term["v"], bits)
            listed = []
            for case, target in term["cases"]:
                listed.append(value == case % (1 << bits))
                edges.append((target.lstrip("%"), listed[-1]))
            edges.append((term["default"].lstrip("%"), z3.Not(z3.Or(*listed))))
        if selector is not None:
            edges = [(dst, z3.And(selector, guard)) for dst, guard in edges]
        return env, bound, constraints, selector, edges

    def solve(self):
        """The fixed point engine, or None unless Spacer rules out `bad`."""
        z3 = self.z3
        fp = z3.Fixedpoint()
        fp.set(engine="spacer", timeout=TIMEOUT_MS)
        # Keep every cut predicate, so each has its own invariant.
        fp.set("xform.slice", False)
        fp.set("xform.inline_linear", False)
        fp.set("xform.inline_eager", False)
        for relation in (*self.relations.values(), self.bad):
            fp.register_relation(relation)

        def rule(bound, head, body):
            fp.add_rule(z3.ForAll(bound, z3.Implies(z3.And(*body), head)) if bound
                        else z3.Implies(z3.And(*body), head))

        def state(edge, env):
            return self.relations[edge](*[x for n in self.live[edge[1]]
                                          for x in env.get(n, (z3.BoolVal(False), z3.IntVal(0)))])

        start = self.variables("in", "entry")
        conditions = [z3.BoolVal(True)]
        for name, (defined, value) in start.items():
            conditions.extend((defined, value >= 0, value < 1 << self.widths[name]))
        rule([x for pair in start.values() for x in pair], state(("", "entry"), start), conditions)
        for edge in self.relations:
            pred, label = edge
            env, bound, constraints, selector, edges = self.step(pred, label)
            body = [state(edge, env if not self.live[label] else self.variables("in", label)),
                    *constraints]
            for dst, guard in edges:
                rule(bound, state((label, dst), env), [*body, guard])
            if selector is not None:
                rule(bound, self.bad(), [*body, z3.Not(selector)])
        answer = fp.query(self.bad())
        self.verdict = "reachable" if answer == z3.sat else "timeout"
        return fp if answer == z3.unsat else None

    def hull(self, fp, edge):
        """Interval hull of one cut invariant; None when the cut is unreachable."""
        z3 = self.z3
        pred, label = edge
        env = self.variables("cut", label)
        flat = [x for n in self.live[label] for x in env[n]]
        cover = fp.get_cover_delta(-1, self.relations[edge])
        solver = z3.Solver()
        solver.set(timeout=TIMEOUT_MS)
        solver.add(z3.substitute_vars(cover, *flat))
        for name, (defined, value) in env.items():
            solver.add(value >= 0, value < 1 << self.widths[name],
                       z3.Implies(z3.Not(defined), value == 0))

        def possible(*extra):
            answer = solver.check(*extra)
            if answer == z3.unknown:
                raise Unsupported("timeout")
            return answer == z3.sat

        if not possible():
            return None
        values = {}
        for name, (defined, value) in env.items():
            if possible(z3.Not(defined)):
                continue
            if not self.widths[name]:
                values[name] = rp.WORD
                continue
            top = (1 << self.widths[name]) - 1
            bounds = []
            for least in (True, False):
                lo, hi = 0, top
                while lo < hi:
                    mid = (lo + hi + (not least)) // 2
                    if least:
                        lo, hi = (lo, mid) if possible(value <= mid) else (mid + 1, hi)
                    else:
                        lo, hi = (mid, hi) if possible(value >= mid) else (lo, mid - 1)
                bounds.append(lo)
            values[name] = rp.WORD if bounds == [0, top] else rp.Span(*bounds)
        return values


def relax(fn, cuts):
    """Weaken a candidate toward the checker's coarser transfer. It refines
    fewer guards than the solver, for instance none on an unbounded
    parameter. A register still growing after half the rounds loses its bound."""
    blocks = dict(fn["blocks"])
    live = rp.live_inputs(blocks)
    cuts = dict(cuts)
    for turn in range(2 * RELAX_ROUNDS):
        changed = False
        for key in list(cuts):
            pred, label = key
            for dst, out in rp.transfer(blocks[label], pred, fn.get("entry_slot"), cuts[key], {}):
                out = {k: out[k] for k in live[dst] if k in out}
                old = cuts.get((label, dst))
                new = out if old is None else rp.join(old, out)
                if new == old:
                    continue
                if old is not None and turn >= RELAX_ROUNDS:
                    new = {k: v if v == old[k] else rp.WORD for k, v in new.items()}
                cuts[(label, dst)] = new
                changed = True
        if not changed:
            break
    return cuts


def closed(fn, cuts):
    """Cheap copy of the checker's closure test, so that a candidate which
    cannot replay never reaches a proof batch."""
    blocks = dict(fn["blocks"])
    live = rp.live_inputs(blocks)
    entry = cuts.get(("", "entry"))
    if entry is None or any(s != rp.WORD for s in entry.values()):
        return False
    if not set(entry) <= set(fn["pnames"]):
        return False
    for (pred, label), env in cuts.items():
        if label not in blocks:
            return False
        edges = rp.transfer(blocks[label], pred, fn.get("entry_slot"), env, {}, check=True)
        if edges is None:
            return False
        for dst, out in edges:
            out = {k: out[k] for k in live[dst] if k in out}
            cut = cuts.get((label, dst))
            if cut is None or rp.join(cut, out) != cut:
                return False
    return True


def candidate(fn, z3):
    """Interval cuts from a Spacer invariant, before the closure test."""
    encoding = Encoding(z3, fn)
    fp = encoding.solve()
    if fp is None:
        raise Unsupported(encoding.verdict)
    cuts = {}
    for edge in encoding.relations:
        values = encoding.hull(fp, edge)
        if values is not None:
            cuts[edge] = values
    return cuts


def propose(fn, *, stats=None, search=candidate):
    """A Dispatch plan for the existing checker, or None."""
    stats = Counter() if stats is None else stats
    z3 = load()
    if z3 is None:
        stats["unavailable"] += 1
        return None
    try:
        cuts = search(fn, z3)
        if not closed(fn, cuts):
            cuts = relax(fn, cuts)
    except Unsupported as reason:
        stats[f"unsupported:{reason}"] += 1
        return None
    except z3.Z3Exception as error:
        # Spacer reports its own time limit this way.
        stats["timeout" if "canceled" in str(error) else "solver-error"] += 1
        return None
    if not closed(fn, cuts):
        stats["rejected"] += 1
        return None
    stats["proposed"] += 1
    return dict(cuts=rp.certificate(cuts))


def replay(fn, plan):
    """Check one proposal with the production theorem and the axiom gate."""
    name = f"fn_{extract.lean_symbol(fn['name'])}"
    code = rp.HEADER + rp.declaration(fn) + forward.statement(0, name, "Dispatch", plan)
    try:
        cache.run_lean(code, 1, cache.MEMORY_MIB)
    except subprocess.CalledProcessError:
        return False
    return True


def compare(work, output):
    """Run both search modes over one recorded SSA build (a directory of `.ll`)."""
    if load() is None:
        raise ValueError(f"z3 {VERSION} is required")
    counts, seconds, stats, rows = Counter(), Counter(), Counter(), []

    def timed(key, run):
        start = time.monotonic()
        value = run()
        seconds[key] += time.monotonic() - start
        return value

    def fallback(fn):
        # Replay before granting anything; a rejected proposal is not a plan.
        plan = timed("spacer", lambda: propose(fn, stats=stats))
        if not plan:
            return None
        if not timed("replay", lambda: replay(fn, plan)):
            stats["replay-rejected"] += 1
            return None
        rows.append(dict(unit=unit, name=fn["name"], certificate_bytes=len(plan["cuts"]),
                         ssa_sha256=sha256(rp.declaration(fn).encode()).hexdigest()))
        return plan

    inventory = sha256()
    for unit, path in cache.inputs(work, None):
        text = path.read_bytes()
        inventory.update(json.dumps([unit, sha256(text).hexdigest()]).encode())
        for fn in extract.iter_functions(text.decode()):
            counts["functions"] += 1
            if not forward.cyclic(fn) or not any(
                    body and body[-1]["op"] in ("cbr", "switch") for _, body in fn["blocks"]):
                continue
            counts["cyclic_selectors"] += 1
            if "Dispatch" in timed("worklist", lambda: forward.search(fn)):
                counts["worklist"] += 1
                continue
            counts["open"] += 1
            if fallback(fn):
                counts["spacer_replayed"] += 1
        print(unit, dict(counts), file=sys.stderr, flush=True)
    if not counts["functions"]:
        raise ValueError("no SSA definitions in snapshot")
    result = dict(solver=VERSION, inventory_sha256=inventory.hexdigest(), counts=dict(counts),
                  seconds={k: round(v, 1) for k, v in seconds.items()},
                  outcomes=dict(sorted(stats.items())), closures=rows)
    output.write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: lake env python3 solver/flow/spacer.py IR_DIRECTORY REPORT.json")
    compare(Path(sys.argv[1]), Path(sys.argv[2]))
