"""Untrusted invariant search for defined selectors and store payloads.

Each cutpoint is an incoming CFG edge. Absence from the edge map means
unreachable, absence from the register map means possibly poison. The
checker independently evaluates every instruction, guard, and successor.
"""
from collections import deque
from dataclasses import dataclass, replace
from hashlib import sha256
from functools import cached_property
from io import StringIO
import json
import re
from pathlib import Path

import cache
import scc_summary
from summary import extract


@dataclass(frozen=True)
class Span:
    lo: int = 0
    hi: int | None = None

    def clip(self, width):
        return self if self.hi is not None and self.hi < 1 << width else Span(0, (1 << width) - 1)

    def masked(self, width):
        """Mask endpoints only when every value loses the same multiple."""
        modulus = 1 << width
        if self.lo // modulus != self.hi // modulus:
            return WORD
        return Span(self.lo % modulus, self.hi % modulus)

    def truncate(self, fw, tw, flags):
        s = self.clip(fw)
        modulus = 1 << tw
        if flags.get("nuw") and s.hi >= modulus:
            return None
        result = s.masked(tw)
        if result == WORD:
            return None if flags.get("nsw") else Span(0, modulus - 1)
        if flags.get("nsw"):
            # A span crossing a sign bit has no single signed interval.
            if s.lo < 1 << (fw - 1) <= s.hi or result.lo < 1 << (tw - 1) <= result.hi:
                return None
            if s.signed(fw) != result.signed(tw):
                return None
        return result

    def varying_bits(self):
        """All bits below the common prefix can vary inside the interval."""
        return (1 << (self.lo ^ self.hi).bit_length()) - 1

    def remainder(self, divisor):
        """Remainder of nonnegative magnitudes with a positive divisor."""
        q = self.lo // divisor.hi
        if q == self.hi // divisor.lo:
            return Span(self.lo - q * divisor.hi, self.hi - q * divisor.lo)
        return Span(0, min(self.hi, divisor.hi - 1))

    def divisible_by(self, divisor):
        """The caller has already excluded zero divisors and signed overflow."""
        return (self.lo == self.hi == 0 or
                (divisor.lo == divisor.hi and
                 (abs(divisor.lo) == 1 or
                  (self.lo == self.hi and self.lo % divisor.lo == 0))))

    def magnitude(self):
        """Absolute bounds of a signed interval with a uniform sign."""
        return Span(-self.hi, -self.lo) if self.hi < 0 else self

    def signed(self, width):
        sign = 1 << (width - 1)
        if self.hi < sign:
            return self
        if self.lo >= sign:
            return Span(self.lo - 2 * sign, self.hi - 2 * sign)
        return Span(-2 * sign, 2 * sign)

    @staticmethod
    def from_signed(lo, hi, width):
        """Map in-range signed endpoints back to one unsigned interval."""
        if lo >= 0:
            return Span(lo, hi)
        modulus = 1 << width
        if hi < 0:
            return Span(lo + modulus, hi + modulus)
        return Span(0, modulus - 1)


WORD = Span()
# Both zero-count intrinsics can produce poison on zero.
ZERO_COUNT = re.compile(r"llvm\.(ctlz|cttz)\.i([1-9]\d*)")
TOTAL_INTRINSIC = re.compile(r"llvm\.(fsh[lr]|[us]m(?:in|ax)|[us](?:add|sub)\.sat|ctpop|bitreverse|bswap)\.i([1-9]\d*)")
SCALAR = {"add", "sub", "mul", "and", "or", "xor", "shl", "ashr", "lshr",
          "udiv", "sdiv", "urem", "srem"}
SUPPORTED = SCALAR | {"phi", "icmp", "zext", "sext", "trunc", "freeze",
                      "select", "gep", "alloca", "load", "store", "call",
                      "call_asm", "extractvalue", "ptrtoint", "inttoptr",
                      "insertvalue", "extractelement", "insertelement",
                      "shufflevector", "bitcast", "fneg"}
TERMS = ("ret", "br", "cbr", "switch", "unreachable")


def terminated(fn, admit, *, entry_first=True):
    """Blocks in order, or None unless each ends in a terminator and
    admits every preceding instruction."""
    blocks = fn["blocks"]
    if not blocks or (entry_first and blocks[0][0] != "entry"):
        return None
    for _, body in blocks:
        if not body or body[-1]["op"] not in TERMS or not all(admit(i) for i in body[:-1]):
            return None
    return blocks


def read(env, value, width):
    if value.startswith("%"):
        return env.get(value)
    if value.startswith("@"):
        return WORD
    if value in ("false", "null", "zeroinitializer"):
        return Span(0, 0)
    if value == "true":
        return Span(1, 1)
    if value.lstrip("-").isdigit():
        x = int(value) % (1 << width)
        return Span(x, x)
    return None


def binary(op, flags, width, left, right):
    a, b = left.clip(width), right.clip(width)
    if op in ("and", "or", "xor"):
        va, vb = a.varying_bits(), b.varying_bits()
        if op == "xor":
            base, varying = a.lo ^ b.lo, va | vb
            return Span(base & ~varying, base | varying)
        must_a, must_b = a.lo & ~va, b.lo & ~vb
        may_a, may_b = a.lo | va, b.lo | vb
        if op == "and":
            return Span(must_a & must_b, min(a.hi, b.hi, may_a & may_b))
        if not (may_a & may_b) and a.hi + b.hi < 1 << width:
            return Span(a.lo + b.lo, a.hi + b.hi)
        if flags.get("disjoint"):
            return None
        return Span(max(a.lo, b.lo, must_a | must_b), may_a | may_b)
    sign = 1 << (width - 1)
    x, y = a.signed(width), b.signed(width)
    if op == "add":
        lo, hi, modulus = a.lo + b.lo, a.hi + b.hi, 1 << width
        if flags.get("nsw") and not (-sign <= x.lo + y.lo and x.hi + y.hi < sign):
            return None
        if hi < modulus:
            return Span(lo, hi)
        if flags.get("nuw"):
            return None
        return Span(lo - modulus, hi - modulus) if lo >= modulus else WORD
    if op == "sub" and (not flags.get("nuw") or b.hi <= a.lo):
        if not flags.get("nsw") or (-sign <= x.lo - y.hi and x.hi - y.lo < sign):
            if b.hi <= a.lo:
                return Span(a.lo - b.hi, a.hi - b.lo)
            if a.hi < b.lo:
                modulus = 1 << width
                return Span(a.lo + modulus - b.hi, a.hi + modulus - b.lo)
            return WORD
    if op in ("udiv", "urem") and 0 < b.lo <= b.hi:
        if op == "udiv":
            if flags.get("exact") and not a.divisible_by(b):
                return None
            return Span(a.lo // b.hi, a.hi // b.lo)
        return a.remainder(b)
    if op in ("sdiv", "srem"):
        if (y.lo > 0 or y.hi < 0) and (y.hi < -1 or y.lo > -1 or x.lo > -sign):
            if op == "sdiv" and flags.get("exact") and not x.divisible_by(y):
                return None
            if x.lo < 0 <= x.hi:
                return WORD
            u, v = x.magnitude(), y.magnitude()
            if not v.lo or not v.hi:
                return WORD
            if op == "srem":
                magnitude = u.remainder(v)
                negative = x.lo < 0
            else:
                magnitude = Span(u.lo // v.hi, u.hi // v.lo)
                negative = (x.lo < 0) != (y.lo < 0)
            if magnitude.hi >= 1 << width:
                return WORD
            if not negative or magnitude.hi == 0:
                return magnitude
            if magnitude.lo == 0:
                return WORD
            return Span((1 << width) - magnitude.hi, (1 << width) - magnitude.lo)
    if op in ("mul", "shl"):
        # Use a positive scale, even for a shift into the sign bit.
        if op == "shl":
            if not b.lo <= b.hi < width:
                return None
            b = y = Span(1 << b.lo, 1 << b.hi)
        else:
            y = Span(max(-sign, y.lo), min(sign - 1, y.hi))
        upper = a.hi * b.hi
        if flags.get("nuw") and upper >= 2 * sign:
            return None
        # Clip sign-crossing words before taking the four products.
        products = [i * j for i in (max(-sign, x.lo), min(sign - 1, x.hi))
                    for j in (y.lo, y.hi)]
        lo, hi = min(products), max(products)
        fits = -sign <= lo and hi < sign
        if flags.get("nsw") and not fits:
            return None
        result = Span(a.lo * b.lo, upper).masked(width)
        if result != WORD or not fits:
            return result
        return Span.from_signed(lo, hi, width)
    if op in ("ashr", "lshr") and b.hi < width:
        # Alignment for the largest shift implies alignment for every smaller one.
        if flags.get("exact") and b.hi and (a.lo != a.hi or a.lo % (1 << b.hi)):
            return None
        if b.lo > b.hi:
            return WORD
        if op == "lshr":
            return Span(a.lo >> b.hi, a.hi >> b.lo)
        # Arithmetic shifts move negative endpoints toward -1. Choose
        # counts independently even when the interval crosses the sign bit.
        top = (1 << width) - 1
        lo = a.lo >> b.hi if a.lo < sign else top - ((top - a.lo) >> b.lo)
        hi = a.hi >> b.lo if a.hi < sign else top - ((top - a.hi) >> b.hi)
        return Span(lo, hi)
    return None


def comparison(pred, width, left, right):
    """Only force an i1 when the whole product of masked ranges agrees."""
    a, b = left.clip(width), right.clip(width)
    if pred in ("eq", "ne"):
        same = a.lo == a.hi == b.lo == b.hi
        apart = a.hi < b.lo or b.hi < a.lo
        yes, no = (same, apart) if pred == "eq" else (apart, same)
    else:
        if pred.startswith("s"):
            a, b = a.signed(width), b.signed(width)
        if pred in ("ugt", "uge", "sgt", "sge"):
            a, b = b, a
        if pred in ("ult", "ugt", "slt", "sgt"):
            yes, no = a.hi < b.lo, b.hi <= a.lo
        elif pred in ("ule", "uge", "sle", "sge"):
            yes, no = a.hi <= b.lo, b.hi < a.lo
        else:
            return Span(0, 1)
    return Span(1, 1) if yes else Span(0, 0) if no else Span(0, 1)


def incoming(ins, pred, slot):
    for value, label in ins["incoming"]:
        if ("entry" if label == slot else label.lstrip("%")) == pred:
            return value
    return "poison"


def evaluate(ins, env, snapshot, pred, slot, calls):
    op = ins["op"]
    flags = ins.get("flags", {})
    if op == "icmp":
        operands = extract.icmp_operands(ins)
        width = int(extract.iw(ins["ty"]))
        if not operands:
            return None
        a, b = (read(env, v, width) for v in operands)
        if a is None or b is None:
            return None
        if not ins["ty"].startswith("i"):
            return Span(0, 1)
        return comparison(ins["pred"], width, a, b)
    w = int(extract.iw(ins.get("ty"), 32)) or 32
    if op == "call" and "checked" not in ins:
        name = ins["callee"]
        if name in calls:
            return calls[name].clip(64)
        zeros = ZERO_COUNT.fullmatch(name or "")
        if zeros:
            args = ins["args"]
            if len(args) != 2 or args[1] not in ("true", "false", "1", "0"):
                return None
            width = int(zeros[2])
            value = read(env, args[0], width)
            if value is None:
                return None
            s = value.clip(width)
            if args[1] in ("true", "1") and s.lo == 0:
                return None
            if zeros[1] == "ctlz":
                return Span(width - s.hi.bit_length(), width - s.lo.bit_length())
            # Only the lower endpoint can have the whole varying suffix clear.
            n = (s.lo & -s.lo).bit_length() - 1 if s.lo else width
            if s.lo == s.hi:
                return Span(n, n)
            return Span(0, max(n, (s.lo ^ s.hi).bit_length() - 1))
        intrinsic = TOTAL_INTRINSIC.fullmatch(name or "")
        if intrinsic:
            width = int(intrinsic[2])
            if intrinsic[1] in ("fshl", "fshr"):
                if len(ins["args"]) != 3:
                    return None
                hi, lo, count = (read(env, arg, width) for arg in ins["args"])
                if hi is None or lo is None or count is None:
                    return None
                hi, lo, count = hi.clip(width), lo.clip(width), count.clip(width)
                left = intrinsic[1] == "fshl"
                va, vb = hi.varying_bits(), lo.varying_bits()
                must = ((hi.lo & ~va) << width) | (lo.lo & ~vb)
                may = ((hi.lo | va) << width) | (lo.lo | vb)
                mask = (1 << width) - 1

                def window(amount):
                    n = amount % width
                    if not n:
                        return hi if left else lo
                    offset = width - n if left else n
                    return Span((must >> offset) & mask, (may >> offset) & mask)

                # Every further count repeats a window from the first period.
                result = window(count.lo)
                for amount in range(count.lo + 1, min(count.hi + 1, count.lo + width)):
                    result = hull(result, window(amount))
                return result
            if intrinsic[1] in ("ctpop", "bitreverse", "bswap"):
                if len(ins["args"]) != 1:
                    return None
                value = read(env, ins["args"][0], width)
                if value is None:
                    return None
                a = value.clip(width)
                varying = a.varying_bits()
                must, may = a.lo & ~varying, a.lo | varying
                if intrinsic[1] == "ctpop":
                    # Only the masks themselves can attain the extreme counts.
                    return Span(must.bit_count() + (must < a.lo),
                                may.bit_count() - (a.hi < may))
                if intrinsic[1] == "bswap" and width % 16:
                    return None

                # Both permutations preserve bit inclusion irrespective of numeric order.
                def reverse(x):
                    if intrinsic[1] == "bitreverse":
                        return int(f"{x:0{width}b}"[::-1], 2)
                    return int.from_bytes(x.to_bytes(width // 8, "little"), "big")

                return Span(reverse(must), reverse(may))
            if intrinsic[1] in ("umin", "umax", "smin", "smax") or intrinsic[1].endswith(".sat"):
                if len(ins["args"]) != 2:
                    return None
                a, b = (read(env, arg, width) for arg in ins["args"])
                if a is None or b is None:
                    return None
                a, b = a.clip(width), b.clip(width)
                if intrinsic[1] == "uadd.sat":
                    cap = (1 << width) - 1
                    return Span(min(cap, a.lo + b.lo), min(cap, a.hi + b.hi))
                if intrinsic[1] == "usub.sat":
                    return Span(max(0, a.lo - b.hi), max(0, a.hi - b.lo))
                limit = max if intrinsic[1] in ("umax", "smax") else min
                if intrinsic[1].startswith("u"):
                    return Span(limit(a.lo, b.lo), limit(a.hi, b.hi))
                a, b = a.signed(width), b.signed(width)
                sign = 1 << (width - 1)
                if intrinsic[1] in ("sadd.sat", "ssub.sat"):
                    def clamp(z):
                        return max(-sign, min(sign - 1, z))

                    # Bound both signed inputs before combining the endpoints.
                    a_lo, a_hi = max(-sign, a.lo), min(sign - 1, a.hi)
                    b_lo, b_hi = max(-sign, b.lo), min(sign - 1, b.hi)
                    if intrinsic[1] == "ssub.sat":
                        lo, hi = clamp(a_lo - b_hi), clamp(a_hi - b_lo)
                    else:
                        lo, hi = clamp(a_lo + b_lo), clamp(a_hi + b_hi)
                else:
                    lo = max(-sign, limit(a.lo, b.lo))
                    hi = min(sign - 1, limit(a.hi, b.hi))
                return Span.from_signed(lo, hi, width)
    if "pointer_bits" in ins:
        src, dst = (int(extract.iw(ins[k], ins["pointer_bits"])) for k in ("from", "to"))
        value = read(env, ins["v"], src)
        return value and value.clip(src).clip(dst)
    if op == "phi":
        return read(snapshot, incoming(ins, pred, slot), int(extract.iw(ins["ty"])))
    if op in SCALAR:
        a, b = read(env, ins["lhs"], w), read(env, ins["rhs"], w)
        if a is None or b is None:
            return None
        return binary(op, flags, w, a, b)
    if op == "freeze":
        return read(env, ins["v"], int(extract.iw(ins["ty"]))) or WORD
    if op == "alloca":
        return WORD
    if op == "gep" and (ins.get("byte_offset", 0) is not None
                        or "stride_bytes" in ins or "indexed" in ins):
        base = read(env, ins["base"], 64)
        if base and all(read(env, v, 64) for _, v in ins["steps"]):
            if base.hi is not None and base.lo >> 64 == base.hi >> 64:
                block = base.lo >> 64
                return Span(block << 64, ((block + 1) << 64) - 1)
            return WORD
    if op == "select":
        cond = read(env, ins["cond"], 1)
        if cond is None:
            return None
        width = int(extract.iw(ins["ty"]))
        if cond.hi == 0 or cond.lo > 0:
            return read(env, ins["f" if cond.hi == 0 else "t"], width)
        a, b = read(env, ins["t"], width), read(env, ins["f"], width)
        if a is None or b is None:
            return None
        return hull(a, b)
    if op in ("zext", "sext", "trunc"):
        fw, tw = int(extract.iw(ins["from"], 32)), int(extract.iw(ins["to"], 32))
        a = read(env, ins["v"], fw)
        if a is None:
            return None
        if op == "trunc":
            return a.truncate(fw, tw, flags)
        if op == "sext":
            if a.hi is not None and a.hi < 1 << max(0, min(fw, tw) - 1):
                return a
            return WORD
        s = a.clip(fw)
        if not flags.get("nneg") or s.hi < 1 << (fw - 1):
            return s.clip(tw)
    return None


def successors(term):
    names = [term[k] for k in ("target", "t", "f", "default") if k in term]
    return [l.lstrip("%") for l in names + [l for _, l in term.get("cases", [])]]


def switch_successors(term, env):
    """Mirror Reduced.switchTargets, including the emitted narrowing of a
    narrow register selector."""
    s = read(env, term["v"], 64)
    bits = int(term["ty"][1:])
    if s is not None and bits < 64 and term["v"].startswith("%"):
        s = s.truncate(64, bits, {})
    if s is None or s.hi is None:
        return successors(term)
    mask = (1 << 64) - 1
    listed = [(c & mask, l.lstrip("%")) for c, l in term["cases"]]
    labels = [l for c, l in listed if s.lo <= c <= s.hi]
    values = {c for c, _ in listed}
    if (s.hi - s.lo < len(listed) and
            all(x in values for x in range(s.lo, s.hi + 1))):
        return labels
    return [term["default"].lstrip("%")] + labels


def signed_guard(s, width, cut, below):
    """Intersect in each sign half before joining in unsigned order."""
    sign = 1 << (width - 1)
    pieces = []
    for lo, stop, boundary in ((s.lo, min(sign, s.hi + 1), cut),
                               (max(sign, s.lo), s.hi + 1, cut + (1 << width))):
        if below:
            stop = min(stop, boundary)
        else:
            lo = max(lo, boundary)
        if lo < stop:
            pieces.append(Span(lo, stop - 1))
    return Span(pieces[0].lo, pieces[-1].hi) if pieces else s


def signed_increment(update, test):
    """Direction of a constant nsw addition observed by the branch."""
    if (update["op"] != "add" or not update.get("flags", {}).get("nsw")
            or update["ty"] != test["ty"] or not update["ty"].startswith("i")
            or not update["ty"][1:].isdigit()
            or test["lhs"] not in (update["lhs"], update["result"])
            or not update["rhs"].lstrip("-").isdigit()):
        return None
    width = int(update["ty"][1:])
    step = int(update["rhs"]) % (1 << width)
    if not step:
        return None
    return step < 1 << (width - 1)


def selected_rise(body, pos):
    """A pointer select that can be concrete only on a strict offset rise."""
    lo, hi, cmp, sel = body[pos:pos + 4]
    if (lo["op"] == hi["op"] == "ptrtoint" and lo.get("pointer_bits") == hi.get("pointer_bits") == 64
            and lo["to"] == hi["to"] == "i64" and cmp["op"] == "icmp" and cmp["ty"] == "i64"
            and cmp["pred"] == "ult" and not cmp.get("samesign")
            and (cmp["lhs"], cmp["rhs"]) == (lo["result"], hi["result"])
            and sel["op"] == "select" and sel["cond"] == cmp["result"]
            and sel["t"] == hi["v"] and sel["f"] == "poison"):
        return lo["v"], sel["result"]


def counter_floor(update, test, side):
    """Zero denotes a defined no-wrap increase. Otherwise the continuing
    branch must imply at least one full stride before the next decrement."""
    ty, value = update["ty"], update["rhs"]
    if (ty != test["ty"] or not ty.startswith("i") or not ty[1:].isdigit()
            or not value.lstrip("-").isdigit()):
        return None
    width = int(ty[1:])
    modulus = 1 << width
    step = int(value) % modulus
    if not step or not width:
        return None
    if update["op"] == "add" and update.get("flags", {}).get("nuw"):
        return 0
    if update["op"] == "udiv":
        if step < 2 or update.get("flags", {}).get("exact"):
            return None
        stride = 1
    elif update["op"] == "lshr":
        if step >= width or update.get("flags", {}).get("exact"):
            return None
        stride = 1
    else:
        stride = modulus - step if update["op"] == "add" else step
    literal = test["rhs"]
    if not literal.lstrip("-").isdigit():
        return None
    k = int(literal) % modulus
    pred = test["pred"]
    if (pred, side) in (("ne", True), ("eq", False)):
        return stride if k == 0 and stride == 1 else None
    if pred.startswith("s"):
        k -= modulus if k >= modulus // 2 else 0
        pred = "u" + pred[1:]
    if (pred, side) in (("ugt", True), ("ule", False)):
        return stride if k + 1 >= stride else None
    if (pred, side) in (("uge", True), ("ult", False)):
        return stride if k >= stride else None
    return None


def guard_bounds(test, selector, env):
    """Refine the compared register only when its full word fits the comparison."""
    pred = test.get("pred")
    if (pred not in ("eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge")
            or test["result"] != selector or not test["ty"].startswith("i")):
        return None
    reg, literal = test["lhs"], test["rhs"]
    if not reg.startswith("%"):
        reg, literal = literal, reg
        if pred not in ("eq", "ne"):
            pred = pred[0] + {"lt": "gt", "le": "ge", "gt": "lt", "ge": "le"}[pred[1:]]
    literal = {"true": "1", "false": "0"}.get(literal, literal)
    if reg == selector or reg not in env or not literal.lstrip("-").isdigit():
        return None
    w = int(extract.iw(test["ty"], 32)) or 32
    s = env[reg]
    if s.hi is None or s.hi >= 1 << w:
        return None
    k = int(literal) % (1 << w)
    if pred in ("eq", "ne"):
        same = Span(k, k) if s.lo <= k <= s.hi else s
        # An interval cannot exclude an interior point or represent an empty edge.
        other = s
        if k == s.lo < s.hi:
            other = Span(s.lo + 1, s.hi)
        elif s.lo < s.hi == k:
            other = Span(s.lo, s.hi - 1)
        return (reg, same, other) if pred == "eq" else (reg, other, same)
    # First value on the high side, possibly one past the maximum.
    cut = k + (pred[1:] in ("le", "gt"))
    if pred.startswith("s"):
        if k >= 1 << (w - 1):
            cut -= 1 << w
        low = signed_guard(s, w, cut, True)
        high = signed_guard(s, w, cut, False)
    else:
        low = Span(s.lo, max(s.lo, min(s.hi, cut - 1)))
        high = Span(min(s.hi, max(s.lo, cut)), s.hi)
    return (reg, low, high) if pred[1:] in ("lt", "le") else (reg, high, low)


def store_value(ins):
    """Accept only scalar operands that survive lowering to an actual store."""
    match = re.fullmatch(r"store (?:volatile )?(?:i[1-9]\d*|ptr) ([-%@\w.$]+), ptr .*", ins["raw"])
    if match and "Val.undef" not in extract.emit_insn(ins):
        return match[1]
    return ""


def transfer(body, pred, slot, snapshot, calls, *, check=False, returns=None, stores=False):
    env = snapshot.copy()
    # A checked pair lives outside the scalar environment, only through
    # consecutive projections in this block. Raw extracts emit Instr.extram.
    pair = None
    for ins in body[:-1]:
        if stores and ins["op"] == "store" and read(env, store_value(ins), 64) is None:
            return None
        name = ins.get("result")
        value = None
        if ins["op"] == "extractvalue":
            # Member-form extracts (no `idx`) lower to Instr.extractvalue,
            # which keeps the pair source; only idx-form extracts project it.
            if pair and "idx" in ins and ins["v"] == pair[0] and ins["idx"] in (0, 1):
                value = Span(0, (1 << pair[1]) - 1 if ins["idx"] == 0 else 1)
        else:
            pair = None
            if ins["op"] == "call" and "checked" in ins:
                width = int(ins["checked"][2])
                args = ins["args"]
                if (name and width > 0 and len(args) == 2 and
                        all(read(env, arg, width) is not None for arg in args)):
                    pair = (name, width)
            elif name:
                value = evaluate(ins, env, snapshot, pred, slot, calls)
        if name:
            if value is None:
                env.pop(name, None)
            else:
                env[name] = value
    term = body[-1]
    selector = term.get("cond", term.get("v"))
    if check and term["op"] in ("cbr", "switch"):
        if not read(env, selector, 1 if term["op"] == "cbr" else 64):
            return None
    if returns is not None and term["op"] == "ret":
        width, values = returns
        values.append(read(env, term["v"], width) if term["v"] else Span(0, 0))
    targets = switch_successors(term, env) if term["op"] == "switch" else successors(term)
    edges = [(l, env) for l in targets]
    taken = feasible(term, read(env, selector, 1)) if term["op"] == "cbr" else None
    if term["op"] == "cbr" and len(body) > 1:
        bounds = guard_bounds(body[-2], selector, env)
        if bounds:
            reg, yes, no = bounds
            edges = [(edges[0][0], {**env, reg: yes}), (edges[1][0], {**env, reg: no})]
    if taken is not None:
        edges = [edge for edge in edges if edge[0] == taken][:1]
    return edges


def feasible(term, span):
    """The only successor a singleton selector can reach, as in Reduced.exitOK."""
    if span is None or span.lo != span.hi:
        return None
    return (term["t"] if span.lo else term["f"]).lstrip("%")


def live_inputs(blocks, *, stores=False):
    """Propagate uses to definitions. Phi alternatives read the old snapshot."""
    live = {label: set() for label in blocks}
    defs = {label: set() for label in blocks}
    preds = {label: set() for label in blocks}
    for label, body in blocks.items():
        for ins in body:
            uses = [ins.get(k) for k in ("lhs", "rhs", "v", "base", "cond")]
            if ins["op"] == "call" and ("checked" in ins or
                                        TOTAL_INTRINSIC.fullmatch(ins["callee"] or "") or
                                        ZERO_COUNT.fullmatch(ins["callee"] or "")):
                uses.extend(ins["args"])
            if stores and ins["op"] == "store":
                uses.append(store_value(ins))
            if ins["op"] == "select":
                uses.extend((ins["t"], ins["f"]))
            uses.extend(v for _, v in ins.get("steps", []))
            live[label].update(v for v in uses if v and v.startswith("%") and v not in defs[label])
            live[label].update(v for v, _ in ins.get("incoming", []) if v.startswith("%"))
            defs[label].add(ins.get("result"))
        for dst in successors(body[-1]):
            preds[dst].add(label)
    pending = set(blocks)
    while pending:
        dst = pending.pop()
        for src in preds[dst]:
            extra = live[dst] - defs[src] - live[src]
            if extra:
                live[src].update(extra)
                pending.add(src)
    return live


def hull(a, b):
    if a.hi is None or b.hi is None:
        return WORD
    return Span(min(a.lo, b.lo), max(a.hi, b.hi))


def join(a, b, thresholds=()):
    merged = {}
    for n in a.keys() & b.keys():
        s, t = a[n], b[n]
        span = hull(s, t)
        if span.hi is None or not thresholds:
            merged[n] = span
            continue
        lo, hi = span.lo, span.hi
        if lo < s.lo:
            lo = max(k for k in thresholds if k <= lo)
        if hi > s.hi:
            hi = next((k for k in thresholds if k >= hi), None)
        merged[n] = WORD if hi is None else Span(lo, hi)
    return merged


def infer(fn, calls=None, results=None, *, selectors=True, stores=False, parameters=None, retain_stores=False):
    calls = calls or {}
    blocks = dict(fn["blocks"])
    if "entry" not in blocks or len(blocks) != len(fn["blocks"]):
        return None
    thresholds = {0, 1}
    for body in blocks.values():
        if not body or body[-1]["op"] not in TERMS:
            return None
        if any(dst not in blocks for dst in successors(body[-1])):
            return None
        past_phi = False
        for ins in body[:-1]:
            if ins["op"] not in SUPPORTED or (past_phi and ins["op"] == "phi"):
                return None
            past_phi |= ins["op"] != "phi"
            width = int(extract.iw(ins.get("ty"), 32)) or 32
            thresholds.update(((1 << width) - 1, (1 << (width - 1)) - 1))
            values = [ins.get("lhs", ""), ins.get("rhs", "")]
            values.extend(v for v, _ in ins.get("incoming", []))
            for value in values:
                if value.isdigit():
                    k = int(value)
                    thresholds.update((max(0, k-1), k, k+1))
    thresholds = sorted(thresholds)
    live = live_inputs(blocks, stores=stores or retain_stores)
    index = {l: i for i, l in enumerate(blocks)}
    start = ("", "entry")
    if parameters is None:
        parameters = fn["pnames"]
    initial = {n: WORD for n in parameters if n in live["entry"]}
    cuts = {start: initial}
    pending = deque([start])
    queued = {start}

    def visit(key):
        pred, label = key
        edges = transfer(blocks[label], pred, fn.get("entry_slot"), cuts[key], calls)
        return [((label, dst), {k: env[k] for k in live[dst] if k in env})
                for dst, env in edges]

    while pending:
        key = pending.popleft()
        queued.remove(key)
        for dest, candidate in visit(key):
            # Every cycle has at least one non-increasing edge, including
            # irreducible loops and self edges.
            src, dst = dest
            if dest in cuts:
                candidate = join(cuts[dest], candidate,
                                 thresholds if index[dst] <= index[src] else ())
            if cuts.get(dest) != candidate:
                cuts[dest] = candidate
                if dest not in queued:
                    pending.append(dest)
                    queued.add(dest)

    # Recompute the image without widening. Only demand defined selectors
    # after narrowing, since an overshoot may temporarily lose a bound.
    for iteration in range(len(blocks) + 1):
        image = {start: initial}
        for key in cuts:
            for dest, env in visit(key):
                image[dest] = join(image[dest], env) if dest in image else env
        if any(k not in cuts or join(cuts[k], v) != cuts[k] for k, v in image.items()):
            return None
        if image == cuts or iteration == len(blocks):
            break
        cuts = image
    if not selectors and results is None and not stores:
        return cuts
    returns = (int(extract.iw(fn["ret"])), results) if results is not None else None
    for (pred, label), env in cuts.items():
        if transfer(blocks[label], pred, fn.get("entry_slot"), env, calls,
                    check=selectors, returns=returns, stores=stores) is None:
            return None
    return cuts


class ReducedProduct:
    """One fixed point per entry assumption. A failed observation cannot
    invalidate the other projections or justify assuming full arity."""
    def __init__(self, fn):
        self.fn = fn
        self.blocks = dict(fn["blocks"])
        self.slot = fn.get("entry_slot")

    @cached_property
    def step_parameters(self):
        entry = self.blocks.get("entry")
        if not entry:
            return []
        first = entry[0]
        strict = (first["op"] in SCALAR | {"icmp", "trunc"}
                  and first.get("lhs", first.get("v", "")).startswith("%"))
        return self.fn["pnames"][:1] if strict else []

    @cached_property
    def cuts(self):
        return infer(self.fn, selectors=False, retain_stores=True)

    @cached_property
    def step_cuts(self):
        if self.step_parameters == self.fn["pnames"]:
            return self.cuts
        return infer(self.fn, selectors=False, retain_stores=True, parameters=self.step_parameters)

    @cached_property
    def encoded(self):
        return certificate(self.cuts) if self.cuts else None

    def project(self, *, selectors=False, stores=False):
        if self.cuts and all(transfer(self.blocks[label], pred, self.slot, env, {},
                                      check=selectors, stores=stores) is not None
                             for (pred, label), env in self.cuts.items()):
            return dict(cuts=self.encoded)


def store_plan(fn, product=None):
    """Check explicit stores even across arbitrary replies.

    Unhandled intrinsics and assembly lower to calls. Transfer forgets
    their results, just as it forgets loads. Keep range attributes out
    because lowering a scalar intrinsic can lose a poison condition.
    """
    if not any(i["op"] == "store" for _, _, i in extract.instructions(fn)):
        return None
    if any("call_ranges" in i for _, _, i in extract.instructions(fn)):
        return None
    return (product or ReducedProduct(fn)).project(stores=True)


def store_report(total, count):
    return dict(property="no poison shared store requests from explicit SSA stores, "
                         "excluding writes inside calls and assembly",
                unit="emitted SSA function with matching argument count",
                machine="Solver.EndToEnd.Dispatch.returning",
                theorem="Klean.Llvm.Reduced.verifiedStores",
                tiers=dict(Extracted=total, LocallyCertified=count,
                           ConditionallyMachineVerified=count, ClosedForProperty=count))


def store_theorem(index, name, plan):
    return (f"theorem cert_{index} : Klean.Llvm.Reduced.StoresVerified {name} :=\n"
            f"  Klean.Llvm.Reduced.verifiedStores (cuts := {plan['cuts']}) (by decide +kernel)\n")


def bound(s):
    return "none" if s.hi is None else f"some ⟨{s.lo}, {s.hi}⟩"


def pairs(rows):
    return "[" + ", ".join(f"({json.dumps(b)}, {json.dumps(v)})" for b, v in rows) + "]"


def cutpoint(p, label, env):
    values = ", ".join(f"({json.dumps(n[1:])}, {bound(s)})" for n, s in sorted(env.items()))
    return f"⟨{json.dumps(p)}, {json.dumps(label)}, [{values}]⟩"


def certificate(cuts):
    return "[" + ", ".join(cutpoint(p, l, env) for (p, l), env in sorted(cuts.items())) + "]"


HEADER = """import Solver.Llvm.ReducedProduct
open Klean.Llvm Solver.EndToEnd
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""


def byte_loops(fn):
    """Expose the iterations of ordinary nonvolatile byte transfers.

    This is an alternative emitted SSA, not a claim of equivalence under
    interference. Retain the zero-count bypass, both addresses and each
    memory effect. The fresh continuation becomes the predecessor at
    every original successor phi, including back edges.
    """
    def transfer(ins):
        if ins["op"] != "call" or ins.get("result") or ins.get("indirect"):
            return False
        signature = {"llvm.memcpy.p0.p0.i64": "ptr", "llvm.memset.p0.i64": "i8"}
        kind = signature.get(ins.get("callee"))
        return (kind and ins["arg_tys"] == ["ptr", kind, "i64", "i1"]
                and ins["args"][-1] == "false" and not ins.get("bundles")
                and all(re.fullmatch(r"[%@][-\w.$]+|-?\d+", v) for v in ins["args"][:3]))

    stem = "byte."
    text = str(fn["blocks"]) + str(fn["pnames"])
    while stem in text:
        stem += "."
    blocks, renamed = [], {}
    slot = fn.get("entry_slot")
    for label, body in fn["blocks"]:
        here, prefix = label, []
        for ins in body:
            if not transfer(ins):
                prefix.append(ins)
                continue
            dst, src, length, _ = ins["args"]
            base = stem + str(len(blocks))
            loop, after = base + ".loop", base + ".done"
            key = "%" + base
            zero, idx, nxt = key + ".zero", key + ".index", key + ".next"
            predecessor = slot if here == "entry" and slot else "%" + here
            prefix.extend(map(extract.parse_one_insn, [
                f"{zero} = icmp eq i64 {length}, 0",
                f"br i1 {zero}, label %{after}, label %{loop}"]))
            blocks.append((here, prefix))
            lines = [f"{idx} = phi i64 [ 0, {predecessor} ], [ {nxt}, %{loop} ]"]
            if ins["arg_tys"][1] == "ptr":
                lines.extend([f"{key}.in = getelementptr i8, ptr {src}, i64 {idx}",
                              f"{key}.value = load i8, ptr {key}.in, align 1"])
                src = key + ".value"
            lines.extend([f"{key}.out = getelementptr i8, ptr {dst}, i64 {idx}",
                          f"store i8 {src}, ptr {key}.out, align 1",
                          f"{nxt} = add nuw i64 {idx}, 1",
                          f"{key}.more = icmp ult i64 {nxt}, {length}",
                          f"br i1 {key}.more, label %{loop}, label %{after}"])
            blocks.append((loop, list(map(extract.parse_one_insn, lines))))
            here, prefix = after, []
        if here != label:
            renamed[slot if label == "entry" and slot else "%" + label] = "%" + here
        blocks.append((here, prefix))
    if not renamed:
        return None
    for label, body in blocks:
        if label.startswith(stem):
            continue
        for i, ins in enumerate(body):
            if ins["op"] == "phi":
                body[i] = dict(ins, incoming=[(v, renamed.get(p, p)) for v, p in ins["incoming"]])
    return dict(fn, blocks=blocks)


def emit(fn):
    """Emit the function body and report whether its asm site list follows."""
    out = StringIO()
    extract.emit_lean_fn(out, fn)
    code, sep, _ = out.getvalue().partition("\ndef asmSites_")
    return code, bool(sep)


def declaration(fn):
    code, marker = emit(fn)
    if not marker:
        raise ValueError("missing emitted function boundary")
    return code + "\n"


def tiers(total, counts):
    if not 0 <= counts["closed"] <= counts["checked"] <= total:
        raise ValueError("inconsistent SSA counts")
    return dict(Extracted=total, LocallyCertified=counts["checked"],
                ConditionallyMachineVerified=counts["checked"], ClosedForProperty=counts["closed"])


@dataclass(frozen=True)
class Proposal:
    cuts: dict
    post: Span | None
    dependencies: tuple


def propose(fn, bindings, posts, *, selectors=True):
    """A result bound must cover every reachable return, including phi alternatives."""
    deps = {name: i for name, i in bindings.items() if posts.get(i) is not None}
    if deps:
        used = {ins["callee"] for _, _, ins in extract.instructions(fn)
                if ins["op"] == "call" and ins.get("result")}
        deps = {name: i for name, i in deps.items() if name in used}
    results = []
    cuts = infer(fn, {name: posts[i] for name, i in deps.items()}, results, selectors=selectors)
    # Lean cannot replay an operand which has no result.
    if cuts is None or extract.UNSUPPORTED in declaration(fn):
        return None
    post = None
    if results and None not in results:
        post = (WORD if any(s.hi is None for s in results) else
                Span(min(s.lo for s in results), max(s.hi for s in results)))
    return Proposal(cuts, post, tuple(sorted(deps.values())))


def inventory(files):
    units, functions, rows = {}, [], []
    for path in files:
        data = Path(path).read_bytes()
        units[str(path)] = sha256(data).hexdigest()
        text = data.decode()
        parsed = list(extract.iter_functions(text))
        returns_twice = re.search(r"\breturns_twice\b", text) is not None
        rows.extend(scc_summary.scan_functions(str(path), text, parsed, set(), {}))
        for fn in parsed:
            fn["file"] = str(path)
            fn["returns_twice"] = returns_twice
            del fn["body"], fn["header"]
        functions.extend(parsed)
    scc_summary.resolve(rows, {}, set())
    bindings, graph = scc_summary.result_bindings(rows)
    return units, functions, bindings, graph


def analyze(functions, bindings, graph):
    """Callee-first proposals. Start each recursive group at defined words.
    Drop any member whose returns cannot establish its own hypothesis and
    re-evaluate the other members without that result. Lean checks the final
    simultaneous post-fixpoint on the supplied bodies."""
    posts, plans, ranks = {}, {}, {}
    for rank, group in enumerate(scc_summary.tarjan(graph)):
        local = {}
        for i in group:
            ranks[i] = rank
            local[i] = propose(functions[i], {}, {}, selectors=False)
            posts[i] = WORD
        while True:
            removed = False
            for i in group:
                if posts[i] is None:
                    continue
                plan = local[i]
                if plan and graph[i] and plan.post in (None, WORD):
                    # A freeze can already return a defined word locally.
                    # Retain call dependencies only if they improve that fact.
                    refined = propose(functions[i], bindings[i], posts, selectors=False)
                    if plan.post is None or (refined and refined.post not in (None, WORD)):
                        plan = refined
                if not plan or plan.post is None:
                    posts[i] = None
                    removed = True
                plans[i] = plan
            if not removed:
                break
        for i in group:
            if posts[i] is not None:
                posts[i] = plans[i].post
    return posts, plans, ranks


def dispatch(i, functions, bindings, posts, plans):
    """Prefer a proof robust to every external reply. Otherwise include
    just the transitive definitions used for this invocation."""
    fn = functions[i]
    root = propose(fn, {}, {})
    if root:
        # No result summary is needed for the root. A shared parameter
        # invariant handles switches with many destinations in linear space.
        return compact(functions, {i: replace(root, post=None)})
    if not any(posts.get(j) is not None for j in bindings[i].values()):
        return None
    root = propose(fn, bindings[i], posts)
    if not root:
        return None
    # Recursive users of the root need the same return guarantee that
    # was used during the simultaneous check.
    selected = closure(i, replace(root, post=posts[i]), functions, bindings, plans)
    return compact(functions, selected) if selected else None


def closure(root, proposal, functions, bindings, plans):
    """The emitted effect interface has a flat namespace. Never conflate
    two translation-unit-local definitions in a transitive proof."""
    names, todo, selected = {}, [root], {}
    while todo:
        i = todo.pop()
        name = functions[i]["name"]
        if name in names:
            if names[name] != i:
                return None
            continue
        names[name] = i
        selected[i] = proposal if i == root else plans[i]
        todo.extend(selected[i].dependencies)
    for i in names.values():
        for name, j in bindings[i].items():
            if name in names and names[name] != j:
                return None
    return selected


def uniform(fn, plan, calls, selectors):
    """Try the same parameter invariant at every block, including dead ones.
    A missing phi snapshot yields no facts. A shared proof must establish
    the same result bound as the sparse proposal."""
    params = dict.fromkeys(fn["pnames"], WORD)
    values = []
    returns = int(extract.iw(fn["ret"])), values
    for _, body in fn["blocks"]:
        edges = transfer(body, None, fn.get("entry_slot"), params, calls,
                         check=selectors, returns=returns)
        if edges is None or any(not params.keys() <= env.keys() for _, env in edges):
            return False
    post = plan.post
    if post is None:
        return True
    return all(s and (post.hi is None or
                      (s.hi is not None and post.lo <= s.lo and s.hi <= post.hi))
               for s in values)


def compact(functions, proposals):
    result = {}
    for pos, (i, plan) in enumerate(proposals.items()):
        calls = {functions[j]["name"]: proposals[j].post for j in plan.dependencies}
        shared = uniform(functions[i], plan, calls, pos == 0)
        result[i] = replace(plan, cuts={}) if shared else plan
    return result


def table(index, functions, proposals, ranks):
    chunks, rows = [], []
    for pos, (i, plan) in enumerate(proposals.items()):
        fn = functions[i]
        ns = f"Cut{index}_{pos}"
        name = f"{ns}.fn_{extract.lean_symbol(fn['name'])}"
        post = f"some ({bound(plan.post)})" if plan.post else "none"
        chunks.append(f"namespace {ns}\n{declaration(fn)}end {ns}\n"
                      f"def {ns}.row : Reduced.Row := "
                      f"⟨{name}, {certificate(plan.cuts)}, {ranks[i]}, {post}, {str(pos == 0).lower()}⟩\n")
        rows.append(f"{ns}.row")
    return "".join(chunks), rows


def theorem(index, functions, proposals, ranks):
    declarations, rows = table(index, functions, proposals, ranks)
    return (declarations +
            f"theorem cert_{index} : Reduced.Certified {rows[0]}.fn [{', '.join(rows)}] :=\n"
            f"  Reduced.compose (by decide +kernel)\n")


def solve(files, shard_size, report_path, output):
    pending, rows = [], []
    stores = checked = 0

    def flush():
        nonlocal checked
        if not pending:
            return
        code = HEADER + "".join(pending)
        cache.run_lean(code, len(pending), cache.MEMORY_MIB)
        checked += len(pending)
        if output:
            directory = Path(output)
            directory.mkdir(parents=True, exist_ok=True)
            (directory / f"Cutpoints{checked}.lean").write_text(
                cache.AUDIT_IMPORT + code + cache.AUDIT.format(len(pending)))
        pending.clear()

    units, functions, bindings, graph = inventory(files)
    posts, plans, ranks = analyze(functions, bindings, graph)
    for i, fn in enumerate(functions):
        row = dict(file=fn["file"], name=fn["name"], status="no selector")
        rows.append(row)
        if not fn["returns_twice"] and (plan := store_plan(fn)):
            definition = declaration(fn)
            if not extract.has_extram(definition):
                ns = f"Store{i}"
                name = f"{ns}.fn_{extract.lean_symbol(fn['name'])}"
                code = f"namespace {ns}\n{definition}end {ns}\n" + store_theorem(len(pending), name, plan)
                pending.append(code)
                row["stores"] = dict(ssa_sha256=sha256(definition.encode()).hexdigest(),
                                     certificate_sha256=sha256(code.encode()).hexdigest(), residual=[])
                stores += 1
                if len(pending) == shard_size:
                    flush()
        if not any(ins["op"] in ("cbr", "switch") for _, _, ins in extract.instructions(fn)):
            continue
        selected = dispatch(i, functions, bindings, posts, plans)
        if not selected:
            row.update(status="inconclusive")
            continue
        code = theorem(len(pending), functions, selected, ranks)
        pending.append(code)
        row.update(status="closed", ssa_sha256=sha256(declaration(fn).encode()).hexdigest(),
                   certificate_sha256=sha256(code.encode()).hexdigest(), cuts=len(selected[i].cuts),
                   uses_summary=bool(selected[i].dependencies), dependencies=list(selected)[1:],
                   arbitrary_results=extract.has_extram(code) or "Callee.asm" in code or
                                     "Callee.indirect" in code)
        if len(pending) == shard_size:
            flush()
    flush()
    count = sum(r["status"] == "closed" for r in rows)
    tiers = dict(Extracted=len(rows), LocallyCertified=count,
                 ConditionallyMachineVerified=count, ClosedForProperty=count)
    report = dict(property="defined branch and switch selectors", unit="emitted SSA function",
                  theorem="Klean.Llvm.Reduced.compose", tiers=tiers, ir_sha256=units, functions=rows,
                  defined_stores=store_report(len(rows), stores))
    if report_path:
        Path(report_path).write_text(json.dumps(report, indent=1))
    print(json.dumps(tiers))
    return 0
