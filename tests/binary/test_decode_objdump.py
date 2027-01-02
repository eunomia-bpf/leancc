#!/usr/bin/env python3
"""Compare every accepted x86-64 decoding with `objdump`.

Build Solver first. A deterministic set of byte strings is decoded by
`Solver.Binary.decode` (through decode_lines.lean). Each accepted string must
match the disassembler in length, mnemonic and operands. Rejected strings are
not examined: this checks what proofs may rely on, not decoder coverage.
"""
from collections import Counter
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SLOT = 32
SAMPLES = 400_000
MASK = (1 << 64) - 1
BITS = {"b": 8, "w": 16, "d": 32, "q": 64}
PTR = {"b": "BYTE", "w": "WORD", "d": "DWORD", "q": "QWORD"}
LEGACY = "ax cx dx bx sp bp si di".split()
GPRS = ["r" + n for n in LEGACY] + [f"r{n}" for n in range(8, 16)]
CONDITIONS = "o no b ae e ne be a s ns p np l ge le g".split()


def register(index, size, high=False):
    if high:
        return "acdb"[index] + "h"
    if index >= 8:
        return f"r{index}" + {"b": "b", "w": "w", "d": "d", "q": ""}[size]
    name = LEGACY[index]
    if size == "b":
        return name[0] + "l" if index < 4 else name + "l"
    return {"w": "", "d": "e", "q": "r"}[size] + name


def samples():
    """Prefixes, REX, one- and two-byte opcodes, ModRM/SIB and trailing bytes."""
    rng = random.Random(1)
    prefixes = [[], [], [0x66], [0xf3], [0xf2], [0x64], [0x65], [0x2e], [0x67], [0xf0],
                [0x66, 0xf3], [0xf3, 0x66], [0x66, 0x66, 0x2e]]
    found = set()
    for _ in range(SAMPLES):
        code = list(rng.choice(prefixes))
        if rng.random() < 0.5:
            code.append(rng.randrange(0x40, 0x50))
        if rng.random() < 0.4:
            code.append(0x0f)
        code.append(rng.randrange(256))
        if rng.random() < 0.8:
            modrm = rng.randrange(256)
            code.append(modrm)
            mode, rm, base = modrm >> 6, modrm & 7, None
            if mode != 3 and rm == 4:
                base = rng.randrange(256)
                code.append(base)
                base &= 7
            width = 1 if mode == 1 else 4 if mode == 2 or (
                mode == 0 and (rm == 5 or base == 5)) else 0
            code += [rng.randrange(256) for _ in range(width)]
        code += [rng.randrange(256) for _ in range(rng.choice([0, 0, 0, 1, 1, 2, 4, 8]))]
        if len(code) <= 15:
            found.add(bytes(code).hex())
    return sorted(found)


# ---- The decoder's `repr` -------------------------------------------------

def parse_repr(text):
    """Parse a constructor application into nested lists and field dicts."""
    tokens = re.findall(r":=|[(){},]|[^\s(){},:]+(?:#\d+)?", text)
    pos = 0

    def term():
        nonlocal pos
        token = tokens[pos]
        pos += 1
        if token == "(":
            inner = application()
            pos += 1
            return inner
        if token == "{":
            fields = {}
            while tokens[pos] != "}":
                name = tokens[pos]
                pos += 2
                fields[name] = application()
                if tokens[pos] == ",":
                    pos += 1
            pos += 1
            return fields
        return token

    def application():
        items = [term()]
        while pos < len(tokens) and tokens[pos] not in (")", "}", ","):
            items.append(term())
        return items[0] if len(items) == 1 else items

    return application()


def tail(name):
    return name.rsplit(".", 1)[-1]


def gpr(value):
    return GPRS.index(tail(value))


def number(value):
    return int(value.split("#")[0], 0)


def effective(ea):
    """(segment, base, index, scale, displacement mod 2^64)."""
    optional = lambda v: None if v == "none" else v[1]
    base, index, seg = (optional(ea[k]) for k in ("base", "index", "seg"))
    base = "rip" if ea["ripRel"] == "true" else base and GPRS[gpr(base)]
    index = index and GPRS[gpr(index)]
    scale = int(tail(ea["scale"])[1:]) if index else 1
    return (seg and tail(seg), base, index, scale, number(ea["disp"]) & MASK)


def operand(value, size):
    kind = tail(value[0])
    if kind == "reg":
        return ("reg", register(gpr(value[1]), size, value[2] == "true"))
    if kind == "mem":
        return ("mem", PTR[size], effective(value[1]))
    return ("imm", number(value[1]) % (1 << BITS[size]))


def reg(value, size):
    return ("reg", register(gpr(value), size))


def xmm(value):
    return ("reg", "xmm" + tail(value)[1:])


def xmem(ea, width):
    return ("mem", width, effective(ea))


def expected(op, length):
    """The acceptable mnemonics and the operands in destination-first order."""
    if isinstance(op, str):
        op = [op]
    kind, args = tail(op[0]), op[1:]
    size = lambda v: tail(v)
    scalar = lambda s: "sd" if size(s) == "q" else "ss"
    packed = lambda d: "pd" if d == "true" else "ps"
    fp = lambda s: "QWORD" if size(s) == "q" else "DWORD"
    relative = lambda v: ("imm", (length + number(v)) & MASK)
    if kind in ("endbr64", "hlt", "ret", "leave", "trap"):
        return {"trap": "syscall"}.get(kind, kind), []
    if kind in ("flagop", "cext"):
        return tail(args[0]), []
    if kind == "bin":
        z = size(args[1])
        return tail(args[0]), [operand(args[2], z), operand(args[3], z)]
    if kind == "mov":
        z = size(args[0])
        names = ("mov", "movabs")
        return names, [operand(args[1], z), operand(args[2], z)]
    if kind == "un":
        return tail(args[0]), [operand(args[2], size(args[1]))]
    if kind in ("shift", "rot"):
        z, count = size(args[1]), args[3]
        if tail(count if isinstance(count, str) else count[0]) == "cl":
            by = ("reg", "cl")
        else:
            by = ("imm", number(count[1]))
        return tail(args[0]), [operand(args[2], z), by]
    if kind == "lea":
        z = size(args[0])
        # objdump prints no width for the operand of `lea`.
        return "lea", [reg(args[1], z), ("mem", None, effective(args[2]))]
    if kind == "movx":
        signed, dst, src = size(args[0]) == "sign", size(args[1]), size(args[2])
        name = "movsxd" if src == "d" else "movsx" if signed else "movzx"
        return name, [reg(args[3], dst), operand(args[4], src)]
    if kind == "cmov":
        z = size(args[1])
        return "cmov" + tail(args[0]), [reg(args[2], z), operand(args[3], z)]
    if kind == "setcc":
        return "set" + tail(args[0]), [operand(args[1], "b")]
    if kind == "imulr":
        z = size(args[0])
        extra = [] if args[3] == "none" else [("imm", number(args[3][1]) % (1 << BITS[z]))]
        return "imul", [reg(args[1], z), operand(args[2], z), *extra]
    if kind == "bit":
        z = size(args[1])
        return tail(args[0]), [operand(args[2], z), operand(args[3], z)
                               if tail(args[3][0]) == "reg" else ("imm", number(args[3][1]) & 0xff)]
    if kind == "bitcnt":
        z = size(args[1])
        return tail(args[0]), [reg(args[2], z), operand(args[3], z)]
    if kind == "bswap":
        return "bswap", [reg(args[1], size(args[0]))]
    if kind in ("push", "pop"):
        return kind, [operand(args[1], size(args[0]))]
    if kind in ("call", "jmp"):
        if tail(args[0][0]) == "rel":
            return kind, [relative(args[0][1])]
        return kind, [operand(args[0][1], "q")]
    if kind == "jcc":
        return "j" + tail(args[0]), [relative(args[1])]
    if kind == "loop":
        # objdump spells loopz as loope and loopnz as loopne. The third
        # element is the `67` address-size selection (ECX vs RCX counter).
        return {"loop": "loop", "loope": "loope", "loopne": "loopne"}[tail(args[0])], [relative(args[2])], args[1] == "true"
    if kind == "jcxz":
        # The mnemonic itself carries the `67` selection; objdump prints
        # no `addr32` prefix for JCXZ.
        return "jecxz" if args[0] == "true" else "jrcxz", [relative(args[1])]
    if kind == "cmpxchg":
        # Destination (r/m) first, source register second; `lock` is a
        # prefix, not an operand.
        z = size(args[0])
        return "cmpxchg", [operand(args[1], z), reg(args[2], z)]
    if kind == "nop":
        if args[0] == "none":
            # `90` prints as `nop` and `66 90` as `xchg ax,ax`; the
            # expected pair records the byte length so only that alias
            # may use the exchange spelling.
            return ("nop", "xchg"), ("nop_alias", length)
        return "nop", None
    if kind == "xchg":
        return "xchg", [operand(args[1], size(args[0])), operand(args[2], size(args[0]))]
    if kind == "xadd":
        return "xadd", [operand(args[1], size(args[0])), reg(args[2], size(args[0]))]
    if kind in ("strop", "repstrop"):
        name, z = tail(args[-2]), size(args[-1])
        return name, [("string", PTR[z], kind == "repstrop")]
    if kind == "vmovg":
        load, z = args[0] == "true", size(args[1])
        pair = [xmm(args[2]), reg(args[3], z)]
        return "movq" if z == "q" else "movd", pair if load else pair[::-1]
    if kind == "vmovgld":
        z = size(args[0])
        return "movq" if z == "q" else "movd", [xmm(args[1]), xmem(args[2], PTR[z])]
    if kind == "vmovgst":
        z = size(args[0])
        return "movq" if z == "q" else "movd", [xmem(args[1], PTR[z]), xmm(args[2])]
    if kind == "vmovq":
        return "movq", [xmm(args[0]), xmm(args[1])]
    if kind == "vmovs":
        return "mov" + scalar(args[0]), [xmm(args[1]), xmm(args[2])]
    if kind == "vmovsld":
        return "mov" + scalar(args[0]), [xmm(args[1]), xmem(args[2], fp(args[0]))]
    if kind == "vmovsst":
        return "mov" + scalar(args[0]), [xmem(args[1], fp(args[0])), xmm(args[2])]
    if kind in ("vmov", "vload", "vstore"):
        k = tail(args[0])
        name = ("movdq" + k[-1]) if k in ("dqa", "dqu") else "mov" + k
        if kind == "vmov":
            return name, [xmm(args[1]), xmm(args[2])]
        if kind == "vload":
            return name, [xmm(args[1]), xmem(args[2], "XMMWORD")]
        return name, [xmem(args[1], "XMMWORD"), xmm(args[2])]
    if kind in ("varith", "varithm"):
        name = tail(args[0]) + scalar(args[1])
        src = xmm(args[3]) if kind == "varith" else xmem(args[3], fp(args[1]))
        return name, [xmm(args[2]), src]
    if kind in ("vparith", "vparithm"):
        name = tail(args[0]) + packed(args[1])
        src = xmm(args[3]) if kind == "vparith" else xmem(args[3], "XMMWORD")
        return name, [xmm(args[2]), src]
    if kind in ("vbin", "vbinm"):
        k = tail(args[0])
        name = "p" + k if k in ("and", "andn", "or", "xor") else k
        src = xmm(args[2]) if kind == "vbin" else xmem(args[2], "XMMWORD")
        return name, [xmm(args[1]), src]
    if kind in ("vsqrt", "vsqrtm", "vminmax", "vminmaxm"):
        if kind.startswith("vminmax"):
            name, args = ("max" if args[0] == "true" else "min"), args[1:]
        else:
            name = "sqrt"
        src = xmem(args[2], fp(args[0])) if kind.endswith("m") else xmm(args[2])
        return name + scalar(args[0]), [xmm(args[1]), src]
    if kind in ("vcomis", "vcomism"):
        name = ("comi" if args[0] == "true" else "ucomi") + scalar(args[1])
        src = xmm(args[3]) if kind == "vcomis" else xmem(args[3], fp(args[1]))
        return name, [xmm(args[2]), src]
    if kind in ("vcvtsi2", "vcvtsi2m"):
        name = "cvtsi2" + ("sd" if args[0] == "true" else "ss")
        z = "q" if args[1] == "true" else "d"
        src = reg(args[3], z) if kind == "vcvtsi2" else xmem(args[3], PTR[z])
        return name, [xmm(args[2]), src]
    if kind in ("vcvtt2si", "vcvtt2sim", "vcvt2si", "vcvt2sim"):
        double = args[0] == "true"
        name = ("cvtt" if "cvtt" in kind else "cvt") + ("sd" if double else "ss") + "2si"
        src = (xmem(args[3], "QWORD" if double else "DWORD") if kind.endswith("m")
               else xmm(args[3]))
        return name, [reg(args[2], "q" if args[1] == "true" else "d"), src]
    if kind.startswith("vcvtsd2ss") or kind.startswith("vcvtss2sd"):
        name = kind.removesuffix("m")[1:]
        src = (xmem(args[1], "QWORD" if "sd2ss" in name else "DWORD") if kind.endswith("m")
               else xmm(args[1]))
        return name, [xmm(args[0]), src]
    raise ValueError(f"no expectation for decoded operation {kind}")


# ---- objdump ----------------------------------------------------------------

IGNORED_PREFIX = re.compile(r"(?:rex(?:\.[WRXB]+)?|data16|addr32|cs|ds|es|ss|fs|gs|rep|repz|lock)$")


def objdump_operand(text, end):
    match = re.fullmatch(r"(?:(\w+) PTR )?(?:([c-g]s):)?\[(.*)\]", text)
    absolute = re.fullmatch(r"(?:(\w+) PTR )?([c-g]s):(0x[0-9a-f]+)", text)
    if absolute:
        width, seg, disp = absolute.groups()
        return ("mem", width, (seg if seg in ("fs", "gs") else None, None, None, 1,
                               int(disp, 16) & MASK))
    if match:
        width, seg, inside = match.groups()
        base = index = None
        scale, disp = 1, 0
        for sign, part in re.findall(r"([+-]?)([^+-]+)", inside):
            if part.startswith("0x"):
                disp = int(part, 16) * (-1 if sign == "-" else 1)
            elif "*" in part:
                name, factor = part.split("*")
                if name != "riz":
                    index, scale = name, int(factor)
            elif base is None:
                base = part
            else:
                index = part
        return ("mem", width, (seg if seg in ("fs", "gs") else None, base, index, scale,
                               disp & MASK))
    # The implicit count of a one-bit shift is printed in decimal.
    if re.fullmatch(r"0x[0-9a-f]+|1", text):
        return ("imm", int(text, 0))
    return ("reg", text)


def disassemble(codes):
    objdump = shutil.which("objdump")
    if not objdump:
        sys.exit("objdump is required")
    with tempfile.NamedTemporaryFile(suffix=".bin") as image:
        for code in codes:
            image.write(code + b"\x90" * (SLOT - len(code)))
        image.flush()
        out = subprocess.run([objdump, "-D", "-z", "-b", "binary", "-mi386:x86-64", "-Mintel",
                              "--insn-width=16", image.name], check=True,
                             capture_output=True, text=True).stdout
    found = {}
    for line in out.splitlines():
        match = re.match(r"\s*([0-9a-f]+):\t([0-9a-f ]+?)\s*\t(.*)", line)
        if match and int(match[1], 16) % SLOT == 0:
            found[int(match[1], 16) // SLOT] = (len(match[2].split()), match[3])
    return [found.get(i, (0, "(missing)")) for i in range(len(codes))]


def mismatch(code, length, op, slot, shown):
    """Describe how a decoding differs from objdump's line at `slot`, or None."""
    result = expected(op, length)
    names, wanted = result[0], result[1]
    addr32 = result[2] if len(result) > 2 else None
    names = (names,) if isinstance(names, str) else names
    shown_length, text = shown
    if length != len(code) or shown_length != length:
        return f"length {length}, objdump {shown_length}: {text}"
    words = text.split("#")[0].split()
    prefixes = []
    while words and IGNORED_PREFIX.match(words[0]):
        prefixes.append(words.pop(0))
    if not words or words[0] not in names:
        return f"mnemonic {names}: {text}"
    if wanted and wanted[0] == "nop_alias":
        # `90` prints as `nop`; only the two-byte `66 90` alias is
        # printed as an exchange, and only the identity `xchg ax,ax`.
        ok = (length == 1 and words == ["nop"]) or (length == 2 and words == ["xchg", "ax,ax"])
        return None if ok else f"nop alias {wanted}: {text}"
    if wanted is None:
        return None
    if addr32 is not None and ("addr32" in prefixes) != addr32:
        return f"addr32 prefix {addr32}, objdump prefixes {prefixes}: {text}"
    # A memory destination decoded with `lock := true` must be shown with
    # the lock prefix, and a lock-free form must not be.
    locked = any(isinstance(a, list) and tail(a[0]) == "mem" and a[1].get("lock") == "true"
                 for a in op[1:] if isinstance(a, list))
    if locked != ("lock" in prefixes):
        return f"lock prefix {locked}, objdump prefixes {prefixes}: {text}"
    operands = " ".join(words[1:])
    if wanted and wanted[0][0] == "string":
        _, width, repeated = wanted[0]
        ok = f"{width} PTR" in operands and repeated == bool({"rep", "repz"} & set(prefixes))
        return None if ok else f"string operation {wanted}: {text}"
    got = [objdump_operand(part, slot) for part in operands.split(",")] if operands else []
    # Branch targets are absolute addresses in the scanned image.
    if names[0] == "call" or names[0].startswith("j") or names[0] in ("loop", "loope", "loopne"):
        got = [("imm", (v[1] - slot) & MASK) if v[0] == "imm" else v for v in got]
    if len(got) != len(wanted):
        return f"operands {wanted}: {text}"
    for want, have in zip(wanted, got):
        if want != have:
            return f"operand {want}, objdump {have}: {text}"
    return None


def decode(strings):
    result = subprocess.run(["lake", "env", "lean", "--run", "tests/binary/decode_lines.lean"],
                            cwd=ROOT, input="".join(s + "\n" for s in strings),
                            check=True, capture_output=True, text=True)
    rows = []
    for line in result.stdout.splitlines():
        code, length, op = line.split("\t")
        rows.append((bytes.fromhex(code), int(length), parse_repr(op)))
    return rows


def main():
    # One fixed form per operation class that random bytes rarely reach.
    fixed = ["0f05", "f30f1efa", "98", "4898", "99", "4899", "f4", "c3", "fc", "fd",
             "d1e0", "48d3e8", "c1f805", "48c1c007", "f348a5", "aa",
             "e0fe", "e1fe", "e2fe", "67e3fe", "e3fe",
             "0fb1c3", "480fb1c3", "0fb10b", "0fb103",
             "87c3", "0fc103",
             "f00103", "f00fb103", "f0ff8303000000", "ff8303000000",
             "67e0fe", "67e1fe", "6690"]
    rows = decode(fixed + samples())
    missing = set(fixed) - {code.hex() for code, _, _ in rows}
    if missing:
        sys.exit(f"fixed forms rejected: {sorted(missing)}")
    shown = disassemble([code for code, _, _ in rows])
    failures, classes = [], Counter()
    for i, (row, line) in enumerate(zip(rows, shown)):
        classes[tail(row[2] if isinstance(row[2], str) else row[2][0])] += 1
        if problem := mismatch(*row, i * SLOT, line):
            failures.append(f"{row[0].hex()}: {problem}")

    # The comparison must notice a changed operand, width, length or mnemonic.
    probes = decode(["4889d8", "8b4510", "7405"])
    lines = disassemble([code for code, _, _ in probes])
    for (code, length, op), slot, wrong in zip(
            probes, (0, SLOT, 2 * SLOT),
            (["mov rax,rcx", "mov eax,DWORD PTR [rbp+0x11]", "je 0x48"])):
        if mismatch(code, length, op, slot, lines[slot // SLOT]) is not None:
            sys.exit(f"probe {code.hex()} does not match: {lines[slot // SLOT]}")
        for altered in ((length, wrong), (length + 1, lines[slot // SLOT][1]),
                        (length, "nop")):
            if mismatch(code, length, op, slot, altered) is None:
                sys.exit(f"probe {code.hex()} accepted {altered}")

    # Prefix bits the decoder retains must show up in objdump's line too:
    # `lock` on a memory destination and the `67` address-size selection
    # for LOOP/JCXZ. Genuine lines match; flipping only the flag fails.
    prefix_probes = decode(["f00103", "0103", "f00fb103", "0fb103",
                            "67e2fe", "e2fe", "67e3fe", "e3fe"])
    prefix_lines = disassemble([code for code, _, _ in prefix_probes])
    for (code, length, op), slot, line in zip(
            prefix_probes, (i * SLOT for i in range(len(prefix_probes))), prefix_lines):
        if mismatch(code, length, op, slot, line) is not None:
            sys.exit(f"prefix probe {code.hex()} does not match: {line}")
        text = line[1]
        kind = tail(op if isinstance(op, str) else op[0])
        if kind == "loop":
            altered = text.removeprefix("addr32 ") if text.startswith("addr32 ") else "addr32 " + text
        elif kind == "jcxz":
            altered = text.replace("jecxz", "jrcxz", 1) if text.startswith("jecxz") else text.replace("jrcxz", "jecxz", 1)
        else:
            altered = text.removeprefix("lock ") if text.startswith("lock ") else "lock " + text
        if mismatch(code, length, op, slot, (length, altered)) is None:
            sys.exit(f"prefix probe {code.hex()} accepted {altered}")

    # `nop none` is spelled by objdump as `xchg ax,ax` only for the `66 90`
    # alias; other exchanges decode as `xchg` and must not pass as `nop`.
    nop_probes = decode(["90", "6690"])
    nop_lines = disassemble([code for code, _, _ in nop_probes])
    for (code, length, op), slot, line in zip(nop_probes, (0, SLOT), nop_lines):
        if mismatch(code, length, op, slot, line) is not None:
            sys.exit(f"nop probe {code.hex()} does not match: {line}")
    for code, length, op, slot, wrong in (
            (nop_probes[0][0], nop_probes[0][1], nop_probes[0][2], 0, "xchg ebx,eax"),
            (nop_probes[1][0], nop_probes[1][1], nop_probes[1][2], SLOT, "nop")):
        if mismatch(code, length, op, slot, (length, wrong)) is None:
            sys.exit(f"nop probe {code.hex()} accepted {wrong}")
    for code, length, op in decode(["87c3", "8703"]):
        if mismatch(code, length, op, 0, (length, "nop")) is None:
            sys.exit(f"xchg {code.hex()} accepted as nop")

    for line in failures[:40]:
        print(line)
    print(f"{len(rows)} accepted decodings in {len(classes)} operation classes, "
          f"{len(failures)} disagree with objdump")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
