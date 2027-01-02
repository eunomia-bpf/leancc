#!/usr/bin/env python3
"""Generic compilation-database to LLVM IR SSA extractor for klean.

Reads a build directory's `compile_commands.json` (no
hardcoded target paths or configuration lists), re-emits each translation unit as textual
LLVM IR (`-S -emit-llvm`) into an ephemeral work directory, parses all defined
functions into a structured SSA form matching `Klean/Llvm/Syntax.lean`, and
reports extraction coverage, per-function AST hashes, call graph,
inline-asm and atomic counts. The JSON `calls` list identifies each non-assembly
call by source, caller, block and instruction index. An indirect call has a
null callee, its LLVM operand and an optional list of !callees symbols.
The JSON `gep_fields` list records resolved
struct member paths with bit offsets relative to the struct. Byte offsets
through anonymous structures use the promoted C member name. Constant array
subscripts stay on the member, e.g. ["table[1][2]", "value"]. A "dbg_load"
path uses the declared pointee type of a loaded pointer. Its offset is
relative to that pointee. A "dbg_frame" path disambiguates conflicting
types by the GEP's inline instance. These are debug annotations only and do not
affect execution or function hashes.

Usage:
  python3 extractor/llvm/extract.py --build-dir /path/to/build \
      [--work-dir DIR] [--jobs N] [--emit-lean OUT.lean] [--json OUT.json] [--asm-jsonl SITES.jsonl]

--layout-jsonl streams module-local LLVM type bodies and DWARF types, member
offsets and storage sizes in bits. Missing debug sizes remain unspecified.
--asm-jsonl streams one EnvSpec.Asm.Site per line with source and function.
The same sites accompany each function in --emit-lean output. Kinds describe
instruction syntax only. Unknown templates still require explicit contracts.
--pack reads the [asm_globals] bindings from a TOML resource pack. Without
a binding, a GS-relative counter access has no inferred resource role.

JSON function_hashes keys use percent-encoded LLVM symbol spelling, an @,
then the exact compilation database file (split at the first @). These are
coverage fingerprints only. With multiple IR inputs, --emit-lean groups
fn_ and asmSites_ declarations by source under Unit_<UTF-8 hex of file>.
Single inputs keep the flat namespace. See lean_symbol for escaped suffixes.

Commands in the compilation database are trusted. By default each invocation
refreshes the selected IR, including when the work directory already exists.
Use --ccache-dir DIR for optional local preprocessor-mode reuse with Clang,
--emit-only to feed downstream checks without parsing twice, or --ir-only
to explicitly trust a previously emitted snapshot without running a compiler.
Use a dedicated work directory. Only use a snapshot after a successful run.
Select downstream inputs from the same database, since files outside the
selection (including after --limit) are left alone. Expand compiler response
files before replay. Omit --ccache-dir when exact debug data depends on
inputs invisible to the preprocessor, such as comments in checksummed files.
Standalone assembly sources (.S and .s) do not produce LLVM modules.

Target conventions are supplied exclusively by declarative packs.
"""
import argparse
import concurrent.futures
import contextlib
import hashlib
import json
import os
import re
import shlex
import subprocess
import sys
import tempfile
import time
from collections import Counter
from urllib.parse import quote

from pack import read_pack

# ---------------------------------------------------------------- re-emission


def ir_command(cmd_str, out_ll):
    toks = shlex.split(cmd_str) if isinstance(cmd_str, str) else cmd_str
    if not toks:
        raise ValueError("missing compile command")
    for t in toks:
        if t.startswith(("-Wp,-MD,", "-Wp,-MMD,")) and t.count(",") != 2:
            raise ValueError("separate dependency output from other -Wp options")
    out = []
    i = 0
    has_emit = False
    while i < len(toks):
        t = toks[i]
        # Compilation databases often direct dependency files back into the
        # original build. IR replay needs only the requested textual output.
        if t in ("-MD", "-MMD", "-MP", "-MG") or t.startswith(("-Wp,-MD,", "-Wp,-MMD,")):
            i += 1
            continue
        if t in ("-MF", "-MT", "-MQ", "-MJ"):
            i += 2
            continue
        if t.startswith(("-MF", "-MT", "-MQ", "-MJ")):
            i += 1
            continue
        if t == "-c":
            out += ["-S", "-emit-llvm"]
            has_emit = True
            i += 1
            continue
        if t == "--":
            break
        if t.startswith("@"):
            raise ValueError("expand response files before replay")
        if t in ("-S", "-emit-llvm", "-save-temps") or t.startswith("-save-temps="):
            i += 1
            continue
        if t in ("-o", "--output", "-serialize-diagnostics", "--serialize-diagnostics"):
            i += 2
            continue
        out.append(t)
        i += 1
    if not has_emit:
        out += ["-S", "-emit-llvm"]
    # Clang uses the last output option, including for joined -oFILE.
    return out + ["-o", out_ll] + toks[i:]


def emit_ll(cmd_str, build_dir, out_ll, ccache_dir=None):
    """Publish a single complete Clang module, never a partial compiler output."""
    out_ll = os.path.abspath(out_ll)
    try:
        with tempfile.TemporaryDirectory(dir=os.path.dirname(out_ll)) as stage:
            tmp = os.path.join(stage, "unit.ll")
            cmd = ir_command(cmd_str, tmp)
            env = None
            if ccache_dir:
                # Re-run preprocessing even on hits, including include search
                # and __has_include. Do not inherit remote stores or sloppiness.
                env = {k: v for k, v in os.environ.items() if not k.startswith("CCACHE_")}
                env.update(CCACHE_DIR=os.path.abspath(ccache_dir), CCACHE_CONFIGPATH=os.devnull,
                           CCACHE_NODIRECT="1", CCACHE_COMPILERCHECK="content")
                if os.path.basename(cmd[0]) != "ccache":
                    cmd.insert(0, "ccache")
            r = subprocess.run(cmd, cwd=build_dir, env=env, capture_output=True,
                               text=True, errors="replace")
            if r.returncode:
                return r.returncode, r.stderr[:400]
            if not os.path.isfile(tmp) or not os.path.getsize(tmp):
                return 1, "no LLVM IR produced"
            with open(tmp, "rb") as module:
                if not module.read(32).startswith((b"; ModuleID =", b"source_filename =")):
                    return 1, "expected Clang textual LLVM IR"
            os.replace(tmp, out_ll)
    except (OSError, ValueError) as exc:
        return 1, str(exc)
    return 0, ""


def ll_path(work, e):
    f = e["file"]
    rel = f.lstrip("/").replace("/", "_")
    return os.path.join(work, rel + ".ll")


# ---------------------------------------------------------------- IR parsing

TYPES_TAG = re.compile(r"^(i[0-9]+|ptr|void|float|double|half|x86_fp80|fp128|label)$")


def split_top(s, sep=","):
    """Split on `sep` at nesting depth 0 of (), [], {}, <>."""
    parts, cur = [], []
    d = 0
    for c in (re.findall(rf'{QUOTED}|.', s) if '"' in s else s):
        if c in "([{<":
            d += 1
        elif c in ")]}>":
            d -= 1
        if c == sep and d == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(c)
    parts.append("".join(cur))
    return parts


QUOTED = r'"(?:[^"\\]|\\.)*"'
SYMBOL = rf'(?:{QUOTED}|[A-Za-z0-9_.$-]+)'
# Quoted strings are consumed whole: an `@` inside one cannot start a name.
GLOBAL_REF = re.compile(rf'(@{SYMBOL})|{QUOTED}')


def global_name(symbol):
    """The identity of a printed name without its sigil. LLVM spells one object
    as g or "g", with hex byte escapes inside quotes."""
    if not symbol.startswith('"'):
        return symbol
    raw = re.sub(rb"\\(\\|[0-9A-Fa-f]{2})",
                 lambda m: b"\\" if m[1] == b"\\" else bytes([int(m[1], 16)]),
                 symbol[1:-1].encode())
    return raw.decode(errors="surrogateescape")


def symbol_identity(symbol):
    """A hashable key for a printed name without its sigil: (numbered, name).
    An unquoted number is a slot of its own module, unlike the name "0"."""
    return symbol.isdigit(), global_name(symbol)


def global_references(line):
    """Match every global operand of one line, with its complete name."""
    return (m for m in GLOBAL_REF.finditer(line) if m[1])
META = re.compile(rf'({QUOTED})|,\s*![A-Za-z0-9_.]+ ![0-9]+|\s#[0-9]+\b')


def strip_meta(s):
    """Remove metadata and attribute groups only outside quoted strings."""
    return META.sub(lambda m: m.group(1) or "", s).strip()


ATTACHMENT = re.compile(rf'{QUOTED}|(?:^|,)\s*!([-A-Za-z0-9_.$\\]+)(?=\s*!)')
# These record provenance only. Any other attachment may constrain execution.
DIAGNOSTIC = frozenset(("dbg", "DIAssignID", "annotation", "nosanitize"))


def semantic_attachments(s):
    """Name the attachments that `strip_meta` would otherwise lose."""
    return [m[1] for m in ATTACHMENT.finditer(s) if m[1] and m[1] not in DIAGNOSTIC]


def read_ty(s, i):
    """Read a type at position i; returns (ty string, new i)."""
    n = len(s)
    while i < n and s[i] == " ":
        i += 1
    if i >= n:
        return "", i
    if s[i] == "{":
        d = 0
        j = i
        while j < n:
            if s[j] == "{":
                d += 1
            elif s[j] == "}":
                d -= 1
                if d == 0:
                    return s[i:j + 1].strip(), j + 1
            j += 1
        return s[i:], n
    if s[i] == "[":
        d = 0
        j = i
        while j < n:
            if s[j] == "[":
                d += 1
            elif s[j] == "]":
                d -= 1
                if d == 0:
                    return s[i:j + 1].strip(), j + 1
            j += 1
        return s[i:], n
    if s[i] == "<":
        d = 0
        j = i
        while j < n:
            if s[j] == "<":
                d += 1
            elif s[j] == ">":
                d -= 1
                if d == 0:
                    return s[i:j + 1].strip(), j + 1
            j += 1
        return s[i:], n
    m = re.match(rf"%{SYMBOL}|ptr addrspace\(\d+\)", s[i:])
    if m:
        return m.group(0), i + m.end()
    m = re.match(r"[A-Za-z0-9_]+", s[i:])
    if m:
        return m.group(0), i + m.end()
    return s[i], i + 1


SKIP_PARAM_ATTRS = {
    "noundef", "nonnull", "nofree", "nosync", "nomerge", "signext", "zeroext",
    "inreg", "byval", "byref", "sret", "align", "dereferenceable", "range",
    "captures", "nocapture", "readonly", "readnone", "writeonly", "returned",
    "immarg", "swiftself", "swifterror", "nest", "elementtype", "noalias",
    "inalloca", "preallocated", "alignstack", "allocalign", "allocptr",
    "noundef", "dead_on_unwind", "writable", "nofpclass", "initializes",
}


def strip_attrs(p):
    """Drop leading parameter attributes from an operand piece."""
    out = p.strip()
    while True:
        m = re.match(r"^([a-z_]+)\b\s*(?:[0-9]+)?\s*", out)
        if m and (m.group(1) in SKIP_PARAM_ATTRS or m.group(1).startswith("range")):
            end = m.end()
            # Attributes may contain a list of ranges. Stopping at the first
            # closing parenthesis loses the SSA name and shifts the entry slot.
            if out.startswith("(", end):
                close = closing_paren(out, end + 1)
                if close is None:
                    break
                end = close + 1
            out = out[end:].lstrip()
            continue
        break
    return out


# Result attributes whose violation is poison or undefined behaviour and which
# the scalar model does not check. `noundef` is absent: a checked return is a
# defined word.
RESULT_PROMISE = re.compile(
    r"(?<![%@!.$\w-])(nonnull|noalias|align\s*\(?\s*\d+\s*\)?|"
    r"dereferenceable(?:_or_null)?\s*\(\s*\d+\s*\)|"
    r"(?:range|nofpclass)\s*\([^)]*\))(?![\w.$-])")


def result_promises(prefix):
    """Read the result promises written before a callee or function name."""
    return RESULT_PROMISE.findall(re.sub(QUOTED, '""', prefix))


def declared_promises(text):
    """A declaration's result promises apply to the calls which name it."""
    promises = {}
    for m in re.finditer(rf'^[ \t]*declare\b([^@\n]*)@({SYMBOL})\s*\(', text, re.M):
        if (found := result_promises(m[1])) and not m[2].startswith("llvm."):
            promises[m[2]] = found
    return promises


# LLVM writes `0x...` only for floating point; integer hex is `u0x` or `s0x`.
FP_LITERAL = r"(?:f?0x[KLMHR]?[0-9A-Fa-f]+|-?[0-9]+\.[0-9]*(?:e[+-]?[0-9]+)?)"


def read_val(s, i):
    """Read a (possibly typed) operand starting at i. Returns (val, i)."""
    n = len(s)
    while i < n and s[i] == " ":
        i += 1
    # skip parameter attributes and type
    while i < n:
        m = re.match(r"([a-z_]+)\b", s[i:])
        if m and m.group(1) in SKIP_PARAM_ATTRS:
            i += m.end()
            # align 8 / dereferenceable(8) / range(...) may take args
            m2 = re.match(r"\s*(\([^)]*\)|[0-9]+)", s[i:])
            if m2 and m.group(1) in ("align", "dereferenceable", "range", "allocptr", "nofpclass"):
                i += m2.end()
            while i < n and s[i] == " ":
                i += 1
            continue
        break
    # type (optional: a bare operand %x, @g or constant has none)
    while i < n and s[i] == " ":
        i += 1
    rest = s[i:]
    looks_type = (
        rest[:1] in ("{", "[", "<")
        or re.match(r"^(i[0-9]+|ptr|void|float|double|half|x86_fp80|fp128|label)\b", rest) is not None
        or (re.match(r"^(%struct\.|%union\.|%class\.|%anon|%\d+)\s+\S", rest) is not None)
    )
    if looks_type:
        ty, i = read_ty(s, i)
        while i < n and s[i] == " ":
            i += 1
        while True:
            m = re.match(r"^([a-z_]+)\b(?:\([^)]*\))?\s*", s[i:])
            if m and m.group(1) in SKIP_PARAM_ATTRS:
                i += m.end()
                if m[1] == "align" and (alignment := re.match(r"\d+\s*", s[i:])):
                    i += alignment.end()
                continue
            break
    m = re.match(rf"%{SYMBOL}", s[i:])
    if m:
        return ("%" + m.group(0)[1:], "reg"), i + m.end()
    m = re.match(r"@[A-Za-z0-9_.$-]+", s[i:])
    if m:
        return (m.group(0), "glob"), i + m.end()
    # Before integers: both FP spellings start with an integer.
    m = re.match(FP_LITERAL, s[i:])
    if m:
        return (m.group(0), "float"), i + m.end()
    m = re.match(r"-?[0-9]+", s[i:])
    if m:
        return (m.group(0), "int"), i + m.end()
    for kw in ("null", "undef", "poison", "true", "false", "zeroinitializer"):
        if s.startswith(kw, i):
            return (kw, kw), i + len(kw)
    m = re.match(r"<\{[^}]*\}>", s[i:])
    if m:
        return (m.group(0), "agg"), i + m.end()
    return (s[i:].split(",")[0].split(")")[0].strip(), "raw"), i


INLINE_ASM = re.compile(
    rf'(?<!\S)asm\s+((?:(?:sideeffect|alignstack|inteldialect|unwind)\s+)*)'
    rf'({QUOTED})\s*,\s*({QUOTED})\s*\(')
TRIPLE = re.compile(r'^target triple\s*=\s*"([^"]+)"', re.M)


def asm_text(site):
    """Decode LLVM byte escapes without changing the original contract key."""
    return re.sub(r'\\(\\|[0-9a-fA-F]{2})',
                  lambda m: "\\" if m[1] == "\\" else chr(int(m[1], 16)), site["text"])


def asm_global_rules(table):
    """Map exact printed LLVM global names (without @) to counter roles."""
    if not isinstance(table, dict) or not table:
        raise ValueError("expected a nonempty [asm_globals] table")
    rules = {}
    for name, role in table.items():
        if not re.fullmatch(SYMBOL, name) or role != "preempt":
            raise ValueError(f"invalid asm_globals binding: {name} = {role!r}")
        rules["asm_globals", name] = role
    return rules


def asm_selector(site):
    """Return a syntax selector independent of the currently loaded pack."""
    fallback = ("asm", site["kind"])
    if (site["kind"] != "unknown" or site["triple"].partition("-")[0] != "x86_64"
            or "inteldialect" in site["flags"]):
        return fallback
    text = asm_text(site).strip().lower().rstrip(";").strip()
    if "%gs:" not in text:
        return fallback
    # Template slots count register outputs and labels. LLVM call arguments
    # skip those slots, but do include indirect outputs such as =*m.
    inputs = iter(site["operands"])
    for i, constraint in enumerate(site["constraints"].split(",")):
        if constraint.startswith(("~", "!")) or (
                constraint.startswith("=") and "*" not in constraint):
            continue
        operand = next(inputs, "")
        if "*" not in constraint or not (symbol := re.search(rf" @({SYMBOL})$", operand)):
            continue
        mem = rf"%gs:\${i}"
        if m := re.fullmatch(rf"(inc|dec)[lq]\s+{mem}", text):
            op = m[1]
        elif m := re.fullmatch(rf"(add|sub|xadd|cmpxchg|and|or)[lq]\s+[^,;\n]+,\s*{mem}", text):
            op = m[1]
        elif re.fullmatch(rf"mov[lq]\s+{mem},\s*\$\d+", text):
            op = "read"
        else:
            continue
        return ("asm_globals", symbol[1], op)
    return fallback


def selected_kind(selector, rules):
    """Only a declared counter can specialize a GS-relative operation."""
    if selector[0] == "asm":
        return selector[1]
    role = rules.get(selector[:2])
    return role + selector[2].capitalize() if role else "unknown"


def asm_kind(site):
    """Decode single-instruction templates in the module's target dialect."""
    arch = site["triple"].partition("-")[0]
    if (not site["text"].strip() and "memory" in site["clobbers"]
            and "sideeffect" in site["flags"]):
        return "emptyMemoryClobber"
    text = asm_text(site).strip().lower().rstrip(";").strip()
    if arch == "x86_64":
        simple = {"cli": "x86Cli", "sti": "x86Sti", "mfence": "x86Mfence"}
        if text in simple:
            return simple[text]
        locked = re.fullmatch(
            r"lock(?:\s*;\s*|\s+)(?:(cmpxchg)(?:8b|16b|[bwlq])?|"
            r"(xadd|add|sub|inc|dec|and|or|xor|bts|btr|btc)[bwlq]?)[ \t]+[^;\n#]+", text)
        if locked:
            return {"xadd": "x86LockXadd", "cmpxchg": "x86LockCmpxchg"}.get(
                locked[1] or locked[2], "x86LockRmw")
    elif arch == "aarch64":
        if re.fullmatch(r"(?:\.arch_extension\s+lse\s+)?"
                        r"(?:(?:cas|swp|ld(?:add|clr|eor|set))a?l?|st(?:add|clr|eor|set)l?)"
                        r"[bh]?[ \t]+[^;\n]+", text):
            return "armLse"
        if m := re.fullmatch(r"(dmb|dsb|isb)(?:\s+\w+)?", text):
            return {"dmb": "armDmb", "dsb": "armDsb", "isb": "armIsb"}[m[1]]
        if m := re.fullmatch(r"msr\s+daif(set|clr),\s*#2", text):
            return "armIrqMask" if m[1] == "set" else "armIrqUnmask"
    return "unknown"


PARENS = re.compile(rf'{QUOTED}|[()]')


def closing_paren(body, start):
    """Index of the matching ')' given the position just after '('."""
    depth = 1
    for token in PARENS.finditer(body, start):
        if token[0] == "(":
            depth += 1
        elif token[0] == ")":
            depth -= 1
            if not depth:
                return token.start()
    return None


def parse_inline_asm(body, result, triple, callbr=False):
    """Read both quoted fields and the balanced argument list before attributes."""
    if "asm" not in body:
        return None
    match = INLINE_ASM.search(body)
    if not match:
        return None
    end = closing_paren(body, match.end())
    if end is None:
        return {"result": result, "op": "extram", "raw": body}
    # An empty top-level slot is malformed IR, not a dropped operand: a
    # genuinely empty `()` has one blank field and stays zero arguments.
    parts = split_top(body[match.end():end])
    if len(parts) > 1 and any(not p.strip() for p in parts):
        return {"result": result, "op": "extram", "raw": body}
    operands = [a.strip() for a in parts if a.strip()]
    flags = match[1].split()
    text, constraints = match[2][1:-1], match[3][1:-1]
    site = {
        "triple": triple, "callbr": callbr, "text": text, "flags": flags,
        "constraints": constraints, "clobbers": re.findall(r"~\{([^}]+)\}", constraints),
        "signature": body[:match.start()].strip(), "operands": operands,
    }
    site["kind"] = asm_kind(site)
    return {"result": result, "op": "callbr" if callbr else "call_asm",
            "asm" if callbr else "text": text, "sideeffect": "sideeffect" in flags,
            "args": [read_val(a, 0)[0][0] for a in operands], "site": site}


# Skip quoted attributes. A call's first parenthesis may belong to a
# return attribute, explicit function type or constant pointer expression.
CALL_TARGET = re.compile(
    rf'{QUOTED}|(?<!\S)([@%]{SYMBOL}|null|undef|poison|inttoptr|bitcast|addrspacecast|'
    r'getelementptr(?: inbounds)?)\s*\(')


# Only the scalar {iN, i1} overload has this local interpretation. Preserve
# the original direct call for call graph and contract consumers.
OVERFLOW = re.compile(r"@llvm\.([su])(add|sub|mul)\.with\.overflow\.i([1-9]\d*)")
PAIR = re.compile(r"\{\s*i([1-9]\d*)\s*,\s*i1\s*\}")


def decode_hex_escapes(text):
    return re.sub(r"\\([0-9A-Fa-f]{2})", lambda m: chr(int(m[1], 16)), text)


def call_ranges(text):
    """Keep literal return intervals. An unknown entry marks a parameter
    constraint, !range metadata or an unparsed interval."""
    if "range" not in text and "\\" not in text:
        return []
    # Metadata names can contain escaped bytes.
    plain = decode_hex_escapes(re.sub(QUOTED, '""', text))
    ranges = re.findall(r"\brange\s*\(|!range\b", plain)
    if not ranges:
        return []
    ret = re.search(r"\brange\s*\(\s*i(\d+)\s+(-?\d+)\s*,\s*(-?\d+)\s*\)",
                    plain.partition("@")[0])
    return [list(ret.groups()) if ret and len(ranges) == 1 else None]


def intrinsic_ranges(text):
    """An intrinsic declaration can follow the caller."""
    ranges = {}
    if "range" in text:
        for m in re.finditer(rf'^[ \t]*declare\b[^@]*@({SYMBOL})\s*\(', text, re.M):
            name = decode_hex_escapes(m[1].strip('"'))
            if not name.startswith("llvm."):
                continue
            end = closing_paren(text, m.end())
            if end is not None and (attrs := call_ranges(text[m.start():end + 1])):
                ranges[name] = attrs
    return ranges


def parse_call(body, result, op):
    """Keep direct symbols distinct from SSA and constant pointer operands."""
    for match in CALL_TARGET.finditer(body):
        operand = match[1]
        if operand is None:
            continue
        start = match.end()
        end = closing_paren(body, start)
        if end is None:
            break
        if operand.startswith("%") and re.match(r"\s*[@%]", body[end + 1:]):
            # Named aggregate return type followed by a function type.
            continue
        if operand[0] not in "@%" and operand not in ("null", "undef", "poison"):
            operand = body[match.start():end + 1]
            args = re.match(r"\s*\(", body[end + 1:])
            if not args:
                break
            start = end + 1 + args.end()
            end = closing_paren(body, start)
            if end is None:
                break
        direct = operand.startswith("@")
        # An empty top-level slot is malformed IR, not a dropped operand: a
        # genuinely empty `()` has one blank field and stays zero arguments.
        # This runs before the checked-intrinsic arity test, so an empty
        # slot cannot collapse a three-field list into a two-operand call.
        parts = split_top(body[start:end])
        if len(parts) > 1 and any(not p.strip() for p in parts):
            return {"result": result, "op": "extram", "raw": body}
        inputs = [a.strip() for a in parts if a.strip()]
        args = [read_val(a, 0)[0][0] for a in inputs]
        call = dict(result=result, op=op, callee=operand[1:] if direct else None,
                    indirect=not direct, operand=operand, args=args,
                    arg_tys=[read_ty(a, 0)[0] for a in inputs])
        # The return type is the first type after tail markers, calling
        # conventions and result attributes (e.g. `call i8 noundef @f`).
        prefix = body[:match.start()].strip()
        if not (call["callee"] or "").startswith("llvm.") and (found := result_promises(prefix)):
            call["ret_promises"] = found
        for _ in range(8):
            before = prefix
            prefix = re.sub(r"^(?:tail|musttail|notail|fastcc|ccc|coldcc|fastcallcc|"
                            r"x86_fastcallcc|x86_64_sysvcc|win64|aarch64_aapcscc|swiftcc|"
                            r"ptx_device|amdgpu_\w+|hipcc|cc\d+)\s+", "", prefix)
            prefix = strip_attrs(prefix)
            if prefix == before:
                break
        ret, _ = read_ty(prefix, 0)
        if re.fullmatch(r"i([1-9]\d*)", ret or "") and int(ret[1:]) <= 64:
            call["ret_ty"] = ret
        if op == "call" and result and (checked := OVERFLOW.fullmatch(operand)):
            sign, arithmetic, bits = checked.groups()
            ret = PAIR.fullmatch(body[:match.start()].strip())
            if (ret and ret[1] == bits and len(inputs) == 2 and not body[end + 1:].strip()
                    and all(re.fullmatch(rf"i{bits}\s+(?:%{SYMBOL}|-?\d+|poison|true|false)", a)
                            for a in inputs)):
                call["checked"] = (arithmetic, sign == "s", bits)
        return call
    return {"result": result, "op": "extram", "raw": body}


SWITCH_HEAD = re.compile(
    r"switch\s+(i[1-9]\d?)\s+(%[A-Za-z0-9_.$-]+|-?\d+|true|false)\s*,\s*"
    rf"label\s+(%{SYMBOL})\s*\[(.*)\]")
SWITCH_CASE = re.compile(
    rf"\s*(i\d+)\s+(-?\d+|true|false)\s*,\s*label\s+(%{SYMBOL})(?=\s|$)")


def parse_switch(s):
    """Read the complete table or reject the terminator. Never drop a CFG edge."""
    match = SWITCH_HEAD.fullmatch(s)
    if not match:
        return None
    ty, selector, default, table = match.groups()
    bits = int(ty[1:])
    if bits > 64:
        return None  # Term.switch compares 64-bit words.

    def word(token):
        if token in ("true", "false"):
            return int(token == "true") if bits == 1 else None
        # LLVM may print the high bit as a negative decimal. Case.value.toNat
        # would map every such value to zero in the evaluator.
        return int(token) % (1 << bits)

    if not selector.startswith("%"):
        value = word(selector)
        if value is None:
            return None
        selector = str(value)
    cases = []
    seen = set()
    pos = 0
    table = table.rstrip()
    while pos < len(table):
        case = SWITCH_CASE.match(table, pos)
        if not case or case[1] != ty:
            return None
        value = word(case[2])
        if value is None or value in seen:
            return None
        seen.add(value)
        cases.append((value, case[3]))
        pos = case.end()
    return {"result": None, "op": "switch", "ty": ty, "v": selector,
            "default": default, "cases": cases}


def parse_alloca(body):
    """Split an `alloca` body into element type, count operand and attributes.

    The type may be an opaque named type (`%struct.…`), an array, a vector
    or a literal aggregate; the count is the second comma-separated operand
    (`i64 0`, `i64 %n`, `i32 4`). Anything else leaves `count` absent, so
    emission can fail closed instead of guessing a single element.

    Every other part must be accounted for: a leading `inalloca`,
    `swiftself` or `preallocated` modifier, a nonzero `addrspace(N)` or
    any other comma-separated tail is recorded as
    `unsupported_alloca_form`, so canonicalization and emission refuse
    the instruction instead of dropping the distinction and allocating
    an ordinary stack frame. `addrspace(0)` is the default space and
    normalizes away.
    """
    body = body.strip()
    unsupported = None
    for flag in ("inalloca", "swiftself", "preallocated"):
        if body.startswith(flag + " "):
            unsupported = unsupported or flag
            body = body[len(flag) + 1:].strip()
    ty, i = read_ty(body, 0)
    rest = body[i:].strip()
    if rest.startswith(","):
        rest = rest[1:].strip()
    out = {"ty": ty, "align": None}
    if unsupported:
        out["unsupported_alloca_form"] = unsupported
    if not rest:
        return out
    parts = [part.strip() for part in split_top(rest)]
    if not parts or not parts[0]:
        return out
    def is_tail(part):
        return bool(re.fullmatch(r"align \d+", part)
                    or re.fullmatch(r"addrspace\(\d+\)", part))
    start = 0
    if not is_tail(parts[0]):
        count = parts[0]
        count_ty, k = read_ty(count, 0)
        out["count"] = count[k:].strip()
        out["count_ty"] = count_ty
        start = 1
    for extra in parts[start:]:
        if m := re.fullmatch(r"align ([1-9]\d*)", extra):
            if out["align"] is None:
                out["align"] = int(m[1])
            else:
                unsupported = unsupported or extra
        elif m := re.fullmatch(r"addrspace\((\d+)\)", extra):
            if m[1] != "0":
                unsupported = unsupported or extra
        else:
            unsupported = unsupported or extra
    if unsupported:
        out["unsupported_alloca_form"] = unsupported
    return out


def resolve_alloca_ty(ty, types, active=frozenset()):
    """Expand named elements inside arrays and records, leaving cycles unresolved.

    Iterative so a deep named-type chain does not hit the recursion limit.
    `active` is the chain of named types currently being expanded; a name
    already on the chain is left unresolved, as before.
    """
    if not isinstance(ty, str) or "%" not in ty:
        return ty
    # Stack of actions, evaluated last-in-first-out; each action appends
    # exactly one result. Rebuild actions sit below their child actions
    # so they run once every child result is on the stack.
    stack = [("eval", ty, active)]
    results = []
    while stack:
        action = stack.pop()
        if action[0] == "array":
            results.append(f"[{action[1]} x {results.pop()}]")
        elif action[0] == "record":
            fields = [results.pop() for _ in range(action[1])][::-1]
            results.append("{ " + ", ".join(fields) + " }")
        else:
            _, payload, act = action
            if payload in types and payload not in act:
                stack.append(("eval", types[payload], act | {payload}))
            elif m := re.fullmatch(r"\[(\d+) x (.+)\]", payload):
                stack.append(("array", m[1]))
                stack.append(("eval", m[2], act))
            elif payload.startswith("{") and payload.endswith("}"):
                fields = split_top(payload[1:-1])
                stack.append(("record", len(fields)))
                for f in reversed(fields):
                    stack.append(("eval", f.strip(), act))
            else:
                results.append(payload)
    return results[0]


def has_nested_name(ty, types, nested=False, active=frozenset()):
    """Whether an array or record reaches another named type."""
    stack = [(ty, nested, active)]
    while stack:
        payload, inner, act = stack.pop()
        if payload in types:
            if inner or payload not in act:
                if inner:
                    return True
                stack.append((types[payload], False, act | {payload}))
            continue
        if m := re.fullmatch(r"\[(\d+) x (.+)\]", payload):
            stack.append((m[2], True, act))
        elif payload.startswith("{") and payload.endswith("}"):
            for f in split_top(payload[1:-1]):
                stack.append((f.strip(), True, act))
    return False


PTR_TYPE = re.compile(r"ptr(?: addrspace\((\d+)\))?")


def integral_pointer(abi, space):
    return abi is None or (space not in abi.non_integral and
                           abi.pointers.get(space, abi.pointers[0])[0] == 64)


BLOCKADDRESS = re.compile(rf"blockaddress\s*\(\s*@{SYMBOL}\s*,\s*%({SYMBOL})\s*\)")


def pointer_operand(ty, value):
    """Interpret the source integer before extending or truncating to 64 bits.

    A `blockaddress` is a function-local destination, not a plain address:
    keep the label it names so two destinations never fingerprint alike.
    """
    if m := BLOCKADDRESS.fullmatch(value):
        return "blockaddress:" + m.group(1)
    if re.fullmatch(rf"[%@]{SYMBOL}|null|zeroinitializer|undef|poison", value):
        return value
    m = re.fullmatch(rf"inttoptr \(i([1-9]\d*) (-?\d+) to {re.escape(ty)}\)", value)
    if m:
        return str(int(m[2]) % (1 << min(64, int(m[1]))))
    return None


def flow_operand(piece, abi, ty=None):
    """Read a whole operand, including an untyped phi alternative."""
    piece = piece.strip()
    if ty is None:
        ty, end = read_ty(piece, 0)
    else:
        end = 0
    if ptr := PTR_TYPE.fullmatch(ty):
        value = piece[end:].strip()
        if value.startswith("inttoptr") and not integral_pointer(abi, int(ptr[1] or 0)):
            return "poison"
        # Never turn an unsupported address expression into the zero replay
        # choice for undef. Poison stays local to the selected alternative.
        return pointer_operand(ty, value) or "poison"
    return read_val(piece, 0)[0][0]


# Before LLVM 19 debug records were calls. They have no runtime effect.
DEBUG_CALL = re.compile(r"(?:tail )?call void @llvm\.dbg\.(?:value|declare|assign|label)\(")


# A `[` outside a quoted string that follows a call's closing paren and
# opens a quoted tag opens the operand bundles of a call, invoke or callbr.
BUNDLES = re.compile(rf'({QUOTED})|(\[)')


def operand_bundles(text):
    """`[tag, operands]` for each bundle of a call, invoke or callbr.

    Whitespace is allowed between the opening bracket, each tag, its
    operand list and the separators. A bracket that opens a bundle list
    but whose contents do not parse as complete bundles is returned as a
    single residual entry, so the caller fails closed instead of treating
    the unread tail as absent."""
    start = None
    for m in BUNDLES.finditer(text):
        if m[2] is None:
            continue
        rest = text[m.end():].lstrip()
        if re.match(rf'{QUOTED}(?!\s*\()', rest) is not None:
            # A quoted tag with no operand list: the list cannot be read
            # completely, so fail closed rather than drop it.
            return [["__residual__", [text[m.start():].strip()]]]
        if re.match(rf'{QUOTED}\s*\(', rest) is not None:
            start = m.end()
            break
    if start is None:
        return []
    # Any malformation yields one residual entry carrying the unread tail,
    # so the caller fails closed instead of treating it as absent.
    residual = [["__residual__", [text[start:].strip()]]]
    bundles = []
    head = re.compile(rf"[\s,]*({QUOTED})\s*\(")
    pos = start
    while True:
        m = head.match(text, pos)
        if m is None:
            return residual
        end = closing_paren(text, m.end())
        if end is None:
            return residual
        operands = [a.strip() for a in split_top(text[m.end():end]) if a.strip()]
        bundles.append([m[1][1:-1], operands])
        pos = end + 1
        tail = text[pos:].lstrip()
        if tail.startswith("]"):
            if text[pos + len(text[pos:]) - len(tail) + 1:].strip():
                return residual
            return bundles
        if tail.startswith(","):
            pos += len(text[pos:]) - len(tail) + 1
            continue
        return residual


def with_bundles(ins, text):
    """Keep operand bundles. No consumer models their effects, so the call
    becomes unsupported; bundles of `llvm.assume` only state facts. A
    residual entry marks a bundle list that did not parse completely."""
    if bundles := operand_bundles(text):
        ins["bundles"] = bundles
        if ins["op"] != "extram" and ins.get("callee") != "llvm.assume":
            ins["call_op"], ins["op"] = ins["op"], "extram"
    return ins


def parse_one_insn(text, triple="", *, abi=None):
    """Parse one instruction (all continuation lines joined). Returns dict or None."""
    s = " ".join(x.strip() for x in strip_comment(text).split("\n"))
    s = strip_meta(s)
    result = None
    m = re.match(rf"^(%{SYMBOL})\s*=\s*(.*)$", s)
    if m:
        result = m.group(1)
        s = m.group(2)
    if s.startswith("#dbg") or s.startswith(";") or not s or DEBUG_CALL.match(s):
        return None
    flags = s.split()
    kw = flags[0]
    if kw in ("tail", "musttail", "notail"):
        s = s[len(kw):].strip()
        kw = "call"
    if kw == "br":
        m = re.fullmatch(rf"br i1 (.+?), label (%{SYMBOL}), label (%{SYMBOL})", s)
        # icmp-inline conditions: rare; handle `br i1 <val>, ...`
        if m:
            return {"result": result, "op": "cbr", "cond": m.group(1).strip(),
                    "t": m.group(2), "f": m.group(3)}
        m = re.fullmatch(rf"br label (%{SYMBOL})", s)
        if m:
            return {"result": result, "op": "br", "target": m.group(1)}
        return {"result": result, "op": "extram", "raw": s}
    if kw == "ret":
        rest = s[len("ret"):].strip()
        if rest == "void":
            return {"result": result, "op": "ret", "v": None, "ty": "void"}
        # Consume exactly one typed operand: `ret i32 1, i32 2` is not a
        # return of `1`. Metadata has already been stripped, so any
        # top-level comma leaves a second operand behind. A pointer value
        # (e.g. a `getelementptr` with inner commas) is one operand.
        if len(split_top(rest)) != 1:
            return {"result": result, "op": "extram", "raw": s}
        ty, _ = read_ty(rest, 0)
        return {"result": result, "op": "ret", "v": flow_operand(rest, abi), "ty": ty}
    if kw == "unreachable":
        return {"result": result, "op": "unreachable"}
    if kw == "switch":
        return parse_switch(s) or {"result": result, "op": "extram", "raw": s}
    if kw == "indirectbr":
        # Replay does not model `indirectbr`, so it stays unsupported; the
        # address and destination list still enter the fingerprint, or two
        # functions jumping to different blocks hash alike.
        m = re.fullmatch(rf"indirectbr\s+ptr(?:\s+addrspace\(\d+\))?\s+(\S+)\s*,\s*\[(.*)\]", s)
        if not m:
            return {"result": result, "op": "extram", "raw": s[:200]}
        targets = []
        for item in split_top(m.group(2)):
            if not re.fullmatch(rf"label\s+%{SYMBOL}", item.strip()):
                return {"result": result, "op": "extram", "raw": s[:200]}
            targets.append(item.strip()[len("label "):])
        return {"result": result, "op": "extram", "addr": m.group(1),
                "targets": targets, "raw": s}
    if kw == "callbr":
        # Quoted operands and labels can contain the delimiter itself.
        transfer = next((m for m in re.finditer(rf'{QUOTED}|( to label )', s) if m[1]), None)
        if transfer is None:
            return {"result": result, "op": "extram", "raw": s[:200]}
        head, tail = s[:transfer.start()], s[transfer.end():]
        mm = re.fullmatch(rf"(%{SYMBOL})\s*\[(.*)\]", tail)
        if not mm:
            return {"result": result, "op": "extram", "raw": s[:200]}
        t, other = mm[1], []
        for item in split_top(mm[2]):
            match = re.fullmatch(rf"label\s+(%{SYMBOL})", item.strip())
            if not match:
                return {"result": result, "op": "extram", "raw": s[:200]}
            other.append(match[1])
        body = head[len("callbr"):].strip()
        ins = (parse_inline_asm(body, result, triple, callbr=True)
               or parse_call(body, result, kw))
        return with_bundles({**ins, "t": t, "other": other}, head)
    if kw == "invoke":
        return with_bundles({**parse_call(s[len(kw):].strip(), result, kw), "raw": s}, s)
    if kw == "call":
        body = s[len(kw):].strip()
        ins = parse_inline_asm(body, result, triple) or parse_call(body, result, kw)
        # Inspect the original instruction before metadata and argument
        # attributes disappear from the compact operand representation.
        if (ins.get("callee") or "").startswith("llvm.") and (attrs := call_ranges(text)):
            ins["call_ranges"] = attrs
        elif "callee" in ins and re.search(r"!range\b", decode_hex_escapes(re.sub(QUOTED, '""', text))):
            ins.setdefault("ret_promises", []).append("!range")
        return with_bundles(ins, body)
    if kw in ("load", "store"):
        ins = {"result": result, "op": kw, "raw": s}
        if kw == "load" and (names := semantic_attachments(text)):
            ins["attachments"] = names
        return ins
    if kw == "alloca":
        return {"result": result, "op": "alloca", "raw": s, **parse_alloca(s[len("alloca"):].strip())}
    if kw == "getelementptr":
        # getelementptr [inbounds] [nuw] [nusw] elemty, base, idx...
        body = s[len("getelementptr"):].strip()
        for f in ("inbounds", "nuw", "nusw", "inrange"):
            if body.startswith(f + " "):
                body = body[len(f) + 1:].strip()
        parts = split_top(body)
        base = parts[1] if len(parts) > 1 else ""
        base_val = flow_operand(base, abi)
        steps = []
        for p in parts[2:]:
            v, _ = read_val(p, 0)
            ty, _ = read_ty(strip_attrs(p.strip()), 0)
            steps.append((ty, v[0]))
        ins = {"result": result, "op": "gep", "elem": parts[0].strip(),
               "base": base_val, "steps": steps}
        if match := re.match(r"ptr\s+addrspace\((\d+)\)", base.strip()):
            ins["addrspace"] = int(match[1])
        if base.strip().startswith("<") or any(str(ty).startswith("<") for ty, _ in steps):
            ins["vector"] = True
        return ins
    if kw in ("add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "sdiv", "urem", "srem"):
        rest = s[len(kw):].strip()
        fl = {"nsw": False, "nuw": False, "exact": False}
        while True:
            m = re.match(r"^(nsw|nuw|exact|disjoint)\s+", rest)
            if m:
                fl[m.group(1)] = True
                rest = rest[m.end():]
            else:
                break
        # type then lhs, rhs
        ty, i = read_ty(rest, 0)
        rest2 = rest[i:].strip()
        parts = split_top(rest2)
        if len(parts) < 2:
            return {"result": result, "op": "extram", "raw": s[:200]}
        l, _ = read_val(parts[0], 0)
        r, _ = read_val(parts[1], 0)
        return {"result": result, "op": kw, "flags": fl, "ty": ty, "lhs": l[0], "rhs": r[0]}
    if kw in ("zext", "sext", "trunc", "bitcast", "inttoptr", "ptrtoint", "addrspacecast", "sitofp", "uitofp", "fptosi", "fptoui"):
        rest = s[len(kw):].strip()
        flags = {}
        if kw == "zext" and (mf := re.match(r"^nneg\s+", rest)):
            flags["nneg"] = True
            rest = rest[mf.end():]
        if kw == "trunc":
            while mf := re.match(r"^(nsw|nuw)\s+", rest):
                flags[mf.group(1)] = True
                rest = rest[mf.end():]
        ty1, i = read_ty(rest, 0)
        after = rest[i:].strip()
        # Exactly one operand and one target type: a surplus operand must
        # not be dropped and trailing tokens must not shift the target.
        if len(split_top(after)) != 1:
            return {"result": result, "op": "extram", "raw": s[:200]}
        mto = re.match(r"^(.*?)\s+to\s+(.*)$", after)
        if not mto:
            return {"result": result, "op": "extram", "raw": s[:200]}
        v = flow_operand(mto.group(1), abi, ty1)
        ty2, k = read_ty(mto.group(2), 0)
        if not ty2 or mto.group(2)[k:].strip():
            return {"result": result, "op": "extram", "raw": s[:200]}
        cast = {"result": result, "op": kw, "from": ty1, "to": ty2, "v": v}
        if flags:
            cast["flags"] = flags
        return cast

    if kw == "icmp":
        rest = s[len("icmp"):].strip()
        samesign = re.match(r"samesign\s+", rest)
        if samesign:
            rest = rest[samesign.end():]
        m = re.match(r"^(eq|ne|ult|ule|ugt|uge|slt|sle|sgt|sge)\s+(.*)$", rest)
        if not m:
            return {"result": result, "op": "extram", "raw": s[:200]}
        ty, i = read_ty(m.group(2), 0)
        parts = split_top(m.group(2)[i:])
        if len(parts) != 2 or not all(p.strip() for p in parts):
            return {"result": result, "op": "extram", "raw": s[:200]}
        # Operands are untyped here. Preserve complete constant expressions.
        cmp = {"result": result, "op": "icmp", "pred": m[1], "ty": ty,
               "lhs": parts[0].strip(), "rhs": parts[1].strip()}
        if samesign:
            cmp["samesign"] = True
        return cmp
    if kw == "select":
        rest = s[len("select"):].strip()
        m = re.match(r"^(i1|<[0-9]+ x i1>)\s+(.*)$", rest)
        if not m:
            return {"result": result, "op": "extram", "raw": s[:200]}
        parts = split_top(m.group(2))
        if len(parts) != 3 or not all(p.strip() for p in parts):
            return {"result": result, "op": "extram", "raw": s[:200]}
        c, _ = read_val(parts[0], 0)
        ins = {"result": result, "op": "select", "ty": read_ty(parts[1].strip(), 0)[0],
               "cond": c[0], "t": flow_operand(parts[1], abi), "f": flow_operand(parts[2], abi)}
        # A scalar condition may choose between whole vectors. `<{` is a
        # packed struct, not a vector.
        if m[1] != "i1" or re.match(r"<(?!\{)", ins["ty"]):
            ins["vector"] = True
        return ins
    if kw == "phi":
        rest = s[len("phi"):].strip()
        ty, i = read_ty(rest, 0)
        vals = []
        for item in split_top(rest[i:]):
            item = item.strip()
            if not (item.startswith("[") and item.endswith("]")):
                return {"result": result, "op": "extram", "raw": s[:200]}
            pair = split_top(item[1:-1])
            if len(pair) != 2 or not re.fullmatch(rf"%{SYMBOL}", pair[1].strip()):
                return {"result": result, "op": "extram", "raw": s[:200]}
            vals.append((flow_operand(pair[0], abi, ty), pair[1].strip()))
        return {"result": result, "op": "phi", "ty": ty, "incoming": vals}
    if kw == "freeze":
        rest = s[len("freeze"):].strip()
        # Exactly one typed operand: a surplus operand must not be dropped
        # and a valueless freeze has no value for the semantics to freeze.
        ty, i = read_ty(rest, 0)
        if not ty or len(split_top(rest)) != 1 or not rest[i:].strip():
            return {"result": result, "op": "extram", "raw": s[:200]}
        return {"result": result, "op": "freeze", "ty": ty,
                "v": flow_operand(rest, abi)}
    if kw in ("extractvalue", "insertvalue"):
        ty, pos = read_ty(s, len(kw))
        if PAIR.fullmatch(ty):
            if kw == "extractvalue":
                field = re.fullmatch(rf"\s*(%{SYMBOL})\s*,\s*([01])", s[pos:])
                if field:
                    return {"result": result, "op": kw, "ty": ty,
                            "v": field[1], "idx": int(field[2])}
            else:
                parts = split_top(s[pos:])
                if len(parts) == 3:
                    field = re.fullmatch(rf"\s*(%{SYMBOL})\s*", parts[0])
                    if field and re.fullmatch(r"\s*([01])\s*", parts[2]):
                        return {"result": result, "op": kw, "ty": ty,
                                "v": field[1], "insert": flow_operand(parts[1], abi),
                                "idx": int(parts[2].strip())}
            # A pair-shaped aggregate with a surplus operand does not fit
            # the pair grammar at all: refuse it as `extram` instead of
            # letting it degrade to the untracked aggregate form, which
            # would keep a stale first index and drop the surplus operand.
            # An in-arity out-of-range index still degrades to the
            # untracked (havoc) form below.
            if len(split_top(s[pos:])) > (2 if kw == "extractvalue" else 3):
                return {"result": result, "op": "extram", "raw": s[:200]}
        return {"result": result, "op": kw, "raw": s,
                **(aggregate_operands(s, kw) or {})}
    if kw in ("atomicrmw", "cmpxchg", "fence", "extractelement", "insertelement", "shufflevector",
              "va_arg", "fadd", "fsub", "fmul", "fdiv", "frem", "fneg", "fcmp", "fptrunc", "fpext"):
        return {"result": result, "op": kw, "raw": s}
    if kw in ("landingpad", "resume", "catchswitch"):
        return {"result": result, "op": kw, "raw": s}
    return {"result": result, "op": "extram", "raw": s[:200]}


def aggregate_operands(s, kw):
    """Read the operands and first index of an aggregate member operation.

    The solver does not track aggregate contents. The operands are kept so
    that checks on value uses still see them.
    """
    parts = [part.strip() for part in split_top(s[len(kw):].strip())]
    count = 2 if kw == "extractvalue" else 3
    # Exactly the type, operand(s) and index path: a surplus index must
    # not be silently dropped, leaving a shorter path than the source.
    if len(parts) != count or not all(re.fullmatch(r"[0-9]+", p) for p in parts[count - 1:]
                                     if not p.startswith("!")):
        return None
    values = []
    for part in parts[:count - 1]:
        _, end = read_ty(part, 0)
        values.append(part[end:].strip())
    if not all(values):
        return None
    return {"members": values, "member": int(parts[count - 1])}


def strip_comment(s):
    """Drop the unquoted semicolon comment suffix from each line.

    A semicolon inside a double-quoted string (for example a metadata
    name) is data, not a comment; escaped quotes do not end a string.
    """
    out = []
    for line in s.split("\n"):
        inq = False
        esc = False
        for n, c in enumerate(line):
            if inq:
                if esc:
                    esc = False
                elif c == "\\":
                    esc = True
                elif c == '"':
                    inq = False
            elif c == '"':
                inq = True
            elif c == ";":
                line = line[:n]
                break
        out.append(line)
    return "\n".join(out)


def balanced(s):
    """True when brackets are balanced outside double-quoted strings."""
    d = []
    inq = False
    esc = False
    for c in strip_comment(s):
        if inq:
            if esc:
                esc = False
            elif c == "\\":
                esc = True
            elif c == '"':
                inq = False
            continue
        if c == '"':
            inq = True
        elif c in "([{<":
            d.append(c)
        elif c in ")]}>":
            if not d:
                return False
            d.pop()
    return not d and not inq


# LLVM needs no space after the colon, and an instruction may follow it.
LABEL_RE = re.compile(rf"^(%?{SYMBOL}):")


def callee_sets(text):
    """Resolve Clang !callees lists within this module, preserving null slots."""
    if "!callees " not in text:
        return {}
    refs = set(re.findall(r",\s*!callees (!\d+)", text))
    sets = {}
    for node, body in re.findall(r"^(!\d+) = (?:distinct )?!\{(.*)\}$", text, re.M):
        if node not in refs:
            continue
        names = []
        for operand in split_top(body) if body.strip() else []:
            if operand.strip() == "null":
                names.append(None)
                continue
            symbol = re.fullmatch(rf"ptr(?: addrspace\(\d+\))? @({SYMBOL})", operand.strip())
            if not symbol:
                break
            names.append(symbol[1])
        else:
            sets[node] = tuple(names)
    return sets


TERMINATORS = frozenset((
    "ret", "br", "switch", "indirectbr", "invoke", "callbr", "resume",
    "catchswitch", "catchret", "cleanupret", "unreachable"))
VOID_OPS = frozenset(("store", "fence", "br", "switch", "indirectbr", "resume",
                      "ret", "catchret", "cleanupret", "unreachable"))
# Flags, calling conventions and result attributes may precede a call's type.
VOID_CALL = re.compile(r"(?:\w+(?:\((?:[^()]|\([^()]*\))*\))?\s+)*?void\b")
INSTRUCTION = re.compile(
    rf"(?:%({SYMBOL})\s*=\s*)?(?:(?:tail|musttail|notail)\s+)?([a-z_]+)\b\s*(.*)", re.S)


def incomplete(buf):
    """True when a balanced instruction still continues on the next line."""
    code = strip_comment(re.sub(QUOTED, '""', buf))
    if code.rstrip().endswith(","):
        return True
    head = INSTRUCTION.match(code)
    if not head or head[2] not in ("invoke", "callbr"):
        return False
    end = r"\bunwind\s+label\s" if head[2] == "invoke" else r"\bto label\s[^\[]*\["
    return not re.search(end, code)


def parse_fn_body(lines, triple="", callees=None, *, abi=None, first_slot=0):
    """Split function body lines into labelled blocks of parsed instructions.

    A block ends at its terminator, whether or not replay models it. Unnamed
    blocks and results take LLVM's shared local numbers, which start at
    `first_slot` after the unnamed arguments.
    """
    blocks = []
    buf = None
    slot = first_slot
    ended = False
    last_src = None

    def place(t):
        """Open an implicit block if needed and number this instruction."""
        nonlocal slot, ended
        head = INSTRUCTION.match(t.strip())
        if not head:
            return
        result, op, rest = head.groups()
        if not blocks or ended:
            blocks.append((str(slot) if blocks else "entry", []))
            slot += 1
        if result is None:
            if not (op in VOID_OPS or op in ("call", "invoke", "callbr") and VOID_CALL.match(rest)):
                slot += 1
        elif result.isdigit():
            slot = int(result) + 1
        ended = op in TERMINATORS

    def push_insn(t):
        nonlocal last_src
        last_src = t
        place(t)
        ins = parse_one_insn(t, triple, abi=abi)
        if ins is None:
            return
        if ins.get("indirect") and callees and "!callees" in t:
            refs = re.findall(r",\s*!callees (!\d+)", re.sub(QUOTED, "", t))
            if len(refs) == 1 and refs[0] in callees:
                ins["callees"] = callees[refs[0]]
        if not blocks:
            blocks.append(("entry", []))
        blocks[-1][1].append(ins)

    for raw in lines:
        st = raw.strip()
        consumed = False
        # A call's trailing group or metadata may start on the next line.
        if buf is None and st.startswith((",", "#")) and blocks and blocks[-1][1]:
            prev = blocks[-1][1][-1]
            if prev["op"] == "alloca" and st.startswith(",") and last_src is not None:
                # A comma-led operand line belongs to the `alloca` above it:
                # re-parse the joined instruction so its count, alignment
                # and unsupported form are decided together, not as a
                # separate instruction. `place` already numbered it.
                joined = last_src + "\n" + st
                if (reparsed := parse_one_insn(joined, triple, abi=abi)) is not None:
                    blocks[-1][1][-1] = reparsed
                    last_src = joined
                    consumed = True
            elif (prev.get("callee") or "").startswith("llvm.") and (attrs := call_ranges(st)):
                prev.setdefault("call_ranges", []).extend(attrs)
            if prev["op"] == "load" and (names := semantic_attachments(st)):
                prev.setdefault("attachments", []).extend(names)
        if consumed:
            continue
        if not st or st.startswith(";") or st.startswith("#"):
            continue
        if buf is None:
            m = LABEL_RE.match(st)
            if m and (m.group(1).startswith("%") or st.startswith(m.group(1) + ":")):
                lbl = m.group(1)
                if lbl.startswith("%"):
                    lbl = lbl[1:]
                blocks.append((lbl, []))
                ended = False
                if lbl.isdigit():
                    slot = int(lbl) + 1
                st = st[m.end():].lstrip()
                if not st or st.startswith((";", "#")):
                    continue
        buf = st if buf is None else buf + "\n" + st
        if balanced(buf) and not incomplete(buf):
            push_insn(buf)
            buf = None
    if buf is not None:
        push_insn(buf)
    return [(l, ins) for l, ins in blocks]


def map_block_refs(ins, ref):
    """Apply `ref` to every block operand of a parsed instruction."""
    op = ins["op"]
    for key in {"br": ("target",), "cbr": ("t", "f"),
                "switch": ("default",), "callbr": ("t",)}.get(op, ()):
        ins[key] = ref(ins[key])
    if op == "switch":
        ins["cases"] = [(value, ref(to)) for value, to in ins["cases"]]
    elif op == "callbr":
        ins["other"] = [ref(to) for to in ins["other"]]
    elif op == "phi":
        ins["incoming"] = [(value, ref(pred)) for value, pred in ins["incoming"]]
    elif "targets" in ins:  # an unsupported `indirectbr`
        ins["targets"] = [ref(to) for to in ins["targets"]]


def block_label(spelled):
    """One spelling per LLVM block identity, for a definition or a reference.

    `a`, `"a"` and `"\\61"` are one name. An unquoted number is a slot, which
    differs from the quoted name with the same digits. Names take the
    spelling LLVM prints: quotes only where the name needs them.
    """
    if not spelled.startswith('"'):
        if spelled.isdigit():
            return str(int(spelled))
        name = spelled.encode()
    else:
        name = re.sub(rb"\\(\\|[0-9A-Fa-f]{2})",
                      lambda m: b"\\" if m[1] == b"\\" else bytes([int(m[1], 16)]),
                      spelled[1:-1].encode())
    if re.fullmatch(rb"[A-Za-z$._-][A-Za-z0-9$._-]*", name):
        return name.decode()
    return '"' + "".join(chr(c) if 32 <= c < 127 and c not in b'"\\' else f"\\{c:02X}"
                         for c in name) + '"'


def resolve_block_labels(blocks, slot):
    """Rewrite labels and block operands to one spelling per block identity.

    `slot` is the numbered name of an unlabelled first block, else None; its
    placeholder label is not a name that operands can refer to. An operand
    with several definitions, or an undefined one that a label made up for
    the first block could capture, gets a label starting with `#`, which no
    block has, so it never becomes an edge. Other undefined operands match
    no block as written.
    """
    labels = [block_label(label) for label, _ in blocks]
    defined = [block_label(slot[1:]) if slot is not None and i == 0 else label
               for i, label in enumerate(labels)]
    counts = Counter(defined)

    def ref(operand):
        label = block_label(operand[1:])
        made_up = re.fullmatch(r"entry(\.[0-9]+)?", label)
        if counts[label] > 1 or (not counts[label] and made_up):
            return "%#unresolved." + label
        return "%" + label

    for _, insns in blocks:
        for ins in insns:
            map_block_refs(ins, ref)
    blocks[:] = [(label, insns) for label, (_, insns) in zip(labels, blocks)]


def name_entry_block(blocks, slot):
    """Label the first block "entry", where replay starts.

    `slot` is the numbered name of an unlabelled first block, else None.
    Returns the LLVM operand phi nodes use for the first block when that name
    is not "entry". A later block already called "entry" gets an unused name.
    """
    if not blocks:
        return slot
    labels = {label for label, _ in blocks}
    if slot is None and blocks[0][0] != "entry":
        slot = "%" + blocks[0][0]
    if any(label == "entry" for label, _ in blocks[1:]):
        fresh, n = "entry.1", 1
        while fresh in labels:
            n += 1
            fresh = f"entry.{n}"

        def rename(ref):
            return "%" + fresh if ref == "%entry" else ref

        blocks[1:] = [(fresh if label == "entry" else label, insns)
                      for label, insns in blocks[1:]]
        for _, insns in blocks:
            for ins in insns:
                map_block_refs(ins, rename)
    blocks[0] = ("entry", blocks[0][1])
    return slot


DEF_RE = re.compile(rf'^define\s+(.*?)@({SYMBOL})\((.*)\)\s*([^{{]*)\{{\s*$')


TYPE_RE = re.compile(rf"^%({SYMBOL})\s*=\s*type\s+(.*)$")


# Clang emits both structured GEPs and byte offsets on pointers whose type
# survives only in debug bindings. Metadata IDs are local to one module.
DEBUG_NODE = re.compile(
    r'^(!\d+) = (?:distinct )?!(DICompositeType|DIDerivedType|DIBasicType|DILocalVariable)\((.*)\)$')
DEBUG_RANGE = re.compile(r'^(!\d+) = !DISubrange\(count: ([1-9]\d*)(?:, lowerBound: 0)?\)$')
DEBUG_CONTEXT = re.compile(
    r'^(!\d+) = (?:distinct )?!(DISubprogram|DILexicalBlock(?:File)?|DILocation)\((.*)\)$')
DEBUG_GEP = re.compile(r'^\s*(%[\w.$-]+) = getelementptr ')
DEBUG_BINDING = re.compile(
    r'(?:#dbg_(value|declare)\(ptr |(?:tail )?call void @llvm\.dbg\.(value|declare)\(metadata ptr )'
    r'(%[\w.$-]+), (?:metadata )?(!\d+), (?:metadata )?!DIExpression\(\)')
DEBUG_ASSIGN = re.compile(
    r'(?:#dbg_assign|(?:tail )?call void @llvm\.dbg\.assign)\((.*)\)')
POINTER_LOAD = re.compile(
    r'load (?:atomic )?(?:volatile )?ptr, ptr (%[\w.$-]+)(?=,| |$)')
QUALIFIERS = {"DW_TAG_typedef", "DW_TAG_const_type", "DW_TAG_volatile_type",
              "DW_TAG_restrict_type", "DW_TAG_atomic_type"}


def debug_location(line):
    if line.startswith("#dbg_"):
        match = re.search(r', (!\d+)\)$', line)
    else:
        code = re.sub(QUOTED, "", line).partition(";")[0]
        match = re.search(r', !dbg (!\d+)\b', code)
    return match[1] if match else None


def debug_binding(line):
    """Return the register, variable and whether it denotes storage or a value."""
    if match := DEBUG_BINDING.match(line):
        record, intrinsic, reg, local = match.groups()
        return reg, local, (record or intrinsic) == "value"
    # Assignment tracking describes both the stored value and its address.
    # Only whole-object assignments with unchanged addresses can describe
    # storage like dbg.declare. The value itself may contain nested commas.
    if "assign" in line and (assign := DEBUG_ASSIGN.match(line)):
        args = [a.strip().removeprefix("metadata ") for a in split_top(assign[1])]
        if (len(args) in (6, 7) and args[2] == args[5] == "!DIExpression()"
                and (address := re.fullmatch(r"ptr (%[\w.$-]+)", args[4]))):
            return address[1], args[1], False


class DebugFields:
    """Resolve exact member starts. Leave incomplete or ambiguous paths unnamed."""

    def __init__(self, lines):
        self.nodes = {}
        self.types = {}
        self.named = {}
        self.elements = {}
        self.counts = {}
        self.records = {}
        self.context = {}
        for line in lines:
            if line.startswith("%"):
                m = TYPE_RE.match(line)
                if m:
                    self.types["%" + m[1]] = m[2]
            elif line.startswith("!"):
                m = DEBUG_NODE.match(line)
                if m:
                    self.nodes[m[1]] = m[3]
                    if m[2] == "DICompositeType" and "DW_TAG_structure_type" in m[3]:
                        node = self.node(m[1])
                        if "name" in node and "elements" in node:
                            self.named.setdefault("%struct." + node["name"], []).append(m[1])
                elif match := DEBUG_RANGE.match(line):
                    self.counts[match[1]] = int(match[2])
                elif match := DEBUG_CONTEXT.match(line):
                    self.context[match[1]] = match[2], match[3]
                elif " = !{" in line and line.endswith("}"):
                    key, _, elements = line.partition(" = !{")
                    self.elements[key] = elements[:-1]

        self.abi = DataLayout("\n".join(lines), self.types)
        self.pointer_bits = str(self.abi.pointers[0][0])

    def node(self, ref):
        # Decode only the small subset reachable from GEP bases.
        raw = self.nodes.get(ref, {})
        if isinstance(raw, str):
            raw = dict(re.findall(r'(\w+): ("[^"]*"|[^,]+)', raw))
            if "name" in raw:
                raw["name"] = raw["name"].strip('"')
            self.nodes[ref] = raw
        return raw

    def unwrap(self, ref):
        seen = set()
        while self.node(ref).get("tag") in QUALIFIERS:
            if ref in seen:
                return None
            seen.add(ref)
            ref = self.node(ref).get("baseType")
        return ref

    def scope_chain(self, raw):
        scopes = set()
        while parent := re.search(r'\bscope: (!\d+)', raw):
            scope = parent[1]
            if scope in scopes:
                return None
            scopes.add(scope)
            kind, raw = self.context.get(scope, (None, ""))
            if kind == "DISubprogram":
                return scope, scopes
            if kind not in ("DILexicalBlock", "DILexicalBlockFile"):
                return None

    def frame(self, location):
        """Use the exact call site ID, including nested inline history."""
        seen = set()
        frame = None
        while location:
            kind, raw = self.context.get(location, (None, ""))
            if kind != "DILocation" or location in seen:
                return None
            seen.add(location)
            chain = self.scope_chain(raw)
            if not chain:
                return None
            program, scopes = chain
            site = re.search(r'\binlinedAt: (!\d+)', raw)
            location = site[1] if site else None
            if frame is None:
                frame = (program, location), scopes
        return frame

    def frame_bindings(self, entries):
        """Never choose between conflicting types in the same instance."""
        frames = {}
        for ref, scope, line in entries:
            context = self.frame(debug_location(line))
            if not context:
                return {}
            key, visible = context
            if scope not in visible:
                return {}
            types, scopes = frames.setdefault(key, (set(), set()))
            types.add(ref)
            scopes.add(scope)
        return {key: (next(iter(types)), scopes) for key, (types, scopes) in frames.items()
                if len(types) == 1}

    def bindings(self, body):
        refs = {}
        for line in body:
            binding = debug_binding(line.lstrip())
            if not binding:
                continue
            reg, local, is_value = binding
            ref = self.unwrap(self.node(local).get("type"))
            # A declaration describes storage, a value describes the pointer.
            if is_value:
                ptr = self.node(ref)
                if ptr.get("tag") != "DW_TAG_pointer_type":
                    ref = None
                else:
                    ref = self.unwrap(ptr.get("baseType"))
            refs.setdefault(reg, []).append((ref, self.node(local).get("scope"), line.strip()))
        bindings, frames = {}, {}
        for reg, entries in refs.items():
            types = {ref for ref, _, _ in entries}
            # Keep conflicts explicit for pointer loads. A frame-specific
            # binding applies only at the instruction with that location.
            bindings[reg] = next(iter(types)) if len(types) == 1 else None
            if len(types) > 1 and (scoped := self.frame_bindings(entries)):
                frames[reg] = scoped
        locations = {}
        if frames:
            locations = {m[1]: debug_location(line) for line in body if (m := DEBUG_GEP.match(line))}
        return bindings, frames, locations

    def loaded_bindings(self, blocks, bindings):
        """Follow SSA pointer loads from known storage, independent of block order."""
        offsets = {}
        loads = []
        for _, instructions in blocks:
            for ins in instructions:
                result = ins["result"]
                if not result or result in bindings:
                    continue
                if ins["op"] == "gep" and ins["elem"] == "i8" and len(ins["steps"]) == 1:
                    index = ins["steps"][0][1]
                    if index.isdigit():
                        offsets[result] = ins["base"], int(index) * 8
                elif ins["op"] == "load" and (match := POINTER_LOAD.match(ins["raw"])):
                    loads.append((result, match[1]))

        uses = {}
        for result, address in loads:
            base, bits = offsets.get(address, (address, 0))
            uses.setdefault(base, []).append((result, bits))
        pending = [(reg, bindings[reg]) for reg in uses if reg in bindings]
        inferred = {}
        while pending:
            reg, ref = pending.pop()
            for result, bits in uses.get(reg, ()):
                if result in inferred:
                    continue
                storage = self.locate(ref, bits, pointer=True)
                if storage:
                    pointee = self.unwrap(self.node(storage[1]).get("baseType"))
                    if pointee:
                        inferred[result] = pointee
                        pending.append((result, pointee))
        return inferred

    def members(self, ref):
        if ref in self.records:
            return self.records[ref]
        node = self.node(ref)
        if node.get("tag") != "DW_TAG_structure_type":
            return []
        elements = self.elements.get(node.get("elements"))
        if not elements:
            return []
        fields = []
        for member in elements.split(","):
            field = self.node(member.strip())
            if field.get("tag") != "DW_TAG_member" or field.get("scope", ref) != ref:
                return []
            offset, size = field.get("offset", "0"), field.get("size", "0")
            if not offset.isdigit() or not size.isdigit():
                return []
            fields.append((int(offset), int(size), field))
        self.records[ref] = fields
        return fields

    def array_element(self, array, size, bits):
        """Invert fixed, zero-based C dimensions only with exact storage sizes."""
        ranges = self.elements.get(array.get("elements"))
        if (not ranges or array.get("size") != str(size)
                or array.keys() & {"dataLocation", "rank", "bitStride", "allocated", "associated"}
                or "DIFlagVector" in array.get("flags", "")):
            return None
        subscripts = []
        for bound in ranges.split(","):
            count = self.counts.get(bound.strip())
            if not count or size % count:
                return None
            size //= count
            index, bits = divmod(bits, size)
            subscripts.append(f"[{index}]")
        elem = self.unwrap(array.get("baseType"))
        if self.node(elem).get("size") != str(size):
            return None
        return "".join(subscripts), elem, bits

    def locate(self, ref, bits, *, pointer=False):
        """Find the shortest named path, or descend to an exact pointer slot."""
        path = []
        seen = set()
        while ref and ref not in seen:
            seen.add(ref)
            if pointer:
                node = self.node(ref)
                if node.get("tag") == "DW_TAG_pointer_type":
                    if (not bits and node.get("size") == self.pointer_bits
                            and node.get("dwarfAddressSpace", "0") == "0"):
                        return path, ref
                    return None
            matches = [(start, size, field) for start, size, field in self.members(ref)
                       if start <= bits < start + size]
            if len(matches) != 1:
                return None
            start, size, field = matches[0]
            if "DIFlagBitField" in field.get("flags", ""):
                return None
            bits -= start
            ref = self.unwrap(field.get("baseType"))
            if pointer and self.node(ref).get("size") != str(size):
                return None
            if not field.get("name"):
                # An anonymous struct promotes its members. A union cannot
                # identify its active alternative from a byte offset.
                inner = self.node(ref)
                if inner.get("tag") != "DW_TAG_structure_type" or inner.get("size") != str(size):
                    return None
                continue
            path.append(field["name"])
            if not bits and not pointer:
                return path, ref
            inner = self.node(ref)
            if inner.get("tag") == "DW_TAG_array_type":
                element = self.array_element(inner, size, bits)
                if not element:
                    return None
                suffix, ref, bits = element
                path[-1] += suffix
                if not bits and not pointer:
                    return path, ref

    def typed_path(self, ty, indices):
        # Only use ordinals when every LLVM slot corresponds to one C member.
        # Explicit padding, packed bit fields and type-name collisions invalidate
        # this correspondence. Implicit padding is reflected in DWARF offsets.
        path, bits = [], 0
        for index in indices:
            refs = self.named.get(ty, [])
            layout = self.types.get(ty, "")
            if len(refs) != 1:
                return None
            if layout.startswith("<{") and layout.endswith("}>"):
                layout = layout[1:-1]
            if not layout.startswith("{") or not layout.endswith("}"):
                return None
            slots = [s.strip() for s in split_top(layout[1:-1])]
            fields = self.members(refs[0])
            if len(slots) != len(fields) or index >= len(fields):
                return None
            physical = self.abi.layout(ty)
            if physical and (self.node(refs[0]).get("size") != str(physical["size_bits"])
                             or [(m["offset_bits"], m["size_bits"]) for m in physical["members"]]
                             != [(o, n) for o, n, _ in fields]):
                return None
            end = 0
            for slot, (offset, size, field) in zip(slots, fields):
                if not size or offset < end or "DIFlagBitField" in field.get("flags", ""):
                    return None
                end = offset + size
                if slot == "ptr":
                    base = self.node(self.unwrap(field.get("baseType")))
                    if base.get("tag") != "DW_TAG_pointer_type":
                        return None
                elif slot.startswith("%struct."):
                    if self.named.get(slot) != [self.unwrap(field.get("baseType"))]:
                        return None
                elif slot != f"i{size}":
                    return None
            start, _, field = fields[index]
            if not field.get("name"):
                return None
            path.append(field["name"])
            bits += start
            ty = slots[index]
        return path, bits

    def annotate(self, body, blocks):
        bindings = None
        for _, instructions in blocks:
            for ins in instructions:
                if ins["op"] != "gep":
                    continue
                ty, steps = ins["elem"], ins["steps"]
                if ty == "i8" and len(steps) == 1 and steps[0][1].isdigit():
                    if bindings is None:
                        bindings, frames, locations = self.bindings(body)
                        loaded = self.loaded_bindings(blocks, bindings)
                    base = ins["base"]
                    ref = bindings.get(base, loaded.get(base))
                    via = "dbg_load" if base in loaded else "dbg"
                    if base in frames and (context := self.frame(locations.get(ins["result"]))):
                        key, scopes = context
                        if (entry := frames[base].get(key)) and scopes & entry[1]:
                            ref, via = entry[0], "dbg_frame"
                    name = self.node(ref).get("name")
                    bits = int(steps[0][1]) * 8
                    member = self.locate(ref, bits) if name and bits else None
                    if member:
                        ins["field"] = dict(struct=name, path=member[0], offset_bits=bits, via=via)
                elif (ty.startswith("%struct.") and len(steps) > 1
                      and all(t == "i32" and v.isdigit() for t, v in steps[1:])):
                    result = self.typed_path(ty, [int(v) for _, v in steps[1:]])
                    if result:
                        path, bits = result
                        ins["field"] = dict(struct=ty[8:], path=path, offset_bits=bits, via="type")


def parse_types(text):
    """Parse named composite type definitions (`%struct.foo = type { i32, ptr }`)."""
    out = []
    for line in text.split("\n"):
        m = TYPE_RE.match(line.strip())
        if m:
            out.append((m.group(1), m.group(2).strip()))
    return out


# LLVM separates tokens by any whitespace or comments.
LLVM_GAP = r"(?:\s|;[^\n]*\n|/\*(?:[^*]|\*(?!/))*\*/)"
# Strings and comments are consumed first, so their text declares nothing.
DATALAYOUT = re.compile(
    r'"[^"]*"|;[^\n]*|/\*(?:[^*]|\*(?!/))*\*/'
    rf'|(?<![\w$.%@!#-])(target{LLVM_GAP}+datalayout)(?![\w$.-])'
    rf'(?:{LLVM_GAP}*={LLVM_GAP}*"([^"]*)")?')


def datalayout_spec(text):
    """The declared layout: None if absent, False if it cannot be read."""
    spec = None
    if "datalayout" in text:
        for m in DATALAYOUT.finditer(text):
            if m[1]:
                # The last directive wins. Escapes are not decoded here.
                spec = False if m[2] is None or "\\" in m[2] else m[2]
    return spec


class DataLayout:
    """Fixed-size LLVM allocation layouts, in bits, scoped to one module."""

    def __init__(self, text, types):
        self.types = types
        self.cache = {}
        # LLVM DataLayout defaults, before the module's ABI overrides.
        self.integers = {1: 8, 8: 8, 16: 16, 32: 32, 64: 32}
        self.floats = {16: 16, 32: 32, 64: 64, 128: 128}
        self.pointers = {0: (64, 64)}
        self.non_integral = set()
        self.indexes = {0: 64}
        self.aggregate = 8
        spec = datalayout_spec(text)
        self.declared = spec is not None
        self.available = isinstance(spec, str)
        self.pointer_specs_known = spec is not False
        parts = spec.split("-") if self.available else []
        self.little_endian = "e" in parts
        for part in parts:
            if m := re.fullmatch(r"p(\d*):(\d+):(\d+)(?::\d+){0,2}", part):
                self.pointers[int(m[1] or 0)] = int(m[2]), int(m[3])
                parts = part.split(":")
                self.indexes[int(m[1] or 0)] = int(parts[4] if len(parts) == 5 else m[2])
            elif m := re.fullmatch(r"([if])(\d+):(\d+)(?::\d+)?", part):
                table = self.integers if m[1] == "i" else self.floats
                table[int(m[2])] = int(m[3])
            elif m := re.fullmatch(r"a:(\d+)(?::\d+)?", part):
                self.aggregate = max(8, int(m[1]))
            elif part.startswith("ni:"):
                self.non_integral.update(int(n) for n in part.split(":")[1:])
            elif part.startswith(("p", "i", "f", "a")):
                self.available = False
                if part.startswith("p"):
                    self.pointer_specs_known = False

    def word_gep(self, space):
        """Address arithmetic in `space` uses 64-bit pointers and indices."""
        return (self.pointer_specs_known
                and self.pointers.get(space, self.pointers[0])[0] == 64
                and self.indexes.get(space, self.indexes[0]) == 64)

    def layout(self, ty):
        if not self.available:
            return None
        if ty in self.cache:
            return self.cache[ty]
        # Iterative over the type graph so a deep chain of named records or
        # arrays does not hit the interpreter's recursion limit. A pending
        # type is marked `None`, so a cycle embedded by value stays
        # unresolved as before.
        stack = [(ty, "enter")]
        while stack:
            cur, stage, *rest = stack.pop()
            if stage == "enter":
                if cur in self.cache:
                    continue
                self.cache[cur] = None
                body = self.types.get(cur, cur)
                if m := re.fullmatch(r"\[(\d+) x (.+)\]", body):
                    stack.append((cur, "array", int(m[1]), m[2]))
                    stack.append((m[2], "enter"))
                elif (body.startswith("<{") and body.endswith("}>")
                      or body.startswith("{") and body.endswith("}")):
                    packed = body.startswith("<{")
                    inner = (body[2:-2] if packed else body[1:-1]).strip()
                    slots = [item.strip() for item in split_top(inner)] if inner else []
                    stack.append((cur, "record", packed, slots))
                    for slot in reversed(slots):
                        stack.append((slot, "enter"))
                else:
                    self.cache[cur] = self.scalar(body)
            elif stage == "array":
                count, elem = rest
                child = self.cache.get(elem)
                self.cache[cur] = (
                    dict(size_bits=count * child["size_bits"], align_bits=child["align_bits"])
                    if child else None)
            else:
                packed, slots = rest
                end, align = 0, 8 if packed else self.aggregate
                fields = []
                for slot in slots:
                    child = self.cache.get(slot)
                    if not child:
                        fields = None
                        break
                    if not packed:
                        align = max(align, child["align_bits"])
                        end = (end + child["align_bits"] - 1) // child["align_bits"] * child["align_bits"]
                    fields.append(dict(type_ref=slot, offset_bits=end, size_bits=child["size_bits"]))
                    end += child["size_bits"]
                if fields is None:
                    self.cache[cur] = None
                else:
                    self.cache[cur] = dict(
                        size_bits=(end + align - 1) // align * align, align_bits=align,
                        members=fields, packed=packed)
        return self.cache[ty]

    def scalar(self, ty):
        if m := re.fullmatch(r"i([1-9]\d*)", ty):
            size = int(m[1])
            width = min((k for k in self.integers if k >= size), default=max(self.integers))
            align = self.integers[width]
        elif m := re.fullmatch(r"ptr(?: addrspace\((\d+)\))?", ty):
            size, align = self.pointers.get(int(m[1] or 0), self.pointers[0])
        else:
            size = {"half": 16, "bfloat": 16, "float": 32, "double": 64,
                    "x86_fp80": 80, "fp128": 128, "ppc_fp128": 128}.get(ty)
            align = self.floats.get(size)
        if not size or not align or align < 8 or align & (align - 1):
            return None
        return dict(size_bits=(size + align - 1) // align * align, align_bits=align)

    def walk(self, ty, steps):
        """Follow one type path. Return `(stride, outer, inner, root)` in bits:
        the stride of the only register index, or None if all are constants;
        the constant part of the first index; the constant displacement inside
        the source element; and the size of that element. Struct members take
        constant indices. A register index on an array is not bounded."""
        if (not steps or self.indexes[0] != 64 or self.pointers[0][0] != 64
                or 0 in self.non_integral):
            return None
        root = self.layout(ty)
        if not root:
            return None
        stride, outer, inner = None, 0, 0
        for position, (index_ty, index) in enumerate(steps):
            if not re.fullmatch(r"i[1-9]\d*", index_ty):
                return None
            variable = index.startswith("%")
            if variable:
                if stride is not None or int(index_ty[1:]) > 64:
                    return None
                idx = None
            elif index.isdigit() and int(index).bit_length() < min(64, int(index_ty[1:])):
                idx = int(index)
            else:
                return None
            if not position:
                if variable:
                    stride = root["size_bits"]
                else:
                    outer = idx * root["size_bits"]
                continue
            layout = self.layout(ty)
            if not layout:
                return None
            if "members" in layout:
                if variable or index_ty != "i32" or idx >= len(layout["members"]):
                    return None
                field = layout["members"][idx]
                inner += field["offset_bits"]
                ty = field["type_ref"]
            elif m := re.fullmatch(r"\[(\d+) x (.+)\]", self.types.get(ty, ty)):
                ty = m[2]
                if variable:
                    stride = self.layout(ty)["size_bits"]
                elif idx < int(m[1]):
                    inner += idx * self.layout(ty)["size_bits"]
                else:
                    return None
            else:
                return None
        return stride, outer, inner, root["size_bits"]

    def fixed_gep(self, ty, steps):
        """Fold a constant aggregate path, including the outer allocation stride."""
        if not (path := self.walk(ty, steps)):
            return None
        stride, outer, inner, size = path
        total = outer + inner
        if stride is None and total % 8 == 0 and inner < size and total // 8 < 2**63:
            return total // 8
        return None

    def indexed_gep(self, ty, steps):
        """Split a path with one register index into `(stride, offset)` bytes.
        The address is `base + index * stride + offset`."""
        if not (path := self.walk(ty, steps)):
            return None
        stride, outer, inner, _ = path
        offset = outer + inner
        if (stride is None or stride % 8 or offset % 8
                or stride // 8 >= 2**63 or offset // 8 >= 2**63):
            return None
        return stride // 8, offset // 8


def iter_layouts(text):
    """Keep LLVM allocation slots distinct from source-level DWARF members."""
    types = {"%" + name: body for name, body in parse_types(text)}
    abi = DataLayout(text, types)
    for ref, body in types.items():
        yield dict(format="llvm", ref=ref, body=body, **(abi.layout(ref) or {}))
    if "!DI" not in text:
        return
    lines = text.splitlines()
    debug = DebugFields(lines)
    for line in lines:
        match = DEBUG_NODE.match(line)
        if not match or match[2] == "DILocalVariable":
            continue
        ref = match[1]
        node = debug.node(ref)
        record = dict(format="dwarf", ref=ref, kind=match[2])
        for key in ("name", "tag", "baseType", "encoding", "flags", "dwarfAddressSpace"):
            if key in node:
                record[key] = node[key]
        for key, out in (("size", "size_bits"), ("align", "align_bits")):
            if node.get(key, "").isdigit():
                record[out] = int(node[key])
        if node.get("tag") == "DW_TAG_structure_type":
            # Preserve each member's type reference, including qualified,
            # pointer and array types. Bit fields retain their metadata flags.
            record["members"] = [
                dict(name=field.get("name"), offset_bits=offset,
                     type_ref=field.get("baseType"), flags=field.get("flags"),
                     **({"size_bits": size} if "size" in field else {}))
                for offset, size, field in debug.members(ref)]
            elements = debug.elements.get(node.get("elements"))
            record["complete"] = (
                elements is not None and "size_bits" in record
                and len(record["members"]) == len([r for r in elements.split(",") if r.strip()])
                and all("size_bits" in field for field in record["members"])
                and "DIFlagFwdDecl" not in node.get("flags", ""))
        if node.get("tag") == "DW_TAG_array_type":
            ranges = debug.elements.get(node.get("elements"))
            record["counts"] = (None if ranges is None else
                                [debug.counts.get(ref.strip()) for ref in ranges.split(",")])
        yield record


def parse_ll(text, *, asm_rules=None):
    """Parse all defined functions of a textual LLVM IR module."""
    return list(iter_functions(text, asm_rules=asm_rules))


def declaration_tags(text):
    """Associate Clang BTF declaration annotations with DISubprogram IDs only."""
    if '!"btf_decl_tag"' not in text:
        return {}
    tags = dict(re.findall(rf'^(!\d+) = !\{{!"btf_decl_tag", !({QUOTED})\}}$', text, re.M))
    groups = {}
    for ref, items in re.findall(r'^(!\d+) = !\{(!\d+(?:, !\d+)*)\}$', text, re.M):
        values = [tags[item][1:-1] for item in items.split(", ") if item in tags]
        if values:
            groups[ref] = values
    result = {}
    for ref, body in re.findall(r'^(!\d+) = (?:distinct )?!DISubprogram\((.*)\)$', text, re.M):
        annotation = re.search(r'\bannotations: (!\d+)\b', re.sub(QUOTED, "", body))
        if annotation and annotation[1] in groups:
            result[ref] = groups[annotation[1]]
    return result


def repeated_returns(text):
    """Identify single-return callees, including trailing attribute groups.

    In a unit containing returns_twice, require a complete, unambiguous
    declaration or definition for each named call. Unknown targets (aliases,
    indirect calls and split declarations) retain the unit-wide exclusion.
    """
    if not re.search(r"\breturns_twice\b", text):
        return None
    groups = {m[1] for m in re.finditer(r"^[ \t]*attributes\s+#(\d+)\s*=\s*\{([^{}]*)\}[ \t]*$", text, re.M)
              if not re.search(r"\breturns_twice\b", m[2])}

    def repeated(body):
        return bool(re.search(r"\breturns_twice\b", body) or
                    any(n not in groups for n in re.findall(r"#(\d+)\b", body)))

    single = set()
    lines = [line for line in text.splitlines() if line.strip() and not line.lstrip().startswith(";")]
    for n, line in enumerate(lines):
        match = re.match(r"^(declare|define)\b[^@]*@([-\w.$]+)\(.*\)", line)
        if not match or repeated(line):
            continue
        if match[1] == "define":
            if not line.rstrip().endswith("{"):
                continue
        elif n + 1 < len(lines) and not re.match(
                r"^(?:declare\b|define\b|attributes\b|[@!])", lines[n + 1]):
            continue
        single.add(match[2])

    def excluded(fn):
        return (repeated(fn["header"]) or repeated("\n".join(fn["body"])) or
                any(i["op"] == "call" and i.get("callee") not in single
                    for _, _, i in instructions(fn)))

    return excluded


def scalar_copies(lines, stem):
    """Expose little-endian byte constants and two-word, non-atomic copies.

    Keep every load at its original site, even when stores may alias it.
    A vector with any use other than a matching store stays unresolved.
    """
    reg = r"%[-\w.$]+"
    pair = r"<(\d+) x i(8|16|32|64)>"
    load = re.compile(rf"({reg}) = load {pair}, ptr ({reg})(?:, align \d+)?")
    store = re.compile(rf"store {pair} ({reg}), ptr ({reg})(?:, align \d+)?")
    literal = re.compile(rf"store <(\d+) x i8> <(i8 -?\d+(?:, i8 -?\d+)*)>, ptr ({reg})(?:, align \d+)?")
    replacements, loaded = {}, {}
    for n, line in enumerate(lines):
        if " x i" not in line or semantic_attachments(line):
            continue
        text = strip_meta(line)
        if m := literal.fullmatch(text):
            data = bytes(int(v[3:]) % 256 for v in m[2].split(", "))
            if len(data) == int(m[1]) and len(data) in (1, 2, 4, 8):
                value = int.from_bytes(data, "little")
                replacements[n] = [f"  store i{8*len(data)} {value}, ptr {m[3]}, align 1"]
            continue
        tmp = f"{stem}copy.{n}"
        if m := load.fullmatch(text):
            src, count, bits, addr = m.groups()
            if int(count) * int(bits) != 128:
                continue
            loaded[src] = (count, bits, tmp)
            ops = [f"  {tmp}.{k} = load i64, ptr {ptr}, align 1"
                   for k, ptr in enumerate((addr, tmp))]
        elif m := store.fullmatch(text):
            count, bits, src, addr = m.groups()
            if src not in loaded or loaded[src][:2] != (count, bits):
                continue
            ops = [f"  store i64 {loaded[src][2]}.{k}, ptr {ptr}, align 1"
                   for k, ptr in enumerate((addr, tmp))]
        else:
            continue
        replacements[n] = [f"  {tmp} = getelementptr i8, ptr {addr}, i64 8", *ops]
    if loaded and any(v in loaded for n, line in enumerate(lines) if n not in replacements
                      and not line.strip().startswith(("#", ";")) for v in re.findall(reg, line)):
        return lines
    return [op for n, line in enumerate(lines) for op in replacements.get(n, [line])]


def explicit_addresses(lines, header, abi):
    """Expose constant address operands and positive inbounds strides in SSA.

    Only integral default-space pointers with a 64-bit index are eligible.
    For one positive signed displacement, unsigned offset wrap violates
    inbounds. Keep the GEP (including its provenance), returning poison on
    wrap. An unused poisoned pointer need not terminate the block.
    """
    if not (abi.available and integral_pointer(abi, 0) and abi.indexes[0] == 64):
        return lines
    stem = "%addr."
    source = header + "\n" + "\n".join(lines)
    while stem in source:
        stem += "."
    if abi.little_endian and " x i" in source:
        lines = scalar_copies(lines, stem)
    out = []
    for line in lines:
        text = line.strip()
        tmp = stem + str(len(out))
        if '"' not in text and ";" not in text:
            # Materialize only complete, directly consumed expressions.
            # Never hoist an operand out of a phi, select or another block.
            if re.match(r"^(?:%[-\w.$]+ = )?(?:load|store) ", text):
                match = re.search(r", ptr (getelementptr (inbounds )?\(i8, ptr (@[-\w.$]+), "
                                  r"i64 ([0-9]+)\))(?=,|$)", text)
                if match and int(match[4]) < 1 << 63:
                    out.append(f"  {tmp} = getelementptr {match[2] or ''}i8, ptr {match[3]}, i64 {match[4]}")
                    line = line.replace(match[1], tmp)
            elif re.match(r"^%[-\w.$]+ = (add|sub) (?:n[us]w )*i64 ", text):
                match = re.search(r", (ptrtoint \((ptr @[-\w.$]+ to i64)\))(?=,|$)", text)
                if match:
                    out.append(f"  {tmp} = ptrtoint {match[2]}")
                    line = line.replace(match[1], tmp)
        if " = getelementptr inbounds " in text and not text.startswith(";"):
            ins = parse_one_insn(text, abi=abi)
            if (ins and ins["op"] == "gep" and not ins.get("addrspace") and not ins.get("vector")
                    and ins["base"].startswith("%") and ins["result"] and len(ins["steps"]) == 1
                    and not text.endswith(",")
                    and ins["elem"] in ("i8", "i16", "i32", "i64", "ptr")
                    and (abi.fixed_gep(ins["elem"], ins["steps"]) or 0) > 0):
                dst, base = ins["result"], ins["base"]
                out.extend([line.replace(dst, tmp, 1),
                            f"  {tmp}.lo = ptrtoint ptr {base} to i64",
                            f"  {tmp}.hi = ptrtoint ptr {tmp} to i64",
                            f"  {tmp}.ok = icmp ult i64 {tmp}.lo, {tmp}.hi",
                            f"  {dst} = select i1 {tmp}.ok, ptr {tmp}, ptr poison"])
                continue
        out.append(line)
    return out


def iter_functions(text, *, asm_rules=None, expand_addresses=False):
    """Yield one function at a time for streaming exports."""
    target = TRIPLE.search(text)
    triple = target[1] if target else ""
    lines = text.split("\n")
    i = 0
    n = len(lines)
    debug = DebugFields(lines) if "!DICompositeType(" in text else None
    callees = callee_sets(text)
    ranges = intrinsic_ranges(text)
    promises = declared_promises(text)
    tags = declaration_tags(text)
    module_types = {"%" + name: body for name, body in parse_types(text)}
    abi = DataLayout(text, module_types)
    widths = {space: size for space, (size, _) in abi.pointers.items()} if abi.available else {}
    widths.update(dict.fromkeys(abi.non_integral))
    while i < n:
        line = lines[i]
        if line.startswith("define "):
            m = DEF_RE.match(line)
            if not m:
                # longer header with attrs after {, or params span
                m2 = re.search(r'@([A-Za-z0-9_.$]+)\((.*)\)', line)
                name = m2.group(1) if m2 else None
                params = m2.group(2) if m2 else ""
                ret = line
            else:
                ret, name, params = line, m.group(2), m.group(3)
            j = i + 1
            body = []
            while j < n and not lines[j].startswith("}"):
                body.append(lines[j])
                j += 1
            if j == n:
                raise ValueError(f"unterminated LLVM function: {name}")
            # parameters: name list and types
            ptypes = []
            pnames = []
            next_slot = 0
            if params.strip():
                for piece in split_top(params):
                    piece = strip_attrs(piece)
                    ty, k = read_ty(piece, 0)
                    vp = strip_attrs(piece[k:].strip())
                    vm = re.match(rf"^([%@]{SYMBOL})", vp)
                    ptypes.append(str(ty))
                    if piece == "...":
                        pnames.append("")
                    elif vm:
                        pnames.append(vm.group(1))
                        if vm[1].startswith("%") and vm[1][1:].isdigit():
                            next_slot = int(vm[1][1:]) + 1
                    else:
                        # An omitted fixed formal is an unnamed SSA value and
                        # takes the next numbered slot, which is also how
                        # references inside the body spell it.
                        pnames.append(f"%{next_slot}")
                        next_slot += 1
            if expand_addresses:
                body = explicit_addresses(body, line, abi)
            blocks = parse_fn_body(body, triple, callees, abi=abi, first_slot=next_slot)
            for _, block in blocks:
                for ins in block:
                    if ins["op"] == "alloca" and "ty" in ins:
                        source = ins["ty"]
                        ins["ty"] = resolve_alloca_ty(source, module_types)
                        if not alloca_extent_agrees(source, ins["ty"], module_types, abi):
                            ins["unsupported_alloca_layout"] = True
            for _, block in blocks:
                for ins in block:
                    if ranges and ins.get("callee") in ranges:
                        ins.setdefault("call_ranges", []).extend(ranges[ins["callee"]])
                    if found := promises.get(ins.get("callee")):
                        ins.setdefault("ret_promises", []).extend(found)
                    if ins["op"] == "gep" and not abi.word_gep(ins.get("addrspace", 0)):
                        ins["unsupported_index_width"] = True
                    if (ins["op"] == "gep" and ins.get("addrspace")
                            and (not abi.available or ins["addrspace"] in abi.non_integral)):
                        # A nonzero, non-integral address space has no
                        # checked word model: pointer offsets need not
                        # be byte offsets. The scalar and aggregate
                        # paths below must not emit a plain `Instr.gep`.
                        ins["unsupported_addrspace"] = True
                    if ins["op"] == "gep" and ins["elem"].startswith(("%", "{", "<", "[")):
                        if ins.get("addrspace"):
                            ins["byte_offset"] = None
                            continue
                        ins["byte_offset"] = abi.fixed_gep(ins["elem"], ins["steps"])
                        if (ins["byte_offset"] is None
                                and (path := abi.indexed_gep(ins["elem"], ins["steps"]))):
                            if len(ins["steps"]) == 1:
                                ins["stride_bytes"] = path[0]
                            else:
                                ins["indexed"] = list(path)
                    if ins["op"] == "icmp" and (ptr := PTR_TYPE.fullmatch(ins["ty"])):
                        space = int(ptr[1] or 0)
                        if not integral_pointer(abi, space):
                            ins["unsupported_ptr_layout"] = True
                    if ins["op"] in ("ptrtoint", "inttoptr") and abi.available:
                        ptr, integer = ((ins["from"], ins["to"]) if ins["op"] == "ptrtoint"
                                        else (ins["to"], ins["from"]))
                        if (ptr == "ptr" and abi.pointers[0][0] == 64 and 0 not in abi.non_integral
                                and re.fullmatch(r"i[1-9]\d*", integer) and int(integer[1:]) <= 64):
                            ins["pointer_bits"] = 64
            # LLVM numbers an unnamed entry after the unnamed arguments.
            # Phi nodes keep the first block's LLVM name in the AST and have
            # it translated to "entry" at emission.
            first = next((s for line_ in body if (s := line_.strip())
                          and not s.startswith((";", "#"))), "")
            entry_slot = None if LABEL_RE.match(first) else f"%{next_slot}"
            resolve_block_labels(blocks, entry_slot)
            entry_slot = name_entry_block(blocks, entry_slot)
            if asm_rules:
                for _, block in blocks:
                    for ins in block:
                        if "site" in ins:
                            site = ins["site"]
                            site["kind"] = selected_kind(asm_selector(site), asm_rules)
            if debug:
                debug.annotate(body, blocks)
            # return type: first type token after linkage/calling-convention keywords
            ret_ty = "void"
            pre = line[:line.find("@" + (name or ""))]
            pre = re.sub(r"^define\s+", "", pre)
            for _ in range(8):
                pre2 = re.sub(r"^(dso_local|local_unnamed_addr|internal|private|global|weak|"
                              r"linkonce_odr|hidden|protected|available_externally|fastcc|ccc|"
                              r"coldcc|fastcallcc|cc[0-9]+|dllimport|dllexport)\s+", "", pre)
                if pre2 == pre:
                    break
                pre = pre2
            found = result_promises(pre)
            pre = strip_attrs(pre)
            rt, _ = read_ty(pre, 0)
            ret_ty = str(rt) if rt else "void"
            debug_id = re.search(r"!dbg (!\d+)\b", re.sub(QUOTED, "", line)) if tags else None
            yield {"name": name, "header": line, "body": body, "blocks": blocks,
                   "pointer_widths": widths, "btf_decl_tags": tags.get(debug_id[1], []) if debug_id else [],
                   "ptypes": ptypes, "pnames": pnames, "ret": ret_ty, "entry_slot": entry_slot,
                   **({"ret_promises": found} if found else {})}
            i = j + 1
            continue
        i += 1


def canon_fn(fn):
    """Stable canonical text of a function's SSA body for hashing.

    Operands keep their LLVM names: numbering them by first use would give
    `ret %a` and `ret %b` the same text. The first line binds the parameters
    by position.
    """
    out = [json.dumps([fn.get("ptypes", []), fn.get("pnames", [])])]
    if "ret_promises" in fn:
        out.append(json.dumps(fn["ret_promises"]))
    for lbl, insns in fn["blocks"]:
        out.append(f"{lbl}:")
        for ins in insns:
            if ins is None:
                continue
            out.append(canon_insn(ins))
    return "\n".join(out)


def canon_insn(ins):
    op = ins.get("op")
    if op == "alloca" and "ty" in ins:
        # Type and count are part of the canonical form: `alloca i32, i64 0`
        # and `alloca i8, i64 64` allocate different storage.
        return (f"{ins['result']} = alloca {ins.get('ty')}"
                + (f", {ins.get('count_ty', 'i64')} {ins.get('count')}"
                   if ins.get("count") else "")
                + (f", align {ins['align']}" if ins.get("align") else "")
                + (", unsupported layout" if ins.get("unsupported_alloca_layout") else "")
                + (f", unsupported form {ins['unsupported_alloca_form']}"
                   if ins.get("unsupported_alloca_form") else ""))
    if ("pointer_bits" in ins or "stride_bytes" in ins or "indexed" in ins or "site" in ins or ins.get("indirect") or "checked" in ins
            or "call_ranges" in ins or "ret_promises" in ins or "bundles" in ins or "unsupported_index_width" in ins or "unsupported_addrspace" in ins or (op in ("extractvalue", "insertvalue") and "idx" in ins)):
        return json.dumps(ins, sort_keys=True, separators=(",", ":"))
    if op == "extram" or "raw" in ins:
        if "targets" in ins:
            # An `indirectbr` the replay cannot follow still names the
            # address and every destination its fingerprint must record.
            return (f"{ins.get('result')} = indirectbr {ins['addr']} "
                    + "[" + ", ".join(f"label {t}" for t in ins["targets"]) + "]")
        d = dict(ins)
        d.pop("raw", None)
        if op in ("load", "store"):
            pass
        else:
            return f"{ins.get('result')} = ?:{op}"
    if op in ("br",):
        return f"{ins['result']} = br {ins['target']}"
    if op == "cbr":
        return f"{ins['result']} = cbr {ins['cond']} {ins['t']} {ins['f']}"
    if op == "ret":
        if ins.get("v") is None:
            return f"{ins['result']} = ret void"
        ty = ins.get("ty")
        return f"{ins['result']} = ret {ty} {ins['v']}" if ty else f"{ins['result']} = ret {ins['v']}"
    if op == "unreachable":
        return "unreachable"
    if op == "switch":
        cs = ",".join(f"{c}->{t}" for c, t in ins["cases"])
        return f"switch {ins['ty']} {ins['v']} {ins['default']} [{cs}]"
    if op in ("binop", "add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "sdiv", "urem", "srem"):
        fl = ins.get("flags", {})
        fs = "".join(k for k in ("nsw", "nuw", "exact", "disjoint") if fl.get(k))
        return f"{ins['result']} = {op} {fs} {ins.get('ty')} {ins['lhs']} {ins['rhs']}"
    if op == "icmp":
        flag = "samesign " if ins.get("samesign") else ""
        return f"{ins['result']} = icmp {flag}{ins['pred']} {ins.get('ty')} {ins['lhs']} {ins['rhs']}"
    if op == "select":
        return f"{ins['result']} = select {ins.get('ty')} {ins['cond']} {ins['t']} {ins['f']}"
    if op == "gep":
        st = ",".join(f"{ty}:{v}" for ty, v in ins.get('steps', []))
        if "byte_offset" in ins:
            st += f" byte_offset={ins['byte_offset']}"
        return f"{ins['result']} = gep {ins.get('elem')} {ins['base']} {st}"
    if op == "phi":
        inc = ",".join(f"{v}:{l}" for v, l in ins.get("incoming", []))
        return f"{ins['result']} = phi {ins.get('ty')} [{inc}]"
    if op in ("call",):
        return f"{ins['result']} = call {ins.get('callee')}({','.join(ins.get('args', []))})"
    if op == "callbr":
        return f"{ins['result']} = callbr {ins.get('callee')} -> {ins['t']} {ins.get('other')}"
    if op in ("zext", "sext", "trunc", "bitcast", "inttoptr", "ptrtoint", "addrspacecast"):
        fs = "".join(k + " " for k in ("nsw", "nuw", "nneg") if ins.get("flags", {}).get(k))
        return f"{ins['result']} = {op} {fs}{ins.get('from')}->{ins.get('to')} {ins.get('v')}"
    if op == "freeze":
        return f"{ins['result']} = freeze {ins['ty']} {ins.get('v')}"
    if op in ("load", "store"):
        return f"{ins['result']} = {op} {ins.get('raw')}"
    if op in ("extractvalue", "insertvalue"):
        return f"{ins['result']} = {op} {ins.get('raw')}"
    return f"{ins.get('result')} = {op}"


def lean_str(x):
    if x is None:
        return "none"
    return "some " + json.dumps(str(x))


def lean_list(xs):
    return "[" + ", ".join(xs) + "]"


def lean_ty(x):
    if x is None:
        return "Ty.void"
    x = str(x).strip()
    if x == "ptr":
        return "Ty.ptr"
    if x == "void":
        return "Ty.void"
    if x.startswith("i") and x[1:].isdigit():
        return f"(Ty.i {x[1:]})"
    if x.startswith("{"):
        return "Ty.ptr"
    if x.startswith("["):
        return "Ty.ptr"
    if x.startswith("<"):
        return "Ty.ptr"
    return "Ty.ptr"


def lean_alloca_ty(x):
    """Lean `Ty` for an allocation element, or None when it cannot be sized.

    Integers and pointers size directly; arrays become `Ty.arr` and literal
    aggregates `Ty.agg`. Named types are expanded by `iter_functions`, so a
    remaining `%…` (opaque, forward-declared or recursive) has no usable
    allocation. Vectors and float spellings fall back to `Ty.ptr` in
    `lean_ty` for loads/stores, but an allocation of them must not silently
    become one pointer element.

    Iterative: the resolved form of a deep named-type chain is a deeply
    nested string, and the recursive form overflowed the stack on it.
    """
    if not isinstance(x, str) or not x:
        return None
    stack = [("eval", x.strip())]
    results = []
    while stack:
        action = stack.pop()
        if action[0] == "array":
            inner = results.pop()
            results.append(f"(Ty.arr {int(action[1])} {inner})" if inner else None)
        elif action[0] == "record":
            parts = [results.pop() for _ in range(action[1])][::-1]
            results.append(f"(Ty.agg [{', '.join(parts)}])" if parts and all(parts) else None)
        else:
            payload = action[1]
            if payload == "ptr" or re.fullmatch(r"i[1-9]\d*", payload):
                results.append(lean_ty(payload))
            elif m := re.fullmatch(r"\[(\d+) x (.+)\]", payload, re.S):
                stack.append(("array", m[1]))
                stack.append(("eval", m[2]))
            elif payload.startswith("{") and payload.endswith("}"):
                fields = split_top(payload[1:-1]) if payload[1:-1].strip() else []
                stack.append(("record", len(fields)))
                for f in reversed(fields):
                    stack.append(("eval", f.strip()))
            else:
                results.append(None)
    return results[0]


# The fixed layout of `Solver.Llvm.allocSize`, written as an LLVM data layout.
MODELED_LAYOUT = 'target datalayout = "e-i64:64-i128:128"'


def alloca_extent_agrees(source, resolved, types, abi):
    """Whether the model gives an allocation element the module's stride.

    A declared layout that cannot be read admits only byte-sized elements,
    whose stride no layout changes. Without any declared layout there is no
    source stride to compare, so named types nested in an array or record stay
    unresolved.
    """
    if lean_alloca_ty(resolved) is None:
        return True  # Already unresolved at emission.
    if not abi.available:
        if abi.declared:
            return bool(re.fullmatch(r"(?:\[\d+ x )*i[1-8]\]*", resolved))
        return not has_nested_name(source, types)
    actual = abi.layout(resolved)
    modeled = DataLayout(MODELED_LAYOUT, {}).layout(resolved)
    return bool(actual and modeled and actual["size_bits"] == modeled["size_bits"])


# LLVM names cannot spell this register, so reading it has no result.
UNSUPPORTED = '(Val.reg "<unsupported>")'


def lean_val(x, bits=64):
    if x is None:
        return "Val.undef"
    if isinstance(x, tuple):
        x = x[0]
    x = str(x).strip()
    if mreg := re.match(rf"^%({SYMBOL})", x):
        return f"(Val.reg {json.dumps(mreg.group(1))})"
    if x.startswith("@"):
        return f"(Val.glob {json.dumps(x[1:])})"
    # Operand splitting may drop the closing parenthesis.
    if mconst := re.fullmatch(rf"ptrtoint \(ptr @({SYMBOL}) to i64\)?", x):
        return f"(Val.globAddr {json.dumps(mconst[1])})"
    if x in ("null", "zeroinitializer"):
        return "Val.null"
    if x == "undef":
        return "Val.undef"
    if x == "poison":
        return "Val.poison"
    if x in ("true", "false"):
        return f"(Val.int {bits} {1 if x == 'true' else 0})"
    # The word evaluator has no floating-point values.
    if re.match(FP_LITERAL, x):
        return UNSIZED
    mnum = re.match(r"^(-?[0-9]+)\b", x)
    if mnum:
        return f"(Val.int {bits} ({int(mnum.group(1), 0)}))"
    # Metadata arguments annotate a call and carry no run-time value.
    if x.startswith("metadata "):
        return "Val.undef"
    # Val.undef evaluates to zero, which an unread expression need not equal.
    return UNSUPPORTED


def iw(ty, default=64):
    ty = str(ty or "").strip()
    if ty.startswith("i") and ty[1:].isdigit():
        return ty[1:]
    return str(default)


def icmp_operands(ins):
    """Return scalar operands as read by the evaluator, or reject the comparison."""
    ty = ins["ty"]
    if re.fullmatch(r"i[1-9]\d*", ty):
        return ins["lhs"], ins["rhs"]
    if not PTR_TYPE.fullmatch(ty) or ins.get("unsupported_ptr_layout"):
        return None
    values = tuple(pointer_operand(ty, ins[key]) for key in ("lhs", "rhs"))
    return None if None in values else values


def instructions(fn):
    for block, insns in fn["blocks"]:
        for index, ins in enumerate(insns):
            yield block, index, ins


def asm_sites(fn):
    for block, index, ins in instructions(fn):
        if "site" in ins:
            op = ins.get("call_op", ins["op"])
            successors = [ins["t"], *ins["other"]] if op == "callbr" else []
            yield {"block": block, "index": index, "result": ins["result"],
                   "successors": successors, **ins["site"]}


def lean_site(site):
    fields = [f"{key} := {json.dumps(value)}" for key, value in site.items()
              if key not in ("kind", "result")]
    fields.append(f"kind := .{site['kind']}")
    fields.append(f"result := {lean_str(site['result'])}")
    return "{ " + ", ".join(fields) + " }"


def lean_arg(value, ty):
    """A call argument. The evaluator reads all 64 bits of a literal, so a
    negative one is written as the word of its declared width."""
    bits = int(iw(ty))
    if bits <= 64 and re.fullmatch(r"-?\d+", value):
        value = str(int(value) % (1 << bits))
    return lean_val(value, bits)


def asm_return(site):
    """The return type of an inline-assembly call. It is `void` exactly when
    the call has no output, whether or not a result name is written."""
    return strip_attrs(site["signature"])


def lean_asm_call(ins):
    site = ins["site"]
    args = [lean_arg(value, read_ty(operand, 0)[0])
            for value, operand in zip(ins["args"], site["operands"])]
    ty = asm_return(site)
    if ty.startswith("{") and ty.endswith("}"):
        ret = "some (Ty.agg " + lean_list(lean_ty(t) for t in split_top(ty[1:-1])) + ")"
    else:
        ret = "none" if ty == "void" else "some " + lean_ty(ty)
    return (f"{{ callee := Callee.asm {json.dumps(site['text'])} "
            f"{str(ins['sideeffect']).lower()}, args := {lean_list(args)}, ret := {ret} }}")


def assumption(ins):
    """A direct `llvm.assume` call."""
    return not ins["indirect"] and ins.get("callee") == "llvm.assume"


MEMORY_INTRINSIC = re.compile(
    r"llvm\.(?:(memset)(?:\.inline)?\.p0|(?:memcpy(?:\.inline)?|memmove)\.p0\.p0)\.(i32|i64)")


def mistyped_memory_call(ins):
    """A byte-modeled memory intrinsic whose declared operand types differ
    from its overload. The emitted operands no longer carry a register's
    type, so this is the last place to see them. The evaluator itself
    rejects a wrong argument count."""
    match = not ins["indirect"] and MEMORY_INTRINSIC.fullmatch(ins["callee"])
    if not match or len(ins["arg_tys"]) != 4:
        return False
    types = ["ptr" if ty == "ptr addrspace(0)" else ty for ty in ins["arg_tys"]]
    return types != ["ptr", "i8" if match[1] else "ptr", match[2], "i1"]


def lean_call(ins):
    if ins["indirect"]:
        callee = f"Callee.indirect {lean_val(ins['operand'])}"
    else:
        callee = f"Callee.fn {json.dumps(ins['callee'])}"
    args = lean_list(map(lean_arg, ins["args"], ins["arg_tys"]))
    # Void, pointer and aggregate returns keep the one-word default.
    ret = "none" if ins["op"] == "callbr" else "some " + lean_ty(ins.get("ret_ty", "i64"))
    return f"{{ callee := {callee}, args := {args}, ret := {ret} }}"


# `lean_val` reads a prefix, so a stored value must be one of these in full.
# A global's address is omitted: an 8-byte store drops its block number.
STORED = rf"%{SYMBOL}|-?[0-9]+|null|zeroinitializer|undef|poison|true|false"


def memory_operands(raw):
    """Return the type, stored value and address of a load or store, if read."""
    kind, _, body = raw.partition(" ")
    body = re.sub(r"^(?:\s*(?:atomic|volatile)\b)*\s*", "", body)
    parts = [part.strip() for part in split_top(body)]
    # LLVM accepts any whitespace between `ptr` and its operand.
    ptr_match = re.match(r"ptr\s+(.+)$", parts[1]) if len(parts) >= 2 else None
    if ptr_match is None:
        return None
    address = ptr_match.group(1).strip()
    # The scalar replay does not model ordering. Loads drop it; ordered stores
    # stay unread.
    suffix = r'(?:\s+syncscope\("[^"]*"\))?\s+(?:unordered|monotonic|acquire|release|seq_cst)$'
    if kind == "load":
        return parts[0], None, re.sub(suffix, "", address)
    if re.search(suffix, address):
        return None
    ty, end = read_ty(parts[0], 0)
    return ty, parts[0][end:].strip(), address

def lanewise(ins):
    """True when the operation computes one value per vector lane."""
    if ins.get("vector"):
        return True
    key = {"zext": "from", "sext": "from", "trunc": "from",
           "ptrtoint": "from", "inttoptr": "from"}.get(ins.get("op"), "ty")
    return (ins.get("op") in ("add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr",
                              "udiv", "sdiv", "urem", "srem", "zext", "sext", "trunc",
                              "ptrtoint", "inttoptr")
            and str(ins.get(key, "")).startswith("<"))


# `lean_ty` sizes only these. Every other type would become an 8-byte pointer.
SIZED = r"(?:i[1-9]\d*|ptr)"
SIZED_ACCESS = re.compile(
    rf"(?:load|store)(?:\s+(?:atomic|volatile))*\s+{SIZED}(?![\w(]|\s+addrspace\b)")
# No emitted instruction defines this register, so reading it has no result.
UNSIZED = '(Val.reg "<unsized>")'


# The same for a lane-wise operation.
VECTOR = '(Val.reg "<vector>")'


def unresolved(definition):
    """True when an emitted function reads an operand the lowering left open.

    The model faults there while LLVM may continue, so a bound on the model's
    steps says nothing about the function. A call that leaves the function
    resumes whatever its operands are, so those are not read.
    """
    text = EXTERNAL_CALL.sub("", definition)
    return any(marker in text for marker in (UNSUPPORTED, UNSIZED, VECTOR))


# Intrinsics may run inside the model, so their operands stay.
EXTERNAL_CALL = re.compile(r'\{ callee := Callee\.(?!fn "llvm\.)[^\n]*?, ret := ')

# The emitter writes an unsupported instruction as `Instr.extram "..." ...`
# in a body slot. A register or string literal can spell the same text
# (`Val.reg "Instr.extram"`), so the constructor needs a whitespace
# boundary and must not be quoted. A quoted LLVM name may itself contain
# spaces (`%"keep Instr.extram here"`), so scan past string literals
# instead of trusting a single preceding character.
EXTRAM = re.compile(r'(?<![\w."\'\'])Instr\.extram\s')
STRING_LITERAL = re.compile(r'"(?:\\.|[^"\\])*"')
ESCAPED_QUOTE = re.compile(r'\\"')


def _outside_strings(text):
    """`text` with every string literal blanked, keeping offsets."""
    return STRING_LITERAL.sub(lambda m: " " * len(m.group(0)), text)


def open_operand(definition):
    """True when a body holds an operand that only the step sweep admits.

    Consumers whose checkers do not cover constant global addresses yet
    refuse them together with unsupported operands.
    """
    return UNSUPPORTED in definition or "(Val.globAddr " in definition


def has_extram(definition):
    """True when an emitted body actually uses the `Instr.extram` constructor.

    Identifiers and string literals spelling `Instr.extram` do not count.
    """
    # `json.dumps` escapes a quoted name's inner quotes as `\"`, which the
    # literal regex would take for the end of the string. Unescape that
    # pair to a bare quote, then blank every string literal as one unit.
    definition = definition.replace('\\\\"', '"')
    return EXTRAM.search(_outside_strings(definition)) is not None


def emit_insn(ins, entry_slot=None):
    r = ins.get("result")
    res = "some " + json.dumps(r[1:]) if r and r.startswith("%") else "none"
    op = ins.get("op")
    if lanewise(ins):
        # The evaluator holds one word per register. No emitted instruction
        # defines this operand, so the operation has no result.
        body = f"Instr.freeze (Ty.i 1) {VECTOR}"
    elif op in ("add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "sdiv", "urem", "srem"):
        fl = ins.get("flags", {})
        w = iw(ins.get("ty"), 32)
        f = (f"{{ nsw := {str(fl.get('nsw', False)).lower()}, "
             f"nuw := {str(fl.get('nuw', False)).lower()}, "
             f"exact := {str(fl.get('exact', False)).lower()}"
             + (", disjoint := true" if fl.get("disjoint") else "") + " }")
        body = f"Instr.binop (BinOp.{op}) {f} {w} {lean_val(ins.get('lhs'), w)} {lean_val(ins.get('rhs'), w)}"
    elif op == "icmp":
        operands = icmp_operands(ins)
        # The sign of a packed pointer word is not the sign of its address.
        if operands is None or ins.get("samesign") and PTR_TYPE.fullmatch(ins["ty"]):
            body = 'Instr.extram "unsupported comparison" 0 Val.poison Val.poison'
        else:
            w = iw(ins["ty"])
            ty = "IcmpType.ptr" if PTR_TYPE.fullmatch(ins["ty"]) else w
            lhs, rhs = (lean_val(v, w) for v in operands)
            ctor = "icmpSameSign" if ins.get("samesign") else "icmp"
            body = f"Instr.{ctor} (IcmpPred.{ins['pred']}) {ty} {lhs} {rhs}"
    elif op == "select":
        body = (f"Instr.select {lean_val(ins.get('cond'), 1)} "
                f"{lean_ty(ins.get('ty'))} {lean_val(ins.get('t'))} {lean_val(ins.get('f'))}")
    elif op in ("zext", "sext", "trunc"):
        body = (f"Instr.{op} {iw(ins.get('from'), 32)} {iw(ins.get('to'), 32)} "
                f"{lean_val(ins.get('v'), iw(ins.get('from'), 32))}")
        if op == "zext" and ins.get("flags", {}).get("nneg"):
            body += " true"
        if op == "trunc" and ins.get("flags"):
            flags = ", ".join(f"{k} := true" for k in ("nsw", "nuw") if ins["flags"].get(k))
            body += f" {{ {flags} }}"
    elif op in ("load", "store") and not SIZED_ACCESS.match(ins.get("raw", "")):
        body = (f"Instr.load (Ty.i 8) {UNSIZED} 0" if op == "load"
                else f"Instr.store (Ty.i 8) {UNSIZED} {UNSIZED} 0")
    elif ins.get("unsupported_index_width"):
        # A narrower index wraps inside the low bits of the address; the word
        # evaluator would carry into the high bits. No receipt may read this.
        body = f'Instr.extram "unsupported index width" 0 {UNSUPPORTED} Val.poison'
    elif ins.get("unsupported_addrspace"):
        # A nonzero, non-integral address space has no checked word model;
        # the base keeps its own register but no receipt may read this.
        body = f'Instr.extram "unsupported address space" 0 {UNSUPPORTED} Val.poison'
    elif (op == "gep" and not {"byte_offset", "stride_bytes"} & ins.keys()
          and not re.fullmatch(SIZED, ins.get("elem", ""))):
        body = f"Instr.gep (Ty.i 8) {UNSIZED} []"
    elif op == "ptrtoint" and "pointer_bits" in ins:
        # Only a flat word has an integer address; `zext` would keep the
        # low bits of a block-tagged pointer instead.
        body = f"Instr.ptrtoint {iw(ins.get('to'), 64)} {lean_val(ins['v'], 64)}"
    elif "pointer_bits" in ins:
        # The scalar evaluator represents integral pointers as packed words.
        src, dst = (int(iw(ins[k], ins["pointer_bits"])) for k in ("from", "to"))
        cast = "trunc" if src > dst else "zext"
        body = f"Instr.{cast} {src} {dst} {lean_val(ins['v'], src)}"
    elif op == "gep" and "stride_bytes" in ins:
        ty, idx = ins["steps"][0]
        body = (f"Instr.gep (Ty.arr {ins['stride_bytes']} (Ty.i 8)) {lean_val(ins['base'])} "
                f"[{{ ty := {lean_ty(ty)}, value := {lean_val(idx, iw(ty))} }}]")
    elif op == "gep" and "byte_offset" in ins:
        # An unresolved aggregate is not a pointer-sized stride.
        offset = ins["byte_offset"]
        if offset is None and "indexed" in ins:
            # A byte-array source element scales the register index by the
            # stride. The second index then adds the constant displacement.
            stride, offset = ins["indexed"]
            ty, idx = next(step for step in ins["steps"] if step[1].startswith("%"))
            body = (f"Instr.gep (Ty.arr {stride} (Ty.i 8)) {lean_val(ins['base'])} "
                    f"[{{ ty := {lean_ty(ty)}, value := {lean_val(idx, iw(ty))} }}, "
                    f"{{ ty := Ty.i 64, value := Val.int 64 {offset} }}]")
        elif offset is None:
            body = 'Instr.extram "unresolved aggregate" 0 Val.undef Val.undef'
        else:
            body = (f"Instr.gep (Ty.i 8) {lean_val(ins['base'])} "
                    f"[{{ ty := Ty.i 64, value := Val.int 64 {offset} }}]")
    elif op == "gep":
        steps = []
        for ty, v in ins.get("steps", []):
            steps.append(f"{{ ty := {lean_ty(ty)}, value := {lean_val(v, iw(ty, 64))} }}")
        body = (f"Instr.gep {lean_ty(ins.get('elem'))} {lean_val(ins.get('base'))} "
                f"[{', '.join(steps)}]")
    elif op == "load":
        operands = memory_operands(ins.get("raw", ""))
        # An unparsed load has no established width or address, so inventing
        # an 8-byte `undef` load would model a different access. The
        # extractor's parser accepts spellings `llvm-as` rejects (a bare
        # `ptr`, `nontemporal`), so the unparsed case is reachable.
        if operands is None or lean_val(operands[2]) == UNSUPPORTED:
            body = 'Instr.extram "unparsed load" 0 Val.undef Val.undef'
        else:
            ty, _, ptr = operands
            body = f"Instr.load {lean_ty(ty)} {lean_val(ptr)} 0"
    elif op == "store":
        operands = memory_operands(ins.get("raw", ""))
        # Address and value `undef` give an unread store no result.
        if (operands is None or not re.fullmatch(STORED, operands[1])
                or lean_val(operands[2]) == UNSUPPORTED):
            operands = "i64", "undef", "undef"
        ty, value, ptr = operands
        body = f"Instr.store {lean_ty(ty)} {lean_val(ptr)} {lean_val(value)} 0"
    elif op == "alloca":
        if ins.get("unsupported_alloca_form"):
            # A modifier, address space or tail the word model does not
            # represent changes where the block lives; refuse rather
            # than emit an ordinary stack allocation.
            body = 'Instr.extram "unsupported alloca form" 0 Val.undef Val.undef'
        elif (elem := lean_alloca_ty(ins.get("ty"))) is None or ins.get("unsupported_alloca_layout"):
            # Unresolved, opaque, recursive or vector element type: no usable
            # pointer, rather than a guessed 8-byte allocation.
            body = 'Instr.extram "unresolved alloca type" 0 Val.undef Val.undef'
        else:
            count = ins.get("count")
            width = re.fullmatch(r"i([1-9]\d*)", ins.get("count_ty", "i64"))
            bits = int(width[1]) if width else None
            if count is None:
                c = "none"
            elif bits and re.fullmatch(r"-?\d+", count):
                n = int(count)
                c = f"(some (Val.int {bits} {n if n >= 0 else f'({n})'}))"
            elif bits and re.fullmatch(rf"%{SYMBOL}", count):
                c = f"(some {lean_val(count)})"
            else:
                body = 'Instr.extram "unresolved alloca count" 0 Val.undef Val.undef'
                c = None
            if c is not None:
                body = f"Instr.alloca {elem} {c}"
                if count is not None and bits != 64:
                    body += f" {bits}"
    elif op == "phi":
        incs = ", ".join(
            f"({lean_val(v)}, {json.dumps('entry' if lbl == entry_slot else lbl.lstrip('%'))})"
            for v, lbl in ins.get("incoming", []))
        body = f"Instr.phi {lean_ty(ins.get('ty'))} [{incs}]"
    elif op == "freeze":
        body = f"Instr.freeze {lean_ty(ins['ty'])} {lean_val(ins.get('v'), iw(ins['ty']))}"
    elif op == "call" and "checked" in ins:
        arithmetic, signed, bits = ins["checked"]
        x, y = (lean_val(a, bits) for a in ins["args"])
        body = f"Instr.checked .{arithmetic} {str(signed).lower()} {bits} {x} {y}"
    elif op == "extractvalue" and "idx" in ins:
        body = f"Instr.extractvalue {lean_val(ins['v'])} {ins['idx']}"
    elif op == "insertvalue" and "idx" in ins:
        body = f"Instr.insertvalue {lean_val(ins['v'])} {lean_val(ins.get('insert'))} {ins['idx']}"
    elif op in ("extractvalue", "insertvalue") and "member" in ins:
        # An operand that is not a register or global has no use to record.
        operands = [lean_val(v) if v.startswith(("%", "@")) else "Val.undef"
                    for v in ins["members"]]
        body = f"Instr.{op} {' '.join(operands)} {ins['member']}"
    elif op == "call" and assumption(ins):
        # Runs no code. Dropping the condition keeps every defined execution,
        # and a result-free step keeps statement positions.
        res, body = "none", "Instr.binop .add {} 32 (Val.int 32 0) (Val.int 32 0)"
    elif op == "call" and mistyped_memory_call(ins):
        # Not a call either: no summary or external response may continue it.
        body = 'Instr.extram "memory intrinsic signature" 0 Val.undef Val.undef'
    elif op == "call":
        body = "Instr.call " + lean_call(ins)
    elif op == "call_asm":
        body = "Instr.call " + lean_asm_call(ins)
    else:
        body = "Instr.extram \"other\" 0 Val.undef Val.undef"
    return f"{{ result := {res}, body := {body} }}"


tables = []
phi_marker = None


def emit_block(blk, fn):
    lbl, insns = blk
    terms = {"br", "cbr", "ret", "switch", "callbr", "unreachable"}
    stmts = []
    term = "Term.unreachable"
    for ins in insns:
        op = ins.get("op")
        if op in terms:
            if op == "br":
                term = f"Term.br {json.dumps(ins['target'].lstrip('%'))}"
            elif op == "cbr":
                term = (f"Term.cbr {lean_val(ins.get('cond'), 1)} "
                        f"{json.dumps(ins['t'].lstrip('%'))} {json.dumps(ins['f'].lstrip('%'))}")
            elif op == "ret":
                if ins.get("v"):
                    term = f"Term.ret (some ({lean_val(ins['v'])}))"
                else:
                    term = "Term.ret none"
            elif op == "switch":
                bits = int(ins["ty"][1:])
                selector = lean_val(ins["v"], bits)
                if bits < 64 and ins["v"].startswith("%"):
                    # The evaluator reads registers as words even for narrow
                    # phi inputs. Reserve a name outside the LLVM identifier
                    # alphabet and narrow immediately before dispatch.
                    tmp = json.dumps(f"#switch.{lbl}")
                    stmts.append(f"{{ result := some {tmp}, body := "
                                 f"Instr.trunc 64 {bits} {selector} }}")
                    selector = f"(Val.reg {tmp})"
                cs = ", ".join(
                    f"{{ value := {c}, target := {json.dumps(t.lstrip('%'))} }}"
                    for c, t in ins["cases"])
                term = (f"Term.switch {selector} "
                        f"{json.dumps(ins['default'].lstrip('%'))} [{cs}]")
            elif op == "callbr":
                t = ins["t"].lstrip("%")
                others = [label.lstrip("%") for label in ins.get("other") or []]
                call = lean_asm_call(ins) if "site" in ins else lean_call(ins)
                term = f"Term.callbr {call} {json.dumps(t)} {json.dumps(others)}"
            else:
                term = "Term.unreachable"
            continue
        stmts.append(emit_insn(ins, fn.get("entry_slot")))
    return (f"{{ label := {json.dumps(lbl)}, body := {lean_list(stmts)}, "
            f"term := {term} }}")


def lean_symbol(name):
    """Keep simple suffixes readable and reserve the escape prefix itself."""
    if re.fullmatch(r"[A-Za-z0-9_]+", name) and not name.startswith("encoded_"):
        return name
    return "encoded_" + name.encode().hex()


def emit_lean_fn(out, fn):
    """Emit the SSA function and its separately inspectable asm obligations."""
    blocks = ", ".join(emit_block(b, fn) for b in fn["blocks"])
    name = lean_symbol(fn["name"])
    ps = ", ".join(f"({json.dumps(pn[1:] if pn.startswith('%') else pn)}, {lean_ty(pt)})"
                   for pt, pn in zip(fn["ptypes"], fn["pnames"]))
    out.write(f"def fn_{name} : Fn := {{ name := {json.dumps(fn['name'])}, "
              f"params := [{ps}], ret := {lean_ty(fn.get('ret'))}, "
              f"blocks := [{blocks}] }}\n")
    sites = lean_list(lean_site(site) for site in asm_sites(fn))
    out.write(f"def asmSites_{name} : List EnvSpec.Asm.Site := {sites}\n")


# ---------------------------------------------------------------- driver


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--build-dir", required=True)
    ap.add_argument("--work-dir", default=None)
    ap.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 4))
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--ir-only", action="store_true", help="trust existing IR without recompiling")
    mode.add_argument("--emit-only", action="store_true", help="refresh IR and skip parsing")
    ap.add_argument("--ccache-dir", help="use a trusted local ccache directory for Clang replay")
    ap.add_argument("--json", default=None)
    ap.add_argument("--layout-jsonl", help="stream module-local LLVM and DWARF type layouts")
    ap.add_argument("--asm-jsonl", help="stream all inline assembly sites, including unknowns")
    ap.add_argument("--pack", help="read target conventions and assembly bindings from a TOML pack")
    ap.add_argument("--emit-lean", default=None)
    ap.add_argument("--module-name", default="Extracted")
    ap.add_argument("--limit", type=int, default=0)
    args = ap.parse_args()

    if args.emit_only and (args.json or args.asm_jsonl or args.layout_jsonl or args.emit_lean or args.pack):
        ap.error("--emit-only cannot produce parsed outputs or apply a pack")
    asm_rules = None
    target = {}
    if args.pack:
        try:
            data = read_pack(args.pack)
            target = data.get("target", {})
            asm_rules = asm_global_rules(data["asm_globals"]) if "asm_globals" in data else {}
        except (OSError, ValueError) as err:
            ap.error(f"--pack: {err}")
    if args.ir_only and args.ccache_dir:
        ap.error("--ir-only does not invoke the compiler")
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    build_dir = os.path.abspath(args.build_dir)
    cc_path = os.path.join(build_dir, "compile_commands.json")
    with open(cc_path) as db:
        cc = json.load(db)
    if args.limit:
        cc = cc[: args.limit]
    work = os.path.abspath(args.work_dir or os.path.join(build_dir, ".klean_ll"))
    os.makedirs(work, exist_ok=True)

    t0 = time.time()
    units = {}
    for e in cc:
        if e["file"].endswith((".s", ".S")):
            continue
        if not args.ir_only and not e.get("arguments", e.get("command")):
            ap.error(f"missing compile command for {e['file']} (use --ir-only for snapshots)")
        out = ll_path(work, e)
        if out in units:
            ap.error(f"nonunique IR path for {units[out]['file']} and {e['file']}")
        units[out] = e

    emit_fail = []
    if args.ir_only:
        for path, e in units.items():
            if not os.path.isfile(path) or not os.path.getsize(path):
                emit_fail.append((e["file"], f"missing or empty IR: {path}"))
    else:
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
            futs = {}
            for out, e in units.items():
                directory = os.path.join(build_dir, e.get("directory", ""))
                command = e.get("arguments", e.get("command"))
                futs[ex.submit(emit_ll, command, directory, out, args.ccache_dir)] = out
            for f in concurrent.futures.as_completed(futs):
                rc, err = f.result()
                if rc != 0:
                    out = futs[f]
                    # A failed refresh must not leave an older cache entry
                    # available to consumers of this compilation database.
                    with contextlib.suppress(FileNotFoundError):
                        os.unlink(out)
                    emit_fail.append((units[out]["file"], err))
    emit_time = time.time() - t0
    if emit_fail:
        print(f"emit failures: {len(emit_fail)}", file=sys.stderr)
        for f, err in emit_fail[:5]:
            print(" ", f, err, file=sys.stderr)
        return 1
    if args.emit_only:
        print(f"TUs={len(units)} emit={emit_time:.1f}s")
        return 0

    with contextlib.ExitStack() as outputs:
        layouts = outputs.enter_context(open(args.layout_jsonl, "w")) if args.layout_jsonl else None
        sites = outputs.enter_context(open(args.asm_jsonl, "w")) if args.asm_jsonl else None
        lean = outputs.enter_context(open(args.emit_lean, "w")) if args.emit_lean else None
        if lean:
            lean.write("import Klean.Llvm.Semantics\nimport EnvSpec.Asm\nopen Klean.Llvm\n\n"
                       f"namespace {args.module_name}\n\n")
        status = summarize(cc, work, emit_time, args.json, sites, lean, asm_rules, target, layouts)
        if emit_fail:
            status = 1
        if lean:
            lean.write(f"\nend {args.module_name}\n")
        return status


def summarize(cc, work, emit_time, report_path, sites, lean, asm_rules=None, target=None, layouts=None):
    """Stream site records and Lean definitions as each unit is parsed."""
    t1 = time.time()
    total_fns = 0
    gep_fields = []
    decl_tags = {}
    parsed_fns = 0
    ops = Counter()
    all_calls = []
    hashes = {}
    asm_kinds = Counter()
    atomic_count = 0
    tus_parsed = 0
    units = [e for e in cc if not e["file"].endswith((".s", ".S"))]
    for e in units:
        p = ll_path(work, e)
        source = e["file"]
        if lean and len(units) > 1:
            namespace = "Unit_" + source.encode().hex()
            lean.write(f"namespace {namespace}\n")
        tus_parsed += 1
        with open(p, errors="replace") as ir:
            text = ir.read()
        if layouts:
            for record in iter_layouts(text):
                print(json.dumps(dict(source=source, **record)), file=layouts)
        functions = iter_functions(text, asm_rules=asm_rules)
        del text
        for fn in functions:
            if not fn["name"]:
                raise ValueError(f"unrecognized definition in {source}: {fn['header']}")
            key = quote(fn["name"], safe="$") + "@" + source
            if key in hashes:
                raise ValueError(f"duplicate function {fn['name']} in {source}")
            if fn["btf_decl_tags"]:
                decl_tags[key] = fn["btf_decl_tags"]
            hashes[key] = hashlib.sha1(canon_fn(fn).encode()).hexdigest()[:16]
            total_fns += 1
            if lean:
                emit_lean_fn(lean, fn)
            for site in asm_sites(fn):
                asm_kinds[site["kind"]] += 1
                if sites:
                    record = {"source": e["file"], "function": fn["name"], **site}
                    print(json.dumps(record), file=sites)
            if not fn["blocks"]:
                ops["unparsed"] += 1
                continue
            bad = False
            for block, index, ins in instructions(fn):
                op = ins.get("op", "?")
                ops[op] += 1
                if report_path and "field" in ins:
                    gep_fields.append({"source": e["file"], "function": fn["name"],
                                       "result": ins["result"], "base": ins["base"], **ins["field"]})
                if op == "extram":
                    bad = True
                # A call with operand bundles is still a call graph edge.
                called = ins.get("call_op", op)
                if report_path and called in ("call", "invoke", "callbr") and "site" not in ins:
                    all_calls.append(dict(source=e["file"], caller=fn["name"], block=block,
                                          index=index, op=called, callee=ins["callee"],
                                          operand=ins["operand"], argc=len(ins["args"]),
                                          callees=ins.get("callees")))
                if op in ("atomicrmw", "cmpxchg", "fence"):
                    atomic_count += 1
            if not bad:
                parsed_fns += 1
        if lean and len(units) > 1:
            lean.write(f"end {namespace}\n\n")
    parse_time = time.time() - t1

    asm_count = sum(asm_kinds.values())
    total_ops = sum(ops.values())
    unknown = ops.get("extram", 0)
    report = {
        "target": target or {},
        "config_sources": len(cc),
        "tus_parsed": tus_parsed,
        "gep_fields": gep_fields,
        "functions_total": total_fns,
        "functions_extracted": parsed_fns,
        "coverage_pct": round(100.0 * parsed_fns / total_fns, 3) if total_fns else 0.0,
        "ops_total": total_ops,
        "ops_unknown": unknown,
        "inline_asm_calls": asm_count,
        "asm_kinds": dict(asm_kinds.most_common()),
        "atomic_ops": atomic_count,
        "op_counts": dict(ops.most_common()),
        "emit_seconds": round(emit_time, 1),
        "parse_seconds": round(parse_time, 1),
        "function_hashes": hashes,
        "btf_decl_tags": decl_tags,
        "calls": all_calls,
    }
    print(
        f"TUs={tus_parsed} funcs={total_fns} extracted={parsed_fns} "
        f"({report['coverage_pct']}%) ops={total_ops} unknown_ops={unknown} "
        f"asm={asm_count} atomics={atomic_count} "
        f"emit={emit_time:.1f}s parse={parse_time:.1f}s"
    )
    if report_path:
        with open(report_path, "w") as out:
            json.dump(report, out, indent=1)
    return 0 if unknown == 0 and parsed_fns == total_fns else 1


if __name__ == "__main__":
    sys.exit(main())
