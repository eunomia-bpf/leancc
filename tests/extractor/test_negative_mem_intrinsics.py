"""Negative soundness tests for memory intrinsics the other negative
suites do not pin: the extractor must keep the tampered forms verbatim
for the Lean checker to reject them -- a poison volatile flag stays
`Val.poison` (never rewritten to a word), a three-argument `memset`
keeps three arguments (never padded), and a returning `memset` keeps
its return type. The untampered forms emit the same four-argument,
void-returning call. Each rejection is paired with the untampered
emission."""

import sys
import unittest
from io import StringIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import extract as K


def parse(body, decl="define void @f(ptr %p, ptr %q)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def call_line(text, callee):
    for line in text.splitlines():
        if callee in line:
            return line.strip()
    raise AssertionError(f"no emitted call to {callee} in:\n{text}")


class NegativeMemIntrinsicChecks(unittest.TestCase):
    def test_memset_volatile_poison_preserved(self):
        # A poison volatile flag is emitted as Val.poison, so applyMem
        # rejects it; rewriting it to a word would silently accept.
        good = call_line(emit(parse(
            "  call void @llvm.memset.p0.i32(ptr %p, i8 65, i32 4, i1 false)\n"
            "  ret void")), "llvm.memset.p0.i32")
        self.assertIn("(Val.int 1 0)", good)
        bad = call_line(emit(parse(
            "  call void @llvm.memset.p0.i32(ptr %p, i8 65, i32 4, i1 poison)\n"
            "  ret void")), "llvm.memset.p0.i32")
        self.assertIn("Val.poison], ret := some (Ty.i 64)", bad)

    def test_memset_three_arguments_preserved(self):
        # A three-argument memset keeps exactly three arguments, so the
        # arity destructuring rejects it; padding would accept it.
        good = call_line(emit(parse(
            "  call void @llvm.memset.p0.i32(ptr %p, i8 65, i32 4, i1 false)\n"
            "  ret void")), "llvm.memset.p0.i32")
        self.assertEqual(good.count("(Val."), 4)
        bad = call_line(emit(parse(
            "  call void @llvm.memset.p0.i32(ptr %p, i8 65, i32 4)\n"
            "  ret void")), "llvm.memset.p0.i32")
        self.assertEqual(bad.count("(Val."), 3, bad)

    def test_returning_memset_keeps_return_type(self):
        # A returning memory intrinsic keeps a `some` return type, so the
        # void-call guard rejects it; voiding it would accept it.
        bad = call_line(emit(parse(
            "  %v = call i32 @llvm.memset.p0.i32(ptr %p, i8 65, i32 4, i1 false)\n"
            "  ret void")), "llvm.memset.p0.i32")
        self.assertIn("ret := some (Ty.i 32)", bad)

    def test_memcpy_volatile_true_preserved(self):
        # The memcpy volatile flag is emitted at its own width: `true`
        # becomes (Val.int 1 1), not a word-64 flag.
        line = call_line(emit(parse(
            "  call void @llvm.memcpy.p0.p0.i64(ptr %q, ptr %p, i64 8, i1 true)\n"
            "  ret void")), "llvm.memcpy.p0.p0.i64")
        self.assertIn("(Val.int 1 1)", line)
        self.assertIn("(Val.int 64 (8))", line)


if __name__ == "__main__":
    unittest.main()
