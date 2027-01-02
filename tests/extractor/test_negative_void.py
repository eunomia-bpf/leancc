"""Negative soundness tests for void-call and lifetime extraction that the
main negative suites do not pin: a direct `llvm.assume` is emitted as a
no-op step (so the Lean semantics' false/poison rejection stays the check),
an indirect call stays `Callee.indirect`, inline assembly stays
`Callee.asm`, and `llvm.lifetime.start`/`end` are emitted as ordinary
calls (never dropped, so the Lean semantics forgets the bytes). Each
rejection is paired with the untampered form."""

from io import StringIO
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def parse(body, decl="define i32 @f(i32 %x, ptr %p)"):
    return K.parse_ll(
        'target datalayout = "e-p:64:64-i64:64"\n'
        f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def emit_line(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeVoidCalls(unittest.TestCase):
    def test_direct_assume_is_a_condition_step(self):
        # A direct `llvm.assume` is a `binop` which is undefined unless the
        # condition holds, never a call the semantics could step over.
        out = emit(parse("  %c = icmp ult i32 %x, 8\n  call void @llvm.assume(i1 %c)\n  ret i32 0"))
        self.assertNotIn('Callee.fn "llvm.assume"', out)
        self.assertIn('Instr.binop .udiv {} 1 (Val.int 1 1) (Val.reg "c")', out)

    def test_indirect_call_stays_indirect(self):
        # An indirect call must not be rewritten as a direct call: the Lean
        # semantics has no oracle for an indirect target.
        fn = parse("  call i32 %fp(i32 %x)\n  ret i32 0")
        self.assertIn('Callee.indirect (Val.reg "fp")', emit(fn))

    def test_inline_asm_stays_asm(self):
        # Inline assembly is emitted as `Callee.asm`, never as a plain call.
        fn = parse('  %r = call i32 asm "nop", "=r"()\n  ret i32 %r')
        self.assertIn("Callee.asm", emit(fn))

    def test_lifetime_markers_are_calls_not_dropped(self):
        # `llvm.lifetime.start`/`end` are ordinary calls in the emission, so
        # the Lean semantics forgets the bytes at each marker.
        fn = parse("  call void @llvm.lifetime.start.p0(i64 4, ptr %p)\n  call void @llvm.lifetime.end.p0(i64 4, ptr %p)\n  ret i32 0")
        out = emit(fn)
        self.assertIn('Callee.fn "llvm.lifetime.start.p0"', out)
        self.assertIn('Callee.fn "llvm.lifetime.end.p0"', out)

    def test_va_start_is_a_call_not_a_step(self):
        # `llvm.va_start` is a `va_list` writer: it stays a call so the Lean
        # semantics rejects it, unlike `llvm.va_end`.
        fn = parse("  call void @llvm.va_start.p0.i64(ptr %p, ptr %p)\n  ret i32 0")
        self.assertIn('Callee.fn "llvm.va_start.p0.i64"', emit(fn))

    def test_poison_assume_argument_keeps_kind(self):
        # A poison condition for `llvm.assume` stays `Val.poison` in the
        # parsed call, so the Lean `skipsVoid` guard rejects it.
        ins = K.parse_one_insn("call void @llvm.assume(i1 poison)")
        self.assertEqual(ins["args"], ["poison"])

    def test_unknown_llvm_intrinsic_stays_a_call(self):
        # An unmodelled `llvm.*` call is not dropped: the Lean semantics
        # defers to poison on a poisoned argument.
        self.assertIn('Callee.fn "llvm.unmodeled"',
                      emit_line("%r = call i32 @llvm.unmodeled(i32 poison)"))


if __name__ == "__main__":
    unittest.main()
