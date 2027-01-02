"""Negative soundness tests for `alloca` counts the other negative suites
do not pin: a count that overflows 64 bits is emitted verbatim (the Lean
count read masks it), a non-integer count operand degrades to `extram`
instead of a guessed size, and a trailing `inalloca`/`preallocated`/
`swiftself` flag refuses the instruction rather than dropping the flag
and allocating a stack frame. Each rejection is paired with the
untampered count emission."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeAllocaCounts(unittest.TestCase):
    def test_overflowing_count_is_emitted_verbatim(self):
        # The count is not truncated at emission: `2^64` keeps its value
        # so the Lean count read masks it to zero, not to one element.
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 64 18446744073709551616))",
                      emit("%p = alloca i32, i64 18446744073709551616"))
        self.assertNotIn("Instr.alloca (Ty.i 32) (some (Val.int 64 0))",
                         emit("%p = alloca i32, i64 18446744073709551616"))
        # The maximum 64-bit count stays a count, never a guessed size.
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 64 18446744073709551615))",
                      emit("%p = alloca i32, i64 18446744073709551615"))

    def test_non_integer_count_is_extram(self):
        # A count expression is not a count: it must refuse the
        # instruction rather than evaluate or guess a size.
        for line in ("%p = alloca i32, i64 1 + i64 2",
                     "%p = alloca i32, i64 %n + i64 1",
                     "%p = alloca i32, ptr %n"):
            with self.subTest(line=line):
                out = emit(line)
                self.assertIn('Instr.extram "unresolved alloca count" 0 Val.undef Val.undef',
                              out, line)
                self.assertNotIn("Instr.alloca", out, line)
        # The same count as a plain literal or register is an alloca.
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 64 2))",
                      emit("%p = alloca i32, i64 2"))
        self.assertIn('Instr.alloca (Ty.i 32) (some (Val.reg "n"))',
                      emit("%p = alloca i32, i64 %n"))

    def test_trailing_flag_refuses_the_allocation(self):
        # `inalloca`/`preallocated`/`swiftself` change where the block
        # lives, so a trailing flag must refuse the instruction rather
        # than be dropped and allocate an ordinary stack frame.
        for flag in ("inalloca", "preallocated", "swiftself"):
            with self.subTest(flag=flag):
                out = emit(f"%p = alloca i32, i64 2 {flag}")
                self.assertIn('Instr.extram "unresolved alloca count" 0 Val.undef Val.undef',
                              out, flag)
                self.assertNotIn("Instr.alloca", out, flag)
        # Without the flag, and with an `align` tail, the count emits.
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 64 2))",
                      emit("%p = alloca i32, i64 2"))
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 64 2))",
                      emit("%p = alloca i32, i64 2, align 16"))


if __name__ == "__main__":
    unittest.main()
