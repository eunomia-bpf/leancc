"""Negative soundness tests for surplus operands the other negative suites
do not pin: a third operand on a binary operation, a comma after a cast's
destination type, a second operand on `freeze`, a `getelementptr` with no
index (or an empty one), and an extra part after a `load`/`store` pointer
must refuse the instruction instead of silently emitting only the first
operands, as `ret` and `icmp` already refuse. Each rejection is paired
with the untampered spelling, which still emits."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeSurplusOperands(unittest.TestCase):
    def test_binary_operation_rejects_a_third_operand(self):
        for line in ("%v = add i32 1, 2, 3",
                     "%v = add i32 1, 2, i32 3",
                     "%v = add i32 1, 2,",
                     "%v = and i32 %a, %b, %c"):
            with self.subTest(line=line):
                parsed = K.parse_one_insn(line)
                self.assertEqual(parsed["op"], "extram", line)
                self.assertNotIn("Instr.binop", emit(line), line)
        # The same operation with exactly two operands still emits.
        self.assertIn("Instr.binop (BinOp.add)", emit("%v = add i32 1, 2"))
        self.assertIn("Instr.binop (BinOp.add)", emit("%v = add nsw i32 %a, %b"))

    def test_cast_rejects_a_operand_after_the_destination_type(self):
        for line in ("%v = zext i32 1 to i64, i32 2",
                     "%v = zext i32 1 to i64,",
                     "%v = trunc i32 1 to i16, junk",
                     "%v = sext i32 1 to i64, i32 2"):
            with self.subTest(line=line):
                parsed = K.parse_one_insn(line)
                self.assertEqual(parsed["op"], "extram", line)
                self.assertNotIn("Instr.zext", emit(line), line)
                self.assertNotIn("Instr.trunc", emit(line), line)
                self.assertNotIn("Instr.sext", emit(line), line)
        # A cast with exactly one source value still emits.
        self.assertIn("Instr.zext 32 64 (Val.int 32 (1))",
                      emit("%v = zext i32 1 to i64"))
        self.assertIn("Instr.trunc 32 16 (Val.int 32 (1))",
                      emit("%v = trunc i32 1 to i16"))

    def test_freeze_rejects_a_second_operand(self):
        for line in ("%v = freeze i32 1, i32 2",
                     "%v = freeze i32 %x, align 4"):
            with self.subTest(line=line):
                parsed = K.parse_one_insn(line)
                self.assertEqual(parsed["op"], "extram", line)
                self.assertNotIn("Instr.freeze", emit(line), line)
        # One typed operand still emits.
        self.assertIn("Instr.freeze (Ty.i 32) (Val.reg \"x\")",
                      emit("%v = freeze i32 %x"))
        self.assertIn("Instr.freeze (Ty.i 8) (Val.int 8 (300))",
                      emit("%v = freeze i8 300"))

    def test_gep_rejects_a_missing_or_empty_index(self):
        for line in ("%v = getelementptr i32, ptr %p",
                     "%v = getelementptr i32, ptr %p,",
                     "%v = getelementptr i32, ptr %p, i32 0,",
                     "%v = getelementptr i32, ptr %p, i32 0, align 4",
                     "%v = getelementptr i32, ptr %p, i32 0, junk"):
            with self.subTest(line=line):
                parsed = K.parse_one_insn(line)
                self.assertEqual(parsed["op"], "extram", line)
                self.assertNotIn("Instr.gep", emit(line), line)
        # A `getelementptr` with one or more complete indices still emits.
        self.assertIn("Instr.gep (Ty.i 32) (Val.reg \"p\") "
                      "[{ ty := (Ty.i 32), value := (Val.int 32 (0)) }]",
                      emit("%v = getelementptr i32, ptr %p, i32 0"))
        self.assertIn("Instr.gep (Ty.i 32) (Val.reg \"p\") "
                      "[{ ty := (Ty.i 32), value := (Val.int 32 (0)) }, "
                      "{ ty := (Ty.i 32), value := (Val.int 32 (1)) }]",
                      emit("%v = getelementptr i32, ptr %p, i32 0, i32 1"))

    def test_load_and_store_reject_an_extra_part_after_the_pointer(self):
        for line in ("%v = load i32, ptr %p, i32 2",
                     "%v = load i32, ptr %p, align 0",
                     "%v = load i32, ptr %p, volatile",
                     "%v = load i32, ptr %p,",
                     "%v = store i32 1, ptr %p, i32 2",
                     "%v = store i32 1, ptr %p, volatile",
                     "%v = store i32 1, ptr %p, align 0"):
            with self.subTest(line=line):
                self.assertIsNone(K.memory_operands(K.parse_one_insn(line)["raw"]), line)
        # The `load` surplus becomes an unparsed load, not a load of the
        # first pointer; the `store` surplus is not stored at all.
        self.assertIn('Instr.extram "unparsed load" 0 Val.undef Val.undef',
                      emit("%v = load i32, ptr %p, i32 2"))
        self.assertNotIn("Instr.load (Ty.i 32) (Val.reg \"p\")",
                         emit("%v = load i32, ptr %p, i32 2"))
        # A plain `align` tail (and an atomic ordering tail on a load)
        # still emits.
        self.assertIn("Instr.load (Ty.i 32) (Val.reg \"p\") 0",
                      emit("%v = load i32, ptr %p, align 4"))
        self.assertIn("Instr.load (Ty.i 32) (Val.reg \"p\") 0",
                      emit("%v = load atomic i32, ptr %p acquire, align 4"))
        self.assertIn("Instr.store (Ty.i 32) (Val.reg \"p\") (Val.int 64 (1)) 0",
                      emit("%v = store i32 1, ptr %p, align 4"))


if __name__ == "__main__":
    unittest.main()
