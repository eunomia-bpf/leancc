"""Negative soundness tests for aggregate and overflow-intrinsic extraction:
tampered pair shapes, widths, arities, operand kinds and `alloca` counts must
not become a tracked pair or a real allocation.

Each rejection is paired with the untampered emission it was derived from, so
a drop to `Instr.extram` / a plain `Instr.call` is attributable to the tamper,
not to a wholesale refusal of the instruction family.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


def insn(line):
    return K.parse_one_insn(line)


class NegativePairShape(unittest.TestCase):
    def test_pair_extract_is_tracked_only_for_register_source(self):
        self.assertIn('Instr.extractvalue (Val.reg "p") 0',
                      emit("%r = extractvalue { i64, i1 } %p, 0"))
        # A constant source has no pair to read from.
        self.assertIn("Instr.extractvalue Val.undef 0",
                      emit("%r = extractvalue { i64, i1 } 42, 0"))

    def test_pair_index_must_be_a_digit(self):
        # A negative index is not a pair field; the instruction stays raw.
        self.assertIn('Instr.extram "other"', emit("%r = extractvalue { i64, i1 } %p, -1"))
        self.assertNotIn("Instr.extractvalue", emit("%r = extractvalue { i64, i1 } %p, -1"))

    def test_missing_index_is_extram(self):
        self.assertIn('Instr.extram "other"', emit("%r = extractvalue { i64, i1 } %p"))
        self.assertIn('Instr.extram "other"', emit("%r = insertvalue { i64, i1 } %p, i64 42"))

    def test_non_pair_second_field_is_untracked(self):
        # `{ i64, i8 }` is not the checked-arithmetic pair: the insert must
        # not bind a tracked pair field, and the source must stay a register
        # only when the shape is right.
        self.assertIn('Instr.insertvalue (Val.reg "p") Val.undef 0',
                      emit("%r = insertvalue { i64, i8 } %p, i64 42, 0"))
        self.assertIn('Instr.extractvalue (Val.reg "p") 0',
                      emit("%r = extractvalue { i64, i8 } %p, 0"))

    def test_insert_index_above_one_is_untracked(self):
        # Field 2 of a 2-field pair does not exist; the insert degrades to
        # the untracked aggregate form instead of a tracked field write.
        self.assertIn('Instr.insertvalue (Val.reg "p") Val.undef 2',
                      emit("%r = insertvalue { i64, i1 } %p, i64 42, 2"))
        self.assertIn('Instr.insertvalue (Val.reg "p") (Val.int 64 (42)) 1',
                      emit("%r = insertvalue { i64, i1 } %p, i64 42, 1"))

    def test_leading_zero_index_parses_as_its_value(self):
        # `01` is field 1, and an insert into a non-pair shape is not
        # mistaken for a pair write.
        self.assertIn('Instr.extractvalue (Val.reg "p") 1',
                      emit("%r = extractvalue { i64, i1 } %p, 01"))
        self.assertIn('Instr.insertvalue (Val.reg "p") Val.undef 1',
                      emit("%r = insertvalue { i64, i1 } %p, i64 42, 01"))

    def test_surplus_operand_is_extram_not_a_stale_index(self):
        # A surplus operand does not fit the pair grammar: the instruction
        # is refused outright, not degraded to the untracked form keeping
        # the first index and dropping the surplus operand.
        for line in ("%r = extractvalue { i64, i1 } %p, 0, 1",
                     "%r = insertvalue { i64, i1 } %p, i64 42, 0, 1"):
            with self.subTest(line=line):
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', emit(line))
                self.assertNotIn("Instr.extractvalue", emit(line))
                self.assertNotIn("Instr.insertvalue", emit(line))


class NegativeCheckedIntrinsic(unittest.TestCase):
    def test_checked_requires_matching_return_width(self):
        self.assertIn("Instr.checked .add true 64",
                      emit("%r = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %a, i64 %b)"))
        # The intrinsic width, not the return pair, decides checkedness.
        self.assertNotIn("Instr.checked",
                         emit("%r = call { i64, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 %b)"))

    def test_checked_requires_matching_operand_width(self):
        self.assertIn("Instr.checked .add true 32",
                      emit("%r = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %a, i32 %b)"))
        self.assertNotIn("Instr.checked",
                         emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i64 %a, i64 %b)"))

    def test_checked_requires_two_operands(self):
        self.assertIn("Instr.checked .mul true 32",
                      emit("%r = call { i32, i1 } @llvm.smul.with.overflow.i32(i32 %a, i32 %b)"))
        self.assertNotIn("Instr.checked",
                         emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 %b, i32 %c)"))

    def test_checked_requires_defined_operands(self):
        # `poison` is not a definable operand, so the intrinsic stays a call
        # rather than a checked pair whose flag could be read as clean.
        self.assertNotIn("Instr.checked",
                         emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, poison)"))
        self.assertIn("Instr.checked .add false 32",
                      emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 %b)"))


class NegativeGepAndSamesign(unittest.TestCase):
    def test_gep_keeps_poison_and_register_indices(self):
        # A poison index stays `Val.poison` in the step, so the Lean `gep`
        # defers to poison instead of manufacturing an address; an unbound
        # register index stays a register, so the Lean `gep` rejects it.
        self.assertIn("Instr.gep (Ty.i 32) (Val.reg \"p\") [{ ty := (Ty.i 64), value := Val.poison }]",
                      emit("%q = getelementptr inbounds i32, ptr %p, i64 poison"))
        self.assertIn("Instr.gep (Ty.i 32) (Val.reg \"p\") [{ ty := (Ty.i 64), value := (Val.reg \"i\") }]",
                      emit("%q = getelementptr inbounds i32, ptr %p, i64 %i"))

    def test_gep_aggregate_index_is_unsized_not_guessed(self):
        # An aggregate second index has no resolved layout here: the GEP
        # degrades to the unsized sentinel instead of guessing a field offset.
        self.assertIn('Instr.gep (Ty.i 8) (Val.reg "<unsized>") []',
                      emit("%q = getelementptr inbounds { i32, i32 }, ptr %p, i64 0, i32 2"))

    def test_samesign_on_pointer_is_extram(self):
        # `samesign` is an integer-only flag: on pointers it stays raw
        # instead of becoming an integer comparison.
        self.assertIn('Instr.extram "unsupported comparison"',
                      emit("%r = icmp samesign ult ptr %a, %b"))
        self.assertNotIn("Instr.icmpSameSign",
                         emit("%r = icmp samesign ult ptr %a, %b"))

    def test_samesign_keeps_poison_operand(self):
        # A poison operand stays `Val.poison` in the comparison, so the Lean
        # `icmpSameSign` defers to poison instead of giving a bit.
        self.assertIn("Instr.icmpSameSign (IcmpPred.ult) 32 Val.poison (Val.reg \"b\")",
                      emit("%r = icmp samesign ult i32 poison, %b"))


class NegativeAllocaCount(unittest.TestCase):
    def test_poison_and_undef_counts_are_extram(self):
        self.assertIn('Instr.extram "unresolved alloca count"',
                      emit("%p = alloca i32, i64 poison"))
        self.assertIn('Instr.extram "unresolved alloca count"',
                      emit("%p = alloca i32, i64 undef"))
        self.assertNotIn("Instr.alloca", emit("%p = alloca i32, i64 poison"))

    def test_count_keeps_its_own_width(self):
        # A narrower count is still a count, emitted at 64-bit width like
        # every other count; dropping it would hide the size.
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 64 4))",
                      emit("%p = alloca i32, i32 4"))
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 64 2))",
                      emit("%p = alloca i32, i64 2"))


if __name__ == "__main__":
    unittest.main()
