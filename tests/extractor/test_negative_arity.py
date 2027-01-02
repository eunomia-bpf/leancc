"""Negative soundness tests for operand and label arity the other
negative suites do not pin: a binary operation with a surplus operand,
a conditional branch with a surplus (or missing) label, and a
`getelementptr` with no index or a valueless index must degrade to
`Instr.extram` / `Term.unreachable` instead of emitting the honest
instruction with the surplus silently dropped. Each rejection is
paired with the untampered form, so a refusal is attributable to the
surplus, not to the operation."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def parse(body, decl="define i32 @f(i32 %x, i32 %y, ptr %p)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def first_insn(fn):
    return fn["blocks"][0][1][0]


class NegativeBinopArity(unittest.TestCase):
    def test_surplus_operand_degrades_to_extram(self):
        # A third operand used to be dropped, emitting exactly the
        # two-operand instruction; the surplus must refuse instead.
        fn = parse("  %r = add i32 %x, %y, %x\n  ret i32 %r")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Instr.extram", emit(fn))

    def test_single_operand_degrades_to_extram(self):
        fn = parse("  %r = add i32 %x\n  ret i32 %r")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Instr.extram", emit(fn))

    def test_unknown_type_degrades_to_extram(self):
        # `read_ty` consumes `foo` as a bare type word, so without the
        # integer-type check the instruction emitted at a guessed width.
        fn = parse("  %r = add foo i32 %x, %y\n  ret i32 %r")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Instr.extram", emit(fn))

    def test_two_operands_stay_a_binop(self):
        for body, ctor in (
                ("  %r = add i32 %x, %y\n  ret i32 %r",
                 "Instr.binop (BinOp.add)"),
                ("  %r = add <2 x i32> %x, %y\n  ret i32 0",
                 "Instr.freeze (Ty.i 1)"),
                ("  %r = add ptr %p, i32 1\n  ret i32 0",
                 "Instr.binop (BinOp.add)")):
            with self.subTest(body=body):
                fn = parse(body)
                self.assertEqual(first_insn(fn)["op"], "add")
                self.assertIn(ctor, emit(fn))


class NegativeBranchArity(unittest.TestCase):
    def test_surplus_label_degrades_to_extram(self):
        # A third `, label` used to be absorbed into the condition
        # group, shifting the true/false targets and emitting a
        # branch that jumps to the wrong blocks.
        fn = parse("  br i1 %x, label %a, label %b, label %a\n"
                   "a:\n  ret i32 0\nb:\n  ret i32 1")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Term.unreachable", emit(fn))

    def test_single_label_degrades_to_extram(self):
        fn = parse("  br i1 %x, label %a\na:\n  ret i32 0")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Term.unreachable", emit(fn))

    def test_two_labels_stay_a_conditional_branch(self):
        fn = parse("  br i1 %x, label %a, label %b\n"
                   "a:\n  ret i32 0\nb:\n  ret i32 1")
        self.assertEqual(first_insn(fn)["op"], "cbr")
        self.assertIn('Term.cbr (Val.reg "x") "a" "b"', emit(fn))

    def test_unconditional_branch_stays_a_branch(self):
        # The two-label check must not reach unconditional branches.
        fn = parse("  br label %a\na:\n  ret i32 0")
        self.assertEqual(first_insn(fn)["op"], "br")
        self.assertIn('Term.br "a"', emit(fn))


class NegativeGepArity(unittest.TestCase):
    def test_no_index_degrades_to_extram(self):
        # A step-less gep used to emit `Instr.gep ... []`, a pointer
        # computation with no index a checker could inspect.
        fn = parse("  %q = getelementptr i32, ptr %p\n  ret i32 0")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Instr.extram", emit(fn))

    def test_valueless_index_degrades_to_extram(self):
        fn = parse("  %q = getelementptr i32, ptr %p, i32\n  ret i32 0")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Instr.extram", emit(fn))

    def test_indexed_gep_stays_a_gep(self):
        for body in ("  %q = getelementptr i32, ptr %p, i32 0\n  ret i32 0",
                     "  %q = getelementptr inbounds i8, ptr %p, i64 1\n  ret i32 0"):
            with self.subTest(body=body):
                fn = parse(body)
                self.assertEqual(first_insn(fn)["op"], "gep")
                self.assertIn("Instr.gep", emit(fn))


if __name__ == "__main__":
    unittest.main()
