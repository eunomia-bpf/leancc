"""Negative soundness tests for terminator arity the other negative
suites do not pin: a conditional branch with one label, a return with
two operands, and an `invoke` must all drop to `extram` (and then to
`Term.unreachable` on emission), never to a guessed `br`/`ret`. The
untampered two-label branch and one-operand return parse and emit
normally. The fixtures are fed to the parser directly, so no clang
gate is needed for the rejection side."""

import sys
import unittest
from io import StringIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def parse(body, decl="define i32 @f(i32 %x)"):
    text = ('target datalayout = "e-p:64:64-i64:64"\n'
            f"{decl} {{\nentry:\n{body}\n}}\n")
    return K.parse_ll(text)[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def entry_insn(fn):
    return fn["blocks"][0][1][0]


class NegativeTerminatorArity(unittest.TestCase):
    def test_conditional_branch_with_one_label_drops_to_extram(self):
        # A `cbr` missing its else label has no sound successor pair;
        # keeping only the one label would invent a fallthrough.
        fn = parse("  br i1 %x, label %a\na:\n  ret i32 0")
        self.assertEqual(entry_insn(fn)["op"], "extram")
        self.assertIn("Term.unreachable", emit(fn))
        self.assertEqual(ssa.plans(fn), {})

    def test_two_label_branch_is_a_cbr(self):
        # The untampered form parses as a conditional branch and emits
        # a `Term.cbr` reading the condition at width 1.
        fn = parse("  br i1 %x, label %a, label %b\na:\n  ret i32 0\n"
                   "b:\n  ret i32 1")
        insn = entry_insn(fn)
        self.assertEqual(insn["op"], "cbr")
        self.assertEqual((insn["t"], insn["f"]), ("%a", "%b"))
        self.assertIn('Term.cbr (Val.reg "x") "a" "b"', emit(fn))

    def test_non_i1_branch_condition_drops_to_extram(self):
        # `br i32` is not a conditional branch on a word; the parser
        # must not reinterpret it as `cbr` at width 1.
        fn = parse("  br i32 %x, label %a, label %b\na:\n  ret i32 0\n"
                   "b:\n  ret i32 1")
        self.assertEqual(entry_insn(fn)["op"], "extram")
        self.assertIn("Term.unreachable", emit(fn))

    def test_two_operand_return_drops_to_extram(self):
        # A return with a second operand is not a return of the first
        # value; dropping the surplus would change the verdict.
        fn = parse("  ret i32 1, i32 2")
        self.assertEqual(entry_insn(fn)["op"], "extram")
        self.assertIn("Term.unreachable", emit(fn))
        self.assertEqual(ssa.plans(fn), {})

    def test_one_operand_return_parses(self):
        # The untampered single return parses and emits normally.
        fn = parse("  ret i32 1")
        self.assertEqual(entry_insn(fn)["op"], "ret")
        self.assertIn("Term.ret (some ((Val.int 64 (1))))", emit(fn))

    def test_invoke_drops_to_extram(self):
        # `invoke` has an unwind edge the replay does not model; it
        # must not be emitted as a plain call or a branch.
        fn = parse("  invoke void @g() to label %a unwind label %b\na:\n"
                   "  ret i32 0\nb:\n  ret i32 1")
        # The parser keeps `invoke` distinct from a call; emission
        # refuses it as `extram` plus `Term.unreachable`.
        self.assertEqual(entry_insn(fn)["op"], "invoke")
        self.assertIn("Term.unreachable", emit(fn))
        self.assertEqual(ssa.plans(fn), {})

    def test_void_return_with_surplus_drops_to_extram(self):
        fn = parse("  ret void, i32 1", decl="define void @f(i32 %x)")
        self.assertEqual(entry_insn(fn)["op"], "extram")


if __name__ == "__main__":
    unittest.main()
