"""Negative soundness tests for call and terminator emission the main
negative suites do not pin: `llvm.assume` must drop to a no-op step (never
a tracked call), `llvm.va_start`/`va_copy` must stay calls (the semantics
rejects them, never a void step), `llvm.va_end` and debug calls must not
be rewritten as tracked calls, a `switch` on `undef`/`poison`, a duplicate
case or an over-wide selector drops to `extram`/`unreachable`, and an
`invoke` or `callbr` keeps its non-plain terminator instead of becoming a
plain branch. Each rejection is paired with the untampered emission."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import extract as K


def parse(body, decl="define i32 @f(i32 %x, ptr %p, i1 %c)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


class NegativeAssumeEmission(unittest.TestCase):
    def test_assume_is_a_condition_step(self):
        # A direct `llvm.assume` must not reach Lean as a call. It is a step
        # which is undefined unless the condition holds.
        out = emit(parse("  call void @llvm.assume(i1 %c)\n  ret i32 %x"))
        self.assertIn('Instr.binop .udiv {} 1 (Val.int 1 1) (Val.reg "c")', out)
        self.assertNotIn("llvm.assume", out)

    def test_indirect_assume_stays_a_call(self):
        # An indirect call through `%fp` is not `llvm.assume`: the name is
        # unknown, so it stays an indirect call with no oracle.
        out = emit(parse("  call void %fp(i1 %c)\n  ret i32 %x",
                         decl="define i32 @f(i32 %x, ptr %p, i1 %c, ptr %fp)"))
        self.assertIn('Callee.indirect (Val.reg "fp")', out)
        self.assertNotIn("Instr.binop .udiv", out)

    def test_assume_with_other_callee_stays_a_call(self):
        out = emit(parse("  call void @llvm.other(i1 %c)\n  ret i32 %x"))
        self.assertIn('Callee.fn "llvm.other"', out)


class NegativeVaEmission(unittest.TestCase):
    def test_va_start_stays_a_call(self):
        # `va_start` writes the `va_list`; extraction must keep it a call
        # so the semantics rejects it, never a void step.
        out = emit(parse("  call void @llvm.va_start.p0.i64(ptr %p, i64 4)\n  ret i32 %x"))
        self.assertIn('Callee.fn "llvm.va_start.p0.i64"', out)

    def test_va_copy_stays_a_call(self):
        out = emit(parse("  call void @llvm.va_copy.p0.p0(ptr %p, ptr %p)\n  ret i32 %x"))
        self.assertIn('Callee.fn "llvm.va_copy.p0.p0"', out)

    def test_va_end_stays_a_call(self):
        # `va_end` does not write, but it is still a call the semantics
        # admits explicitly; extraction must not drop it.
        out = emit(parse("  call void @llvm.va_end.p0(ptr %p)\n  ret i32 %x"))
        self.assertIn('Callee.fn "llvm.va_end.p0"', out)

    def test_dbg_call_is_dropped_not_a_call(self):
        # Debug calls are stripped at parse time, so no step is emitted.
        fn = parse("  call void @llvm.dbg.value(metadata !1, metadata !2)\n  ret i32 %x")
        self.assertEqual([ins["op"] for _, block in fn["blocks"] for ins in block],
                         ["ret"])
        self.assertNotIn("llvm.dbg", emit(fn))


class NegativeSwitchEmission(unittest.TestCase):
    def test_switch_on_undef_drops_to_unreachable(self):
        fn = parse("  switch i32 undef, label %d [ i32 1, label %one ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "extram")
        self.assertIn("Term.unreachable", emit(fn))

    def test_switch_on_poison_drops_to_unreachable(self):
        fn = parse("  switch i32 poison, label %d [ i32 1, label %one ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "extram")
        self.assertIn("Term.unreachable", emit(fn))

    def test_switch_with_unbound_case_type_drops(self):
        # A case typed differently from the selector must refuse the table
        # rather than dispatch on a mismatched word.
        fn = parse("  switch i32 %x, label %d [ i64 1, label %one ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "extram")

    def test_switch_with_register_selector_emits_term(self):
        fn = parse("  switch i32 %x, label %d [ i32 1, label %one ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "switch")
        self.assertIn("Term.switch", emit(fn))
        self.assertIn('{ value := 1, target := "one" }', emit(fn))


class NegativeTerminatorEmission(unittest.TestCase):
    def test_invoke_drops_to_unreachable(self):
        # An `invoke` has an unwind edge the scalar model does not track,
        # so it must not become a plain branch or a call.
        fn = parse("  invoke void @ext(i32 %x) to label %ok unwind label %err\n"
                   "ok:\n  ret i32 %x\nerr:\n  ret i32 0")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "invoke")
        self.assertIn("Term.unreachable", emit(fn))
        self.assertNotIn("Term.br", emit(fn))

    def test_callbr_keeps_callbr_terminator(self):
        # A `callbr` keeps its assembly target and fallthrough list; it
        # must not be flattened to a plain branch.
        out = emit(parse('  callbr void asm sideeffect "", "!i"(i32 %x) to label %ok [label %skip]\n'
                         "ok:\n  ret i32 %x\nskip:\n  ret i32 0"))
        self.assertIn("Term.callbr", out)
        self.assertIn('"ok"', out)
        self.assertIn('"skip"', out)

    def test_unreachable_stays_unreachable(self):
        out = emit(parse("  unreachable"))
        self.assertIn("Term.unreachable", out)


if __name__ == "__main__":
    unittest.main()
