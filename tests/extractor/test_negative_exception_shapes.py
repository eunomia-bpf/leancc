"""Negative soundness tests for tampered exception-control shapes:
an `invoke` missing its `unwind` (or `to`) edge, a `landingpad` with
no type/clauses, a bare or junk-suffixed `resume`, a `catchswitch`
missing its `parent` or with no handlers, and a result name on any of
the exception instructions must never be lowered to a call, a branch
or a jump a checker could accept. Each degrades to `Instr.extram` with
`Term.unreachable` in its block, exactly as the well-formed shape
does, because the scalar model tracks no exception dispatch at all.
Each rejection is paired with the well-formed form it was tampered
from, so a refusal is attributable to the tampering, not to the
exception family being unmodelled.
"""

from io import StringIO
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def first_op(fn):
    return fn["blocks"][0][1][0]["op"]


def assert_refused(test, body, op):
    # The parse keeps the exception op (except `catchret`/`cleanupret`,
    # which collapse at parse), and the emission is `extram` with no
    # call or branch: no untracked unwind edge may become control flow.
    with test.subTest(body=body):
        fn = parse(body)
        test.assertEqual(first_op(fn), op)
        out = emit(fn)
        test.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
        test.assertIn("Term.unreachable", out)
        test.assertNotIn("Instr.call", out)
        test.assertNotIn("Term.br", out)
        test.assertNotIn("Term.cbr", out)
        test.assertNotIn("Term.callbr", out)


class NegativeInvokeShape(unittest.TestCase):
    def test_invoke_missing_edges_is_refused(self):
        # An `invoke` without its `unwind` edge (or without `to`)
        # still names a call with untracked control flow: refusing
        # only the well-formed spelling would let a tampered one in.
        for body in (
                "  %r = invoke i32 @g(i32 %x) to label %ok\n"
                "ok:\n  ret i32 %r",
                "  %r = invoke i32 @g(i32 %x) unwind label %lp\n"
                "lp:\n  ret i32 0"):
            assert_refused(self, body, "invoke")

    def test_invoke_junk_tail_is_refused(self):
        assert_refused(self, "  %r = invoke i32 @g(i32 %x) to label %ok "
                              "unwind label %lp junk\n"
                              "ok:\n  ret i32 %r\nlp:\n  ret i32 0", "invoke")

    def test_well_formed_invoke_is_refused_too(self):
        # The pair: the untampered spelling is unmodelled as well, so
        # the refusals above come from the family, not the tampering.
        assert_refused(self, "  %r = invoke i32 @g(i32 %x) to label %ok "
                              "unwind label %lp\n"
                              "ok:\n  ret i32 %r\nlp:\n  ret i32 0", "invoke")


class NegativeLandingpadResumeShape(unittest.TestCase):
    def test_bare_and_junk_landingpad_is_extram(self):
        # A `landingpad` with no type/clauses, or with trailing junk,
        # degrades to `extram` while a following `ret` keeps its own
        # terminator: the refusal is the instruction, not the block.
        for body in ("  %lp = landingpad\n  ret i32 %x",
                     "  %lp = landingpad { ptr, i32 } cleanup junk\n  ret i32 %x"):
            with self.subTest(body=body):
                fn = parse(body)
                self.assertEqual(first_op(fn), "landingpad")
                out = emit(fn)
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
                self.assertIn("Term.ret", out)
                self.assertNotIn("Term.br", out)
                self.assertNotIn("Term.callbr", out)

    def test_bare_and_junk_resume_is_refused(self):
        for body in ("  resume",
                     "  resume junk",
                     "  resume { ptr, i32 } %lp junk"):
            assert_refused(self, body, "resume")

    def test_result_named_resume_is_refused(self):
        # `resume` is a terminator; a result name must not smuggle it
        # into the instruction stream as an assignment.
        assert_refused(self, "  %r = resume { ptr, i32 } %lp", "resume")


class NegativeCatchShape(unittest.TestCase):
    def test_catchswitch_missing_parent_or_handlers_is_refused(self):
        for body in (
                "  catchswitch within %lp [label %h]\nh:\n  ret i32 %x",
                "  catchswitch within %lp parent null []\nh:\n  ret i32 %x"):
            assert_refused(self, body, "catchswitch")

    def test_result_named_catchswitch_is_refused(self):
        assert_refused(self, "  %r = catchswitch within %lp parent null "
                              "[label %h]\nh:\n  ret i32 %x", "catchswitch")

    def test_catchret_and_cleanupret_variants_collapse_to_extram(self):
        # `catchret`/`cleanupret` already collapse at parse, whatever
        # the spelling: a missing `to`, an added `to`, or a result
        # name must not resurrect a jump.
        for body in (
                "  catchret from %h\n",
                "  %r = catchret from %h to label %t\nt:\n  ret i32 %x",
                "  cleanupret from %h to label %t\nt:\n  ret i32 %x",
                "  %r = cleanupret from %h\n"):
            assert_refused(self, body, "extram")


if __name__ == "__main__":
    unittest.main()
