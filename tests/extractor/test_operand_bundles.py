"""Operand bundles are part of a function's identity and make its call unsupported."""

from io import StringIO
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def parse(bundle="", call="call void @observe()"):
    fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                     "define i32 @spill(ptr %p) {\nentry:\n"
                     "  %x = alloca i32, align 4\n"
                     "  %v = load i32, ptr %p, align 4\n"
                     f"  {call}{bundle}\n"
                     "  store volatile i32 %v, ptr %x, align 4\n"
                     "  ret i32 %v\n}\n")
    return fn


BUNDLE = ' [ "unknown"(ptr %x) ]'


def proposals(fn):
    return ssa.private_plans(fn, ssa.plans(fn) | ssa.returning_plans(fn), False)


def definition(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def call_of(fn):
    return fn["blocks"][0][1][2]


class OperandBundles(unittest.TestCase):
    def test_bundle_changes_identity(self):
        texts = [K.canon_fn(parse(b)) for b in
                 ("", BUNDLE, ' [ "unknown"(ptr %p) ]', ' [ "other"(ptr %x) ]')]
        self.assertEqual(4, len(set(texts)))

    def test_bundle_syntax(self):
        fn = parse(' #3 [ "deopt"(i32 1, ptr %x), "a]b"() ], !dbg !4')
        self.assertEqual([["deopt", ["i32 1", "ptr %x"]], ["a]b", []]], call_of(fn)["bundles"])
        self.assertEqual("call", call_of(fn)["call_op"])
        for text in ('call void @f([2 x i8] c"[ \\22")', 'call void @"[ \\22a\\22("()'):
            self.assertNotIn("bundles", K.parse_one_insn(text), text)

    def test_assume_bundle_is_not_evaluated(self):
        fn = parse(call="call void @llvm.assume(i1 true)", bundle=' [ "align"(ptr %p, i64 4) ]')
        self.assertEqual("call", call_of(fn)["op"])
        self.assertIn('Instr.extram "unsupported assumption"', definition(fn))
        self.assertNotEqual(K.canon_fn(fn), K.canon_fn(parse(call="call void @llvm.assume(i1 true)")))

    def test_bundled_call_gets_no_receipt(self):
        control, bundled = parse(), parse(BUNDLE)
        plans = proposals(control)
        self.assertEqual({"private_returning_read_only"}, set(plans))
        ssa.check([(dict(name="spill"), definition(control), plans)])
        self.assertIn("Instr.extram", definition(bundled))
        self.assertEqual({}, proposals(bundled))
        # Replaying the unbundled control's proposal on the bundled body fails.
        with self.assertRaises(subprocess.CalledProcessError):
            ssa.check([(dict(name="spill"), definition(bundled), plans)])

    def test_spaced_bundles_match_compact(self):
        spaced = parse(' [ "unknown" (ptr %x), "second" (i32 1) ]')
        compact = parse(' [ "unknown"(ptr %x), "second"(i32 1) ]')
        self.assertEqual(call_of(spaced)["bundles"], call_of(compact)["bundles"])
        self.assertEqual(K.canon_fn(spaced), K.canon_fn(compact))
        self.assertEqual("extram", call_of(spaced)["op"])
        self.assertNotEqual(K.canon_fn(spaced), K.canon_fn(parse()))

    def test_spaced_assume_bundle_is_unsupported(self):
        # The call is recognised, but its bundled fact is not modeled.
        fn = parse(' [ "align" (ptr %p, i64 4) ]', call="call void @llvm.assume(i1 true)")
        self.assertEqual("call", call_of(fn)["op"])
        self.assertEqual([["align", ["ptr %p", "i64 4"]]], call_of(fn)["bundles"])
        self.assertIn('Instr.extram "unsupported assumption"', definition(fn))

    def test_malformed_bundle_fails_closed(self):
        # A bundle list that does not parse completely must not be
        # mistaken for an unbundled call.
        for text in ('call void @f() [ "bad" ]',
                     'call void @f() [ "bad" (ptr null) ',
                     'call void @f() [ "bad" (ptr null) ] garbage',
                     'call void @f() [ "bad" (ptr null), ]'):
            ins = K.parse_one_insn(text)
            self.assertEqual("extram", ins["op"], text)
            self.assertEqual("__residual__", ins["bundles"][0][0], text)
            self.assertNotEqual(K.canon_fn(parse(' [ "bad" (ptr %x) ]')),
                                K.canon_fn(parse()))


if __name__ == "__main__":
    unittest.main()
