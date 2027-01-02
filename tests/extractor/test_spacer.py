"""The opt-in Spacer proposer: a replayed gain, and no closure on any failure."""
from collections import Counter
import os
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
sys.path.insert(0, str(ROOT / "extractor/llvm"))

import forward
import reduced_product as rp
import spacer
from summary import extract

# The worklist widens %x past the guard and the unguarded edge carries the
# widened value around, so narrowing cannot recover the bound of 105.
SOURCE = """define i8 @f(i8 %arg) {
entry:
  br label %head
head:
  %x = phi i8 [ 0, %entry ], [ %next, %latch ]
  %low = icmp ult i8 %x, 50
  br i1 %low, label %inc, label %latch
inc:
  %y = add nuw i8 %x, 7
  br label %latch
latch:
  %next = phi i8 [ %y, %inc ], [ %x, %head ]
  %sum = add nuw i8 %next, 150
  %again = icmp ne i8 %sum, %arg
  br i1 %again, label %head, label %exit
exit:
  ret i8 %next
}
"""


def function(source=SOURCE):
    fn, = extract.iter_functions(source)
    return fn


def span(lo, hi):
    return rp.Span(lo, hi)


WORD = rp.WORD
# A fixed candidate, so that replay and rejection need no solver.
CUTS = {("", "entry"): {"%arg": WORD},
        ("entry", "head"): {"%arg": WORD},
        ("head", "inc"): {"%arg": WORD, "%x": span(0, 49)},
        ("head", "latch"): {"%arg": WORD, "%x": span(0, 105)},
        ("inc", "latch"): {"%arg": WORD, "%y": span(0, 105)},
        ("latch", "head"): {"%arg": WORD, "%next": span(0, 105)},
        ("latch", "exit"): {"%next": span(0, 105)}}


def malformed():
    omitted = {k: v for k, v in CUTS.items() if k != ("head", "inc")}
    yield "omitted feasible edge", omitted
    yield "missing entry", {k: v for k, v in CUTS.items() if k != ("", "entry")}
    yield "bounded parameter", {**CUTS, ("", "entry"): {"%arg": span(0, 3)}}
    yield "narrow bound", {**CUTS, ("latch", "head"): {"%arg": WORD, "%next": span(0, 55)}}
    yield "wide bound", {**CUTS, ("latch", "head"): {"%arg": WORD, "%next": span(0, 106)}}
    yield "lost definedness", {**CUTS, ("latch", "head"): {"%arg": WORD}}


class Replay(unittest.TestCase):
    def test_worklist_leaves_the_loop_open(self):
        self.assertNotIn("Dispatch", forward.search(function()))

    def test_candidate_replays(self):
        self.assertTrue(spacer.closed(function(), CUTS))
        self.assertTrue(spacer.replay(function(), dict(cuts=rp.certificate(CUTS))))

    def test_kernel_rejects_malformed_candidates(self):
        for name, cuts in malformed():
            with self.subTest(name):
                self.assertFalse(spacer.closed(function(), cuts))
                self.assertFalse(spacer.replay(function(), dict(cuts=rp.certificate(cuts))))


class Failures(unittest.TestCase):
    """Every failure leaves the ordinary search result unchanged."""
    def check(self, search, outcome):
        stats = Counter()
        solver = SimpleNamespace(Z3Exception=RuntimeError)
        with mock.patch.object(spacer, "load", return_value=solver):
            plans = forward.search(
                function(), fallback=lambda fn: spacer.propose(fn, stats=stats, search=search))
        self.assertEqual(plans, forward.search(function()))
        self.assertEqual(stats, Counter({outcome: 1}))

    def test_rejected_candidates(self):
        for name, cuts in malformed():
            # Relaxation can repair a narrow or missing cut, so disable it.
            with self.subTest(name), mock.patch.object(spacer, "relax", lambda fn, c: c):
                self.check(lambda fn, z3, cuts=cuts: cuts, "rejected")

    def test_solver_failure_and_timeout(self):
        for error, outcome in ((RuntimeError("b'canceled'"), "timeout"),
                               (RuntimeError("broken"), "solver-error"),
                               (spacer.Unsupported("timeout"), "unsupported:timeout")):
            def search(fn, z3, error=error):
                raise error
            with self.subTest(outcome):
                self.check(search, outcome)

    def test_missing_solver(self):
        stats = Counter()
        with mock.patch.object(spacer, "load", return_value=None):
            self.assertIsNone(spacer.propose(function(), stats=stats))
        self.assertEqual(stats, Counter(unavailable=1))

    def test_other_versions_are_not_used(self):
        other = SimpleNamespace(get_version_string=lambda: "0.0.0")
        with mock.patch.dict(sys.modules, z3=other):
            self.assertIsNone(spacer.load())


# CI sets REQUIRE_Z3, so these cannot be skipped there.
@unittest.skipUnless(os.environ.get("REQUIRE_Z3") or spacer.load(),
                     f"needs z3 {spacer.VERSION}")
class Spacer(unittest.TestCase):
    def propose(self, source):
        stats = Counter()
        plans = forward.search(function(source),
                               fallback=lambda fn: spacer.propose(fn, stats=stats))
        return plans.get("Dispatch"), stats

    def test_replayed_gain(self):
        plan, stats = self.propose(SOURCE)
        self.assertEqual(stats, Counter(proposed=1))
        self.assertTrue(spacer.replay(function(), plan))

    def test_reachable_poison_is_not_proposed(self):
        for name, source in (
                ("overflow", SOURCE.replace("%next, 150", "%next, 200")),
                ("signed flag", SOURCE.replace("add nuw i8 %next, 150", "add nsw i8 %next, 100")),
                ("loaded bound", SOURCE.replace("define i8 @f(i8 %arg)", "define i8 @f(ptr %p)")
                 .replace("%again = ", "%arg = load i8, ptr %p\n  %again = "))):
            with self.subTest(name):
                self.assertEqual(self.propose(source), (None, Counter({"unsupported:reachable": 1})))


if __name__ == "__main__":
    unittest.main()
