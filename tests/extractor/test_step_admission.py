"""No step bound or caller budget covers a function the model cannot follow."""

from collections import Counter
from hashlib import sha1, sha256
import json
from pathlib import Path
import sys
import tempfile
import unittest
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import extract as K
import forward
import ssa

HEADER = ('target datalayout = "e-p:64:64-i64:64"\n'
          "@g = external global i32\n")
SCALAR = "load volatile i32, ptr %p"
# Each replaces the scalar load with an operand the lowering leaves open.
UNRESOLVED = {
    "unsized": "load volatile float, ptr %p",
    "unsupported": "add i64 0, xor (i64 ptrtoint (ptr @g to i64), i64 1)",
    "vector": "add <2 x i32> zeroinitializer, zeroinitializer",
}


def straight(entry, before=""):
    return (f"{HEADER}define void @f(ptr %p) {{\nentry:\n{before}"
            f"  %v = {entry}\n  ret void\n}}\n")


def latch(entry):
    return (f"{HEADER}define void @f(ptr %p) {{\nentry:\n  %v = {entry}\n"
            "  br label %loop\n"
            "loop:\n  %i = phi i8 [ 8, %entry ], [ %next, %loop ]\n"
            "  %next = sub i8 %i, 1\n"
            "  %more = icmp ne i8 %next, 0\n"
            "  br i1 %more, label %loop, label %done\n"
            "done:\n  ret void\n}\n")


def caller(call, declaration="declare void @g2()\n"):
    return (f"{declaration}define void @f(ptr %p) {{\nentry:\n  br label %loop\n"
            "loop:\n  %i = phi i8 [ 8, %entry ], [ %next, %loop ]\n"
            f"  {call}\n"
            "  %next = sub i8 %i, 1\n"
            "  %more = icmp ne i8 %next, 0\n"
            "  br i1 %more, label %loop, label %done\n"
            "done:\n  ret void\n}\n")


# A barrier puts the straight-line function on the returning machine.
BARRIER = '  call void asm sideeffect "mfence", "~{memory}"()\n'


class StepAdmission(unittest.TestCase):
    def forward_plans(self, source, step_only):
        """The proposals the sweep submits, and its inventory counts."""
        with tempfile.TemporaryDirectory() as work:
            Path(work, "unit.ll").write_text(source)
            counts = Counter()
            rows = list(forward.candidates(Path(work), None, counts, step_only=step_only))
        return {key for _, row in rows for key in row["plans"]}, counts

    def ssa_rows(self, source):
        with tempfile.TemporaryDirectory() as work:
            Path(work, "ir").mkdir()
            Path(work, "ir/unit.ll").write_text(source)
            pack = Path(work, "pack.toml")
            pack.write_text("")
            inventory = {quote(fn["name"], safe="$") + "@unit.ll":
                         sha1(K.canon_fn(fn).encode()).hexdigest()[:16]
                         for fn in K.iter_functions(source)}
            return list(ssa.candidates(Path(work), None, pack, inventory))

    def ssa_keys(self, source):
        return {key for _, _, proposed in self.ssa_rows(source) for key in proposed}

    def published(self, source):
        with tempfile.TemporaryDirectory() as work:
            Path(work, "unit.ll").write_text(source)
            output = Path(work, "report.json")
            forward.replay(Path(work), None, output, loop_visits=0, step_only=True)
            rows = output.with_suffix(".jsonl").read_text().splitlines()
        return [key for row in rows for key in json.loads(row)["plans"]]

    def test_unresolved_operands_have_no_step_bound(self):
        shapes = {"straight": (straight, "step_bounds"),
                  "returning": (lambda load: straight(load, BARRIER), "returning_step_bounds"),
                  "loop": (latch, ssa.LOOPS)}
        for shape, (source, key) in shapes.items():
            with self.subTest(shape=shape):
                self.assertIn(key, self.ssa_keys(source(SCALAR)))
            for marker, entry in UNRESOLVED.items():
                with self.subTest(shape=shape, marker=marker):
                    # The loop-free sweep rows open an unread address.
                    if marker == "unsupported" and shape != "loop":
                        self.assertIn(key, self.ssa_keys(source(entry)))
                    else:
                        self.assertFalse(set(ssa.STEP_BOUNDS) & self.ssa_keys(source(entry)))
                    for step_only in (False, True):
                        plans, counts = self.forward_plans(source(entry), step_only)
                        self.assertFalse({"StepBound", "CallerBound"} & plans)
                        # The function stays in the inventory.
                        self.assertEqual((counts["total"], counts["cyclic"]),
                                         (1, int(step_only and shape == "loop")))

    def test_quoted_names_do_not_hide_unread_operands(self):
        # The first name opens what looks like an external call, which would
        # run on to the `ret :=` of the real one and hide the marker between.
        for name in ("v", '"z { callee := Callee.asm y"'):
            with self.subTest(name=name):
                source = straight(SCALAR).replace(
                    "  %v =", f"  %{name} = load volatile float, ptr %p\n"
                    "  %s = call i64 @llvm.bswap.i64(i64 1)\n  %v =")
                [(_, definition, proposed)] = self.ssa_rows(source)
                self.assertTrue(K.unresolved(definition))
                self.assertTrue(K.unshaped(definition))
                self.assertFalse(set(proposed) & set(ssa.STEP_BOUNDS))
                for step_only in (False, True):
                    plans, _ = self.forward_plans(source, step_only)
                    self.assertFalse({"StepBound", "CallerBound"} & plans)

    def test_unread_load_address_has_no_row(self):
        # The load lowers to an unmodelled instruction, which has no replay.
        source = straight("load volatile i32, ptr getelementptr (i32, ptr @g, i64 1)")
        self.assertEqual(self.ssa_rows(source), [])

    def test_external_call_operands_are_not_read(self):
        address = "ptr getelementptr (i32, ptr @g, i64 1)"
        call = straight(SCALAR, f"  call void @h({address})\n") + "declare void @h(ptr)\n"
        self.assertIn("returning_step_bounds", self.ssa_keys(call))
        # An intrinsic may run inside the model, so its operand is opened.
        swap = straight(SCALAR, "  %s = call i64 @llvm.bswap.i64(i64 ptrtoint "
                                "(ptr getelementptr (i32, ptr @g, i64 1) to i64))\n")
        # So is a later access to the address the external call was given.
        later = call.replace("  %v =", f"  store i32 1, {address}\n  %v =")
        for source in (swap, later):
            [(_, definition, proposed)] = self.ssa_rows(source)
            self.assertTrue(K.unresolved(definition))
            self.assertLessEqual(set(proposed) & set(ssa.STEP_BOUNDS), set(ssa.SHAPED))

    def test_unread_operands_are_bounded_by_shape(self):
        address = "ptr getelementptr (i32, ptr @g, i64 1)"
        for entry, before in (
                (SCALAR, f"  store i32 1, {address}\n"),
                ("add i64 0, ptrtoint (ptr @g to i64)", "  store ptr @g, ptr %p\n"),
                (SCALAR, "  store atomic i32 1, ptr %p seq_cst, align 4\n")):
            with self.subTest(entry=entry, before=before):
                source = straight(entry, before)
                [(row, definition, proposed)] = self.ssa_rows(source)
                # The definition, and so its receipt identity, is not restated.
                self.assertTrue(K.unresolved(definition))
                self.assertEqual(definition.count("\ndef "), 0)
                bounds = {k: v for k, v in proposed.items() if k in ssa.STEP_BOUNDS}
                self.assertTrue(bounds)
                for key, plan in bounds.items():
                    self.assertIn("StepBound.ForShape",
                                  ssa.certificate(0, "f", key, plan, unread=True))
                ssa.check([(row, definition, bounds)])
                for key, plan in bounds.items():
                    receipt = ssa.published(row, definition, key, plan)
                    self.assertEqual((receipt["form"], receipt["residual"]),
                                     ("block_shape", ["sourceShape"]))
                    self.assertEqual(receipt["definition_sha256"], row["definition_sha256"])
                # The forward sweep still withholds its bounds.
                for step_only in (False, True):
                    plans, _ = self.forward_plans(source, step_only)
                    self.assertFalse({"StepBound", "CallerBound"} & plans)

    def test_replay_names_each_theorem_form_of_a_mixed_stream(self):
        store = "  store atomic i32 1, ptr %p seq_cst, align 4\n"
        plain = straight(SCALAR)
        unread = straight(SCALAR, store).replace("@f(", "@g3(")[len(HEADER):]
        jump = (f"{HEADER}define void @j(ptr %p) {{\nentry:\n"
                '  callbr void asm sideeffect "jmp ${0:l}", "!i"() to label %a [label %b]\n'
                "a:\n  ret void\nb:\n  ret void\n}\n")[len(HEADER):]
        unread_jump = jump.replace("@j(", "@j4(").replace("entry:\n", "entry:\n" + store)
        source = plain + unread + jump + unread_jump
        with tempfile.TemporaryDirectory() as work:
            work = Path(work)
            (work / "ir").mkdir()
            (work / "ir/unit.ll").write_text(source)
            (work / "pack.toml").write_text("")
            inventory = {quote(fn["name"], safe="$") + "@unit.ll":
                         sha1(K.canon_fn(fn).encode()).hexdigest()[:16]
                         for fn in K.iter_functions(source)}
            result = ssa.replay(work, None, work / "pack.toml", work / "lock",
                                dict(function_hashes=inventory, functions_extracted=4),
                                {"unit.ll": {}})
            stream = (work / "step-bounds.jsonl").read_bytes()
            jumps = (work / "goto-step-bounds.jsonl").read_bytes()
        receipts = {r["name"]: (r.get("form"), r["residual"])
                    for r in map(json.loads, stream.decode().splitlines())}
        self.assertEqual(receipts, {"f": (None, []),
                                    "g3": ("block_shape", ["sourceShape"])})
        bounds = result["step_bounds"]
        self.assertEqual(bounds["theorem"], "Solver.EndToEnd.StepBound.verified")
        self.assertEqual(bounds["block_shape"],
                         dict(theorem="Solver.EndToEnd.StepBound.forShape",
                              residual=["sourceShape"], checked=1))
        self.assertEqual(bounds["tiers"]["ConditionallyMachineVerified"], 2)
        self.assertEqual(bounds["tiers"]["ClosedForProperty"], 1)
        self.assertEqual(bounds["receipts_sha256"], sha256(stream).hexdigest())
        receipts = {r["name"]: (r.get("form"), r["residual"])
                    for r in map(json.loads, jumps.decode().splitlines())}
        self.assertEqual(receipts, {"j": (None, []),
                                    "j4": ("block_shape", ["sourceShape"])})
        branching = bounds["asm_goto"]
        self.assertEqual(branching["theorem"], "Solver.EndToEnd.StepBound.verifiedBranching")
        self.assertEqual(branching["block_shape"],
                         dict(theorem="Solver.EndToEnd.StepBound.forShape",
                              residual=["sourceShape"], checked=1))
        self.assertEqual(branching["tiers"]["ConditionallyMachineVerified"], 2)
        self.assertEqual(branching["tiers"]["ClosedForProperty"], 1)
        self.assertEqual(branching["receipts_sha256"], sha256(jumps).hexdigest())

    def test_read_operands_close_the_bound(self):
        [(row, definition, proposed)] = self.ssa_rows(straight(SCALAR))
        receipt = ssa.published(row, definition, "step_bounds", proposed["step_bounds"])
        self.assertEqual(receipt["residual"], [])
        self.assertNotIn("form", receipt)

    def test_publication(self):
        self.assertEqual(self.published(latch(SCALAR)), ["StepBound"])
        self.assertEqual(self.published(latch(UNRESOLVED["unsized"])), [])
        rows = self.ssa_rows(latch(SCALAR))
        ssa.check([(row, definition, {ssa.LOOPS: proposed[ssa.LOOPS]})
                   for row, definition, proposed in rows])

    def test_returns_twice_has_no_caller_budget(self):
        named = caller("call void @g2()")
        indirect = caller("call void %p()", "")
        for source in (named, indirect):
            plans, _ = self.forward_plans(source, True)
            self.assertIn("CallerBound", plans)
            self.assertEqual(self.published(source), ["CallerBound"])
        self.assertIn("CallerBound", self.forward_plans(named, False)[0])
        for source in (named.replace("declare void @g2()", "declare void @g2() returns_twice"),
                       indirect.replace("call void %p()", "call void %p() returns_twice")):
            for step_only in (False, True):
                plans, counts = self.forward_plans(source, step_only)
                self.assertNotIn("CallerBound", plans)
                self.assertEqual(counts["total"], 1)
            self.assertEqual(self.published(source), [])


if __name__ == "__main__":
    unittest.main()
