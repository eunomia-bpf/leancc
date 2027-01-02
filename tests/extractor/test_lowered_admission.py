"""Pointer casts, checked arithmetic and aggregates in SSA certificates."""

from collections import defaultdict
from hashlib import sha1
from pathlib import Path
from io import StringIO
import json
import tempfile
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


HEADER = 'target datalayout = "e-p:64:64-i64:64"\n'


def parse(body, header=HEADER, params="ptr %p, i32 %x"):
    fn, = K.parse_ll(f"{header}define i64 @run({params}) {{\nentry:\n{body}}}\n")
    return fn


CASTS = """  %a = ptrtoint ptr %p to i64
  %q = inttoptr i64 %a to ptr
  %b = ptrtoint ptr %q to i32
  %r = zext i32 %b to i64
  ret i64 %r
"""
CHECKED = """  %s = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %x, i32 1)
  %v = extractvalue { i32, i1 } %s, 0
  %r = zext i32 %v to i64
  ret i64 %r
"""
AGGREGATE = """  %s = insertvalue { i64, i64 } poison, i64 1, 0
  %t = insertvalue { i64, i64 } %s, i64 2, 1
  %v = extractvalue { i64, i64 } %t, 0
  ret i64 %v
"""
INSERTED = """  %s = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %x, i32 1)
  %u = insertvalue { i32, i1 } %s, i1 1, 1
  %v = extractvalue { i32, i1 } %u, 0
  %r = zext i32 %v to i64
  ret i64 %r
"""


class LoweredAdmission(unittest.TestCase):
    def test_certificates_check(self):
        batch = []
        ordered = """  %v = load i32, ptr %p, align 4
  call void @out()
  store i32 %v, ptr %p, align 4
  ret i64 0
"""
        opaque = """  %s = call { i32, i1 } @out()
  %v = extractvalue { i32, i1 } %s, 0
  ret i64 0
"""
        for body in (CASTS, CHECKED, "  call void @out()\n" + CASTS, ordered,
                     AGGREGATE, opaque):
            fn = parse(body)
            plans = {k: v for k, v in ssa.plans(fn).items()
                     if k in ("read_only", "step_bounds")}
            plans.update(ssa.returning_plans(fn))
            out = StringIO()
            K.emit_lean_fn(out, fn)
            definition = out.getvalue().partition("\ndef asmSites_")[0]
            self.assertNotIn("Instr.extram ", definition)
            batch.append((dict(name=fn["name"]), definition, plans))
        self.assertEqual([sorted(plans) for _, _, plans in batch],
                         [["read_only", "step_bounds"], ["read_only", "step_bounds"],
                          ["returning_read_only", "returning_step_bounds"],
                          ["returning_access_order", "returning_step_bounds"],
                          ["read_only", "step_bounds"],
                          ["returning_read_only", "returning_step_bounds"]])
        ssa.check(batch)

    def test_asm_goto_steps(self):
        fn = parse("""  callbr void asm sideeffect "", "!i,!i"() to label %out [label %one, label %far]
out:
  ret i64 0
one:
  ret i64 1
far:
  br label %out
""")
        self.assertEqual(ssa.plans(fn), {})
        plans = ssa.returning_plans(fn)
        self.assertEqual(plans, {ssa.GOTOS: dict(ranks={"far": 1, "entry": 2}, limit=3)})
        out = StringIO()
        K.emit_lean_fn(out, fn)
        definition = out.getvalue().partition("\ndef asmSites_")[0]
        self.assertIn('"out" ["one", "far"]', definition)
        row = dict(name=fn["name"])
        with tempfile.NamedTemporaryFile() as guard:
            ssa.check([(row, definition, plans)], guard)
            with self.assertRaises(Exception):
                short = dict(plans[ssa.GOTOS], limit=2)
                ssa.check([(row, definition, {ssa.GOTOS: short})], guard)
        # An output has no recorded destination register, so it is not resumed.
        # Without a written result name LLVM still assigns the next slot.
        for result in ("%v = ", ""):
            output = parse(f"""  {result}callbr i32 asm "", "=r,!i"() to label %out [label %one]
out:
  ret i64 0
one:
  ret i64 1
""")
            self.assertEqual(ssa.returning_plans(output), {})
    def test_mixed_asm_goto_does_not_stop_replay(self):
        def function(name, body):
            return (f"define void @{name}() {{\nentry:\n{body}"
                    '  callbr void asm sideeffect "jmp ${0:l}", "!i"()'
                    " to label %a [label %b]\n"
                    "a:\n  ret void\nb:\n  ret void\n}\n")

        fence = '  call void asm sideeffect "mfence", "~{memory}"()\n'
        blank = '  call void asm sideeffect "", "~{memory}"()\n'
        # The mixed function comes first, so the controls show iteration continued.
        source = HEADER + function("mixed", fence) + function("pure", "") + function("fenced", blank)
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            (work / "ir").mkdir()
            (work / "ir/input.ll").write_text(source)
            inventory = {f'{fn["name"]}@input.ll': sha1(K.canon_fn(fn).encode()).hexdigest()[:16]
                         for fn in K.parse_ll(source)}
            pack = ROOT / "tests/extractor/preempt.toml"
            batch = list(ssa.candidates(work, None, pack, inventory))
        self.assertEqual({row["name"]: sorted(plans) for row, _, plans in batch},
                         {"pure": [ssa.GOTOS], "fenced": [ssa.GOTOS]})
        with tempfile.NamedTemporaryFile() as guard:
            ssa.check(batch, guard)

    def test_unnamed_asm_goto_output_gets_no_receipt(self):
        def function(name, ty, constraints, value):
            return (f"define {ty} @{name}() {{\nentry:\n"
                    f'  callbr {ty} asm sideeffect "jmp ${{0:l}}", "{constraints}"()'
                    " to label %a [label %b]\n"
                    f"a:\n  ret {value}\nb:\n  ret {value}\n}}\n")

        # The output function comes first, so the control shows iteration continued.
        source = (HEADER + function("out", "i32", "=r,!i", "i32 0")
                  + function("pure", "void", "!i", "void"))
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            (work / "ir").mkdir()
            (work / "ir/input.ll").write_text(source)
            inventory = {f'{fn["name"]}@input.ll': sha1(K.canon_fn(fn).encode()).hexdigest()[:16]
                         for fn in K.parse_ll(source)}
            pack = ROOT / "tests/extractor/preempt.toml"
            ssa.replay(work, None, pack, work / "lock",
                       dict(function_hashes=inventory, functions_extracted=len(inventory)),
                       defaultdict(dict))
            receipts = (work / "goto-step-bounds.jsonl").read_text().splitlines()
        self.assertEqual([json.loads(line)["name"] for line in receipts], ["pure"])

    def test_inserted_pair_field_is_admitted(self):
        fn = parse(INSERTED)
        out = StringIO()
        K.emit_lean_fn(out, fn)
        definition = out.getvalue().partition("\ndef asmSites_")[0]
        self.assertIn("Instr.insertvalue", definition)
        self.assertNotIn("Instr.extram ", definition)
        self.assertEqual(sorted(ssa.plans(fn)), ["read_only", "step_bounds"])

    def test_unmodelled_forms_stay_out(self):
        narrow = parse(CASTS, header='target datalayout = "e-p:32:32"\n')
        self.assertIsNone(ssa.step_plan(narrow))
        self.assertFalse(ssa.read_only_candidate(narrow))


if __name__ == "__main__":
    unittest.main()
