"""Replay saved continuation bounds on direct, indirect and recursive imports."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class ContinuationDepthTest(unittest.TestCase):
    def test_ranked_reset_and_variable_latch(self):
        sys.path.insert(0, str(ROOT / "solver/Solver/CallGraph"))
        import replay

        ir = """define void @flush(ptr %base, ptr %other) {
entry:
  %a = getelementptr i8, ptr %base, i64 8
  %b = getelementptr i8, ptr %base, i64 16
  %x = load ptr, ptr %a
  %y = load ptr, ptr %b
  %same = icmp eq ptr %x, %y
  br i1 %same, label %end, label %copy
copy:
  store ptr %y, ptr %a
  call void @flush(ptr %base, ptr %other)
  br label %end
end:
  ret void
}

define void @walk(i32 %n, i32 %limit) {
entry:
  %stop = icmp eq i32 %n, 0
  br i1 %stop, label %end, label %start
start:
  %dec = sub i32 %n, 1
  br label %loop
loop:
  %i = phi i32 [ 0, %start ], [ %next, %loop ]
  call void @walk(i32 %dec, i32 %limit)
  %next = add i32 %i, 1
  %more = icmp ult i32 %next, %limit
  br i1 %more, label %loop, label %end
end:
  ret void
}
"""
        rows, _, bodies, ranked = replay.propose({"input.ll": ir}, None)
        self.assertEqual(len(ranked), 2)
        self.assertTrue(all(p["order"] for p in ranked.values()))
        proof = replay.scc.render_ranked(rows, ranked)

        def check(inputs):
            head = "import Solver.CallGraph.SccSummary\nimport Solver.AxiomGate\nopen Klean.Llvm\n"
            code = "".join(f"namespace Input{i}\n{fn}\nend Input{i}\n" for i, (fn, _) in inputs.items())
            return subprocess.run(["lake", "env", "lean", "-j1", "-M3200", "-DwarningAsError=true", "--stdin"],
                                  cwd=ROOT, input=head + code + proof, text=True, capture_output=True)

        ok = check(bodies)
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
        for change in (ir.replace("store ptr %y", "store ptr %x"),
                       ir.replace("call void @flush(ptr %base", "call void @flush(ptr %other"),
                       ir.replace("icmp ult", "icmp ule"), ir.replace("add i32 %i, 1", "add i32 %i, 0")):
            rejected = check(replay.propose({"input.ll": change}, None)[2])
            self.assertNotEqual(rejected.returncode, 0)
            self.assertEqual(rejected.stdout.count("recursive proof failed"), 1, rejected.stdout)

    def test_ranked_self_calls(self):
        ir = """define void @down(i32 %n) {
entry:
  %zero = icmp eq i32 %n, 0
  br i1 %zero, label %done, label %body
body:
  %smaller = add i32 %n, -1
  call void @down(i32 %smaller)
  br label %done
done:
  ret void
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "rank.ll"
            path.write_text(ir + ir.replace("@down", "@same").replace("i32 %smaller)", "i32 %n)")
                            + ir.replace("@down", "@wrap").replace("icmp eq", "icmp ne")
                            + ir.replace("@down", "@spin").replace("br label %done", "br label %body"))
            report = path.with_suffix(".json")
            proof = path.with_suffix(".lean")
            subprocess.run([sys.executable, "solver/flow/scc_summary.py", "--ir", path,
                            "--json", report, "--out-lean", proof], cwd=ROOT, stdout=subprocess.PIPE, check=True)
            # A forged proposal must fail even if the producer is bypassed.
            # Forge one ranked function at a time: the depth-only (`down`,
            # steps = true) and block-bound (`spin`, steps = false) checkers
            # must each reject their own forgery, not merely one of them.
            import re as _re
            code = proof.read_text()
            accepted = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--stdin"],
                                      cwd=ROOT, input=code, text=True, capture_output=True)
            self.assertEqual(accepted.returncode, 0, accepted.stdout + accepted.stderr)
            for name in ("down", "spin"):
                match = _re.search(r"theorem ranked\d+ : Solver\.CallGraph\.Ranked\.Verified "
                                   r"Input(\d+)\.fn_" + name + r" ", code)
                self.assertIsNotNone(match, name)
                parts = code.split("\nnamespace Input")
                segment = parts[int(match.group(1)) + 1]
                self.assertEqual(segment.count('args := [(Val.reg "smaller")]'), 1, name)
                parts[int(match.group(1)) + 1] = segment.replace(
                    'args := [(Val.reg "smaller")]', 'args := [(Val.reg "n")]', 1)
                rejected = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--stdin"],
                                          cwd=ROOT, input="\nnamespace Input".join(parts),
                                          text=True, capture_output=True)
                self.assertNotEqual(rejected.returncode, 0, name)
                self.assertEqual(rejected.stdout.count("recursive proof failed"), 1, name)
                self.assertIn(f'Input{match.group(1)}.fn_{name}', rejected.stdout, name)
            result = json.loads(report.read_text())
        rows = {r["name"]: r for r in result["rows"]}
        self.assertEqual(result["stats"]["ranked"]["candidates"], 4)
        self.assertEqual(result["stats"]["ranked"]["block_bound"], 1)
        self.assertTrue(rows["down"]["ranked"]["order"])
        self.assertNotIn("ranked", rows["same"])
        self.assertNotIn("ranked", rows["wrap"])
        # Finite nesting alone cannot discharge a looping continuation.
        self.assertFalse(rows["spin"]["ranked"]["order"])

    def test_saved_continuations(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / "report.json"
            cmd = [sys.executable, "solver/flow/scc_summary.py", "--ir",
                   "tests/callgraph/payload.ll", "--json", report]
            subprocess.run([*cmd, "--propose-only"], cwd=ROOT, check=True, stdout=subprocess.PIPE)
            proposal = json.loads(report.read_text())
            self.assertTrue(all("step_bound" not in r for r in proposal["rows"]))

            subprocess.run(cmd, cwd=ROOT, check=True, stdout=subprocess.PIPE)
            replay = json.loads(report.read_text())

        rows = {r["name"]: r for r in replay["rows"]}
        self.assertEqual(replay["stats"]["step_bound"]["depth_theorem"],
                         "Solver.CallGraph.Budget.depthVerified")
        self.assertEqual(rows["first"]["step_bound"]["saved_continuations"], 0)
        self.assertEqual(rows["second"]["step_bound"]["saved_continuations"], 1)
        # An unrelated leaf appears after both earlier definitions.
        self.assertEqual(rows["bad"]["step_bound"]["saved_continuations"], 0)
        # The first table includes a wrapper. The second has two leaves.
        nested = rows["save_table"]["step_bound"]
        self.assertEqual(nested["saved_continuations"], 2)
        self.assertEqual(nested["limit"], 12)
        self.assertEqual(rows["reject_mixed"]["step_bound"]["saved_continuations"], 1)
        for name in ("left", "right", "save_recursive"):
            self.assertNotIn("step_bound", rows[name])

    def test_ineligible_ranked_proposals_do_not_suppress_valid_ones(self):
        # The Lean checker requires 1 < w for an slt rank and 1 <= w <= 64
        # for a variable latch. Ineligible proposals must be dropped here,
        # or one bad function kills the single RankProof module for all.
        sys.path.insert(0, str(ROOT / "solver/Solver/CallGraph"))
        import replay

        def slt(name, ty):
            return f"""define void @{name}({ty} %n) {{
entry:
  %c = icmp slt {ty} %n, 1
  br i1 %c, label %exit, label %rec
rec:
  %m = add {ty} %n, -1
  call void @{name}({ty} %m)
  br label %exit
exit:
  ret void
}}
"""

        def latch(name, ty):
            return f"""define void @{name}({ty} %n, {ty} %limit) {{
entry:
  %stop = icmp eq {ty} %n, 0
  br i1 %stop, label %end, label %start
start:
  %dec = sub {ty} %n, 1
  br label %loop
loop:
  %i = phi {ty} [ 0, %start ], [ %next, %loop ]
  call void @{name}({ty} %dec, {ty} %limit)
  %next = add {ty} %i, 1
  %more = icmp ult {ty} %next, %limit
  br i1 %more, label %loop, label %end
end:
  ret void
}}
"""

        rows, _, bodies, ranked = replay.propose(
            {"input.ll": slt("narrow", "i1") + slt("wide", "i32") + latch("huge", "i65")}, None)
        by_name = {rows[i]["name"]: plan for i, plan in ranked.items()}
        self.assertNotIn("narrow", by_name)
        self.assertIn("wide", by_name)
        # The i65 latch keeps a depth-only proposal, without a loop bound.
        self.assertIn("huge", by_name)
        self.assertEqual(by_name["huge"]["order"], [])
        self.assertIsNone(by_name["huge"]["loop"])
        self.assertTrue(by_name["wide"]["order"])
        # The shared RankProof module carries only the two eligible plans.
        self.assertEqual(replay.scc.render_ranked(rows, ranked).count("theorem ranked"), 2)

    def test_two_self_calls_in_one_block_get_no_ranked_receipt(self):
        # SccSummary.project records at most one self-call per block, so a
        # second direct self-call in the same block can never replay. The
        # fallback must decline the function before selecting a measure;
        # an otherwise identical single-call function keeps its bound.
        sys.path.insert(0, str(ROOT / "solver/Solver/CallGraph"))
        import replay

        def fn(name, call_count):
            calls = "\n".join(f"  call void @{name}(i32 %m)" for _ in range(call_count))
            return f"""define void @{name}(i32 %n) {{
entry:
  %c = icmp slt i32 %n, 1
  br i1 %c, label %exit, label %rec
rec:
  %m = add i32 %n, -1
{calls}
  br label %exit
exit:
  ret void
}}
"""

        rows, _, bodies, ranked = replay.propose(
            {"input.ll": fn("twice", 2) + fn("once", 1)}, None)
        by_name = {rows[i]["name"]: plan for i, plan in ranked.items()}
        self.assertNotIn("twice", by_name)
        self.assertIn("once", by_name)
        self.assertTrue(by_name["once"]["order"])
        self.assertEqual(by_name["once"]["measure"], "unsigned")
        # The shared RankProof module carries only the single-call plan.
        self.assertEqual(replay.scc.render_ranked(rows, ranked).count("theorem ranked"), 1)

    def test_nondecreasing_self_call_rejected(self):
        # Forging `first` into a self-call with the same argument makes its
        # component recursive. The replay must still succeed, but no step
        # bound may be claimed for the recursive function or its caller;
        # an unchanged leaf keeps its bound as a control.
        source = (ROOT / "tests/callgraph/payload.ll").read_text()
        forged = source.replace(
            "define internal i32 @first(i32 %x) {\nentry:\n  %a = and i32 %x, 127\n  ret i32 %a",
            "define internal i32 @first(i32 %x) {\nentry:\n  %a = call i32 @first(i32 %x)\n  ret i32 %a")
        self.assertNotEqual(forged, source)
        with tempfile.TemporaryDirectory() as tmp:
            ir = Path(tmp) / "forged.ll"
            ir.write_text(forged)
            report = Path(tmp) / "report.json"
            subprocess.run([sys.executable, "solver/flow/scc_summary.py", "--ir", str(ir),
                            "--json", str(report)], cwd=ROOT, check=True, stdout=subprocess.PIPE)
            rows = {r["name"]: r for r in json.loads(report.read_text())["rows"]}
        self.assertNotIn("step_bound", rows["first"])
        self.assertNotIn("step_bound", rows["second"])
        self.assertEqual(rows["bad"]["step_bound"]["limit"], 1)


if __name__ == "__main__":
    unittest.main()
