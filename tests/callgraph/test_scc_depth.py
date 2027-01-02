"""Replay saved continuation bounds on direct, indirect and recursive imports."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class ContinuationDepthTest(unittest.TestCase):
    def test_structural_argument_must_be_a_field(self):
        sys.path.insert(0, str(ROOT / "solver/Solver/CallGraph"))
        import replay

        ir = """define void @descend(ptr %root) {
entry:
  %empty = icmp eq ptr %root, null
  br i1 %empty, label %done, label %visit
visit:
  %p = getelementptr i8, ptr %root, i64 8
  %child = load ptr, ptr %p
  call void @descend(ptr %child)
  br label %done
done:
  ret void
}
"""
        rows, _, bodies, ranked = replay.propose({"tree.ll": ir}, None)
        self.assertEqual(ranked[0]["fields"], [8])
        proof = replay.scc.render_ranked(rows, ranked)
        head = "import Solver.CallGraph.SccSummary\nimport Solver.AxiomGate\nopen Klean.Llvm\n"
        body = bodies[0][0]
        forged = body.replace('args := [(Val.reg "child")]', 'args := [(Val.reg "root")]')
        self.assertNotEqual(body, forged)
        for source, status in ((body, 0), (forged, 1)):
            result = subprocess.run(
                ["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", "--stdin"],
                input=head + f"namespace Input0\n{source}\nend Input0\n" + proof,
                text=True, capture_output=True, cwd=ROOT)
            log = result.stdout + result.stderr
            self.assertEqual(result.returncode, status, log)
            if status:
                self.assertIn("recursive proof failed", log)
                self.assertIn("decide", log)
                self.assertNotRegex(log.lower(), "out of memory|killed|stack overflow|unknown identifier")

    def test_guarded_and_argument_resets_need_the_same_field(self):
        sys.path.insert(0, str(ROOT / "solver/Solver/CallGraph"))
        import replay

        ir = """define void @copy(ptr %p, ptr %q) {
entry:
  %a = getelementptr i8, ptr %p, i64 8
  %b = getelementptr i8, ptr %p, i64 16
  %x = load ptr, ptr %a
  %y = load ptr, ptr %b
  %stop = icmp eq ptr %p, null
  br i1 %stop, label %done, label %test
test:
  %eq = icmp eq ptr %x, %y
  br i1 %eq, label %done, label %reset
reset:
  store ptr %y, ptr %a
  call void @copy(ptr %p, ptr %q)
  br label %done
done:
  ret void
}

define void @pass(ptr %p, ptr %q) {
entry:
  %a = getelementptr i8, ptr %p, i64 8
  %x = load ptr, ptr %a
  %eq = icmp eq ptr %x, %q
  br i1 %eq, label %done, label %reset
reset:
  call void @pass(ptr %p, ptr %x)
  br label %done
done:
  ret void
}
"""
        rows, _, _, ranked = replay.propose({"input.ll": ir}, None)
        self.assertEqual({r["measure"] for r in ranked.values()}, {"fieldArgument 0", "guardedGap"})
        proof = replay.scc.render_ranked(rows, ranked)
        head = "import Solver.CallGraph.SccSummary\nimport Solver.AxiomGate\nopen Klean.Llvm\n"
        for source in (ir, ir.replace("store ptr %y", "store ptr %x"),
                       ir.replace("label %done, label %test", "label %reset, label %test"),
                       ir.replace("call void @pass(ptr %p, ptr %x)", "call void @pass(ptr %p, ptr %q)")):
            inputs = replay.propose({"input.ll": source}, None)[2]
            code = "".join(f"namespace Input{i}\n{fn}\nend Input{i}\n" for i, (fn, _) in inputs.items())
            result = subprocess.run(
                ["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", "--stdin"],
                input=head + code + proof, text=True, capture_output=True, cwd=ROOT)
            log = result.stdout + result.stderr
            self.assertEqual(result.returncode, int(source != ir), log)
            if source != ir:
                self.assertIn("recursive proof failed", log)
                self.assertIn("decide", log)
                self.assertNotRegex(log.lower(), "out of memory|killed|stack overflow|unknown identifier")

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
            return subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", "--stdin"],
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
            accepted = subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", "--stdin"],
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
                rejected = subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", "--stdin"],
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

    def test_symbol_reset_needs_a_binding(self):
        sys.path.insert(0, str(ROOT / "solver/Solver/CallGraph"))
        import replay

        ir = """@weak_obj = extern_weak global i8
@other = global i8 0
define void @walk(ptr %p) {
entry:
  %none = icmp eq ptr %p, null
  br i1 %none, label %body, label %done
body:
  call void @walk(ptr @weak_obj)
  br label %done
done:
  ret void
}
"""
        rows, _, bodies, ranked = replay.propose({"input.ll": ir}, None)
        (i, plan), = ranked.items()
        self.assertEqual(plan["nonnull_globals"], ["weak_obj"])
        proof = replay.scc.render_ranked(rows, ranked)
        name = f'Input{i}.fn_walk'
        spec = f"⟨{plan['arg']}, .isNull⟩"
        bound = f"Solver.CallGraph.Ranked.Bound (fun n => if n = {{}} then 4096 else 0) {name} {spec}"
        head = "import Solver.CallGraph.SccSummary\nimport Solver.AxiomGate\nopen Klean.Llvm\n"
        code = (head + f"namespace Input{i}\n{bodies[i][0]}\nend Input{i}\n" + proof
                # The projected depth stays; only an execution reading needs the symbol.
                + f'\nexample : {bound.format(json.dumps("weak_obj"))} := by decide +kernel'
                + f'\nexample : ¬ {bound.format(json.dumps("other"))} := by decide +kernel'
                + f'\nexample : ¬ Solver.CallGraph.Ranked.Bound (fun _ => 0) {name} {spec} := by decide +kernel\n')

        def check(source):
            return subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", "--stdin"],
                                  cwd=ROOT, input=source, text=True, capture_output=True)

        accepted = check(code)
        self.assertEqual(accepted.returncode, 0, accepted.stdout + accepted.stderr)
        # Evidence for a different symbol does not discharge the premise.
        substituted = check(code + f'example : {bound.format(json.dumps("other"))} := by decide +kernel\n')
        self.assertNotEqual(substituted.returncode, 0)
        # Neither does a receipt that drops the required name.
        dropped = check(code.replace('= ["weak_obj"] :=', '= [] :='))
        self.assertNotEqual(dropped.returncode, 0)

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
