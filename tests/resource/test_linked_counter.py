"""Replay linked guarded counters and reject stale SSA, branches and data addresses."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
import linked_counter
from resource_tx import boolean_branches


IR = '''\
target triple = "x86_64-pc-linux-gnu"
@depth = dso_local global i64 0
declare void @llvm.assume(i1)
define void @invoke_pair() {
entry:
  call void asm "incq %gs:$0", "=*m,*m,~{dirflag},~{fpsr},~{flags}"(ptr nonnull elementtype(i64) @depth, ptr nonnull elementtype(i64) @depth)
  %z = call i8 asm sideeffect "decq %gs:$0", "=*m,={@cce},*m,~{memory},~{dirflag},~{fpsr},~{flags}"(ptr nonnull elementtype(i64) @depth, ptr nonnull elementtype(i64) @depth)
  %valid = icmp ult i8 %z, 2
  call void @llvm.assume(i1 %valid)
  %flag = trunc i8 %z to i1
  br i1 %flag, label %cold, label %done, !prof !0
cold:
  call void asm sideeffect "nop", "~{memory}"()
  br label %done
done:
  ret void
}
!0 = !{!"branch_weights", i32 1, i32 2000}
!llvm.module.flags = !{!1}
!1 = !{i32 4, !"cf-protection-branch", i32 1}
'''


# The taken data branch skips an unproved operation. Both load results
# are live across the update, and the final arithmetic follows DEC.
ROUTED = IR[IR.index("define"):IR.index("!0 =")].replace(
    "void @invoke_pair()", "i64 @read_pair(ptr %p)").replace(
    "  %z =", """  %v = load volatile i64, ptr %p
  %empty = icmp eq i64 %v, 0
  br i1 %empty, label %release, label %slow, !prof !2
slow:
  store volatile i64 0, ptr %p
  br label %release
release:
  %next = getelementptr i64, ptr %p, i64 1
  %w = load volatile i64, ptr %next
  %z =""").replace("ret void", """%sum = add i64 %v, %w
  ret i64 %sum""") + '!2 = !{!"branch_weights", i32 1, i32 2000}\n'


BODY = IR[IR.index("define"):IR.index("!0 =")]
CALLEE = BODY.replace("invoke_pair()", "inner() noinline")
CALLER = BODY.replace("invoke_pair()", "outer()").replace("  %z =", "  call void @inner()\n  %z =")
# Same direct-call shape, but the callee reaches RET with one live update.
LEAK = CALLEE.split("  %z =")[0].replace("inner()", "leak()").replace(
    'asm "incq', 'asm sideeffect "incq') + "  ret void\n}\n"
UNBALANCED = CALLER.replace("outer()", "bad_outer()").replace("inner()", "leak()")
IMMEDIATE = BODY.replace("invoke_pair()", "arithmetic()").replace(
    "incq ", "addq $$1, ").replace("decq ", "subq $$1, ")


class CounterTest(unittest.TestCase):
    def test_dependencies(self):
        result = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true",
                                 ROOT / "tests/resource/preempt_deps.lean"], cwd=ROOT,
                                env=dict(os.environ, LEAN_NUM_THREADS="1"), text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertEqual(result.returncode, 0, result.stdout)
        # Current fast paths apply CounterTransfer.transfer directly;
        # CounterTransfer.routed is no longer on either root's path.
        documented = {
            ("Solver.EndToEnd.LinkedCounter.closed", "Iris.BI.sep_mono_left"):
                "Solver.EndToEnd.LinkedCounter.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.FlowOwnership.verified -> UPred.ownM_update_frame -> Iris.BI.sep_mono_left",
            ("Solver.EndToEnd.LinkedCounter.closed", "UPred.bupd_ownM_update"):
                "Solver.EndToEnd.LinkedCounter.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.FlowOwnership.verified -> UPred.ownM_update_frame -> UPred.bupd_ownM_update",
            ("Solver.EndToEnd.LinkedCounter.closed", "MoverLogic.thread_effect_reducible"):
                "Solver.EndToEnd.LinkedCounter.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.CounterTransfer.reducible -> MoverLogic.thread_effect_reducible",
            ("Solver.EndToEnd.LinkedCounter.closed", "MoverLogic.right_commute_state"):
                "Solver.EndToEnd.LinkedCounter.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.CounterTransfer.moves -> MoverLogic.right_commute_state",
            ("Solver.EndToEnd.LinkedCounter.Fast.replay", "Iris.BI.sep_mono_left"):
                "Solver.EndToEnd.LinkedCounter.Fast.replay -> Solver.EndToEnd.LinkedCounter.Fast.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.FlowOwnership.verified -> UPred.ownM_update_frame -> Iris.BI.sep_mono_left",
            ("Solver.EndToEnd.LinkedCounter.Fast.replay", "UPred.bupd_ownM_update"):
                "Solver.EndToEnd.LinkedCounter.Fast.replay -> Solver.EndToEnd.LinkedCounter.Fast.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.FlowOwnership.verified -> UPred.ownM_update_frame -> UPred.bupd_ownM_update",
            ("Solver.EndToEnd.LinkedCounter.Fast.replay", "MoverLogic.thread_effect_reducible"):
                "Solver.EndToEnd.LinkedCounter.Fast.replay -> Solver.EndToEnd.LinkedCounter.Fast.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.CounterTransfer.reducible -> MoverLogic.thread_effect_reducible",
            ("Solver.EndToEnd.LinkedCounter.Fast.replay", "MoverLogic.right_commute_state"):
                "Solver.EndToEnd.LinkedCounter.Fast.replay -> Solver.EndToEnd.LinkedCounter.Fast.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.CounterTransfer.moves -> MoverLogic.right_commute_state",
        }
        endpoints = {key[1] for key in documented}
        emitted = {}
        for line in result.stdout.splitlines():
            parts = line.split(" -> ")
            if len(parts) >= 2 and parts[0] in {key[0] for key in documented} \
                    and parts[-1] in endpoints:
                key = (parts[0], parts[-1])
                self.assertNotIn(key, emitted, f"duplicate emitted path for {key}: {result.stdout}")
                emitted[key] = line
        for key, want in documented.items():
            self.assertIn(key, emitted, result.stdout)
            self.assertEqual(emitted[key], want,
                             f"{key}: documented {want!r} != emitted {emitted[key]!r}")
        self.assertEqual(len(emitted), len(documented), result.stdout)
        # Negative guard: re-inserting the removed routed hop must not
        # match the emitted fast path (the stale spelling this test guards).
        key = ("Solver.EndToEnd.LinkedCounter.Fast.replay", "Iris.BI.sep_mono_left")
        stale = documented[key].replace(
            "Fast.closed -> Solver.Certificate.CounterTransfer.transfer",
            "Fast.closed -> Solver.Certificate.CounterTransfer.routed -> Solver.Certificate.CounterTransfer.transfer")
        self.assertNotEqual(emitted[key], stale,
                            "emitted fast path unexpectedly routes through CounterTransfer.routed")

    def test_boolean_walk(self):
        text = IR.replace("invoke_pair()", "invoke_pair(i1 %p)").replace(
            "entry:", "entry:\n  br i1 %p, label %take, label %done\ntake:")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "pair.ll").write_text(text)
            pack = root / "pair.toml"
            pack.write_text((ROOT / "tests/extractor/preempt.toml").read_text().replace(
                "__preempt_count", "depth"))
            _, [(row, (obj, key, fn))] = linked_counter.candidates(
                root, linked_counter.summary.load_pack(pack))
            view = boolean_branches(fn)
            self.assertEqual(fn["blocks"][0][1][-1]["cond"], "%p")
            self.assertEqual(view["blocks"][1], fn["blocks"][1])
            self.assertEqual(linked_counter.route(view, row, obj, key, ["jne", "inc", "dec"], 0),
                             ([0, 1], [3]))
            for events in (["je", "inc", "dec"], ["jne", "inc"], ["jne", "dec", "inc"]):
                self.assertIsNone(linked_counter.route(view, row, obj, key, events, 0))

    def test_repeated_condition_assignments(self):
        body = IR[IR.index("define"):IR.index("!0 =")].replace(
            "void @invoke_pair()", "void @invoke_pair(i1 %p)").replace(
            '  call void asm "incq', 'pair:\n  call void asm "incq')

        def route(prefix, events):
            text = (IR[:IR.index("define")] + body.replace(
                "entry:", "entry:\n" + prefix, 1) + IR[IR.index("!0 ="):])
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "pair.ll").write_text(text)
                pack = root / "pair.toml"
                pack.write_text((ROOT / "tests/extractor/preempt.toml").read_text().replace(
                    "__preempt_count", "depth"))
                _, [(row, (obj, key, fn))] = linked_counter.candidates(
                    root, linked_counter.summary.load_pack(pack))
                return linked_counter.route(boolean_branches(fn), row, obj, key, events, 0)

        same = ("  br i1 %p, label %second, label %done\n"
                "second:\n  br i1 %p, label %pair, label %done")
        opposite = ("  br i1 %p, label %second, label %done\n"
                    "second:\n  br i1 %p, label %done, label %pair")
        reconverge = ("  br i1 %p, label %second, label %other\n"
                      "second:\n  br i1 %p, label %pair, label %done\n"
                      "other:\n  br i1 %p, label %pair, label %done")
        # Same-arm repetition reaches the pair with a repeated truth value.
        self.assertEqual(route(same, ["jne", "jne", "inc", "dec"]), ([0, 1, 2], [4]))
        self.assertIsNone(route(same, ["jne", "je", "inc", "dec"]))
        # Opposite arms of one SSA value cannot both be taken.
        self.assertIsNone(route(opposite, ["jne", "je", "inc", "dec"]))
        self.assertIsNone(route(opposite, ["jne", "jne", "inc", "dec"]))
        # Pruning one path's assignment keeps the feasible alternative.
        self.assertEqual(route(reconverge, ["jne", "jne", "inc", "dec"]), ([0, 1, 3], [5]))
        self.assertIsNone(route(reconverge, ["jne", "je", "inc", "dec"]))
        self.assertIsNone(route(reconverge, ["je", "jne", "inc", "dec"]))

    def test_literal_condition_arms(self):
        def route(cond, jump):
            text = IR.replace("invoke_pair()", "invoke_pair(i1 %p)").replace(
                "entry:", f"entry:\n  br i1 {cond}, label %take, label %done\ntake:")
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "pair.ll").write_text(text)
                (root / "pair.toml").write_text(
                    (ROOT / "tests/extractor/preempt.toml").read_text().replace(
                        "__preempt_count", "depth"))
                _, [(row, (obj, key, fn))] = linked_counter.candidates(
                    root, linked_counter.summary.load_pack(root / "pair.toml"))
            return linked_counter.route(boolean_branches(fn), row, obj, key,
                                       [jump, "inc", "dec"], 0)

        # The true arm reaches the pair under either jump polarity.
        for cond in ("true", "1"):
            for jump in ("jne", "je"):
                self.assertEqual(route(cond, jump), ([0, 1], [3]))
        # Literal false takes the other arm; undef and poison are impossible.
        for cond in ("false", "0", "undef", "poison"):
            for jump in ("jne", "je"):
                self.assertIsNone(route(cond, jump))

    def test_dead_branch_facts_coalesce(self):
        def chain(diamonds):
            params = ", ".join(f"i1 %a{i}" for i in range(diamonds))
            body = f"define void @invoke_pair({params}) {{\nentry:\n"
            for i in range(diamonds):
                body += (f"  %c{i} = xor i1 %a{i}, false\n"
                         f"  br i1 %c{i}, label %l{i}, label %r{i}\n"
                         f"l{i}:\n  br label %j{i}\nr{i}:\n  br label %j{i}\nj{i}:\n")
            body += ('  call void asm "incq %gs:$0", "=*m,*m,~{dirflag},'
                     '~{fpsr},~{flags}"(ptr nonnull elementtype(i64) @depth, '
                     'ptr nonnull elementtype(i64) @depth)\n')
            body += IR[IR.index("  %z ="):]
            text = IR[:IR.index("define")] + body
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "diamond.ll").write_text(text)
                (root / "pair.toml").write_text(
                    (ROOT / "tests/extractor/preempt.toml").read_text().replace(
                        "__preempt_count", "depth"))
                _, [(row, (obj, key, fn))] = linked_counter.candidates(
                    root, linked_counter.summary.load_pack(root / "pair.toml"))
            profile = {}
            found = linked_counter.route(boolean_branches(fn), row, obj, key,
                                        ["jne"] * diamonds + ["inc", "dec"], 0,
                                        profile=profile)
            return bool(found), profile["dequeued"], profile["states"]

        previous = None
        for diamonds, states in ((4, (18, 14)), (8, (34, 26)), (12, (50, 38))):
            found, dequeued, visited = chain(diamonds)
            self.assertTrue(found)
            self.assertEqual((dequeued, visited), states)
            if previous is not None:
                self.assertEqual(dequeued - previous, 16)
            previous = dequeued

    def test_switch_and_unknown_effects(self):
        text = IR.replace("invoke_pair()", "invoke_pair(i32 %n)").replace(
            "entry:", "entry:\n  switch i32 %n, label %take [ i32 3, label %done\n"
            "    i32 9, label %done ]\ntake:")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "pair.ll").write_text(text)
            pack = root / "pair.toml"
            pack.write_text((ROOT / "tests/extractor/preempt.toml").read_text().replace(
                "__preempt_count", "depth"))
            _, [(row, (obj, key, fn))] = linked_counter.candidates(
                root, linked_counter.summary.load_pack(pack))

        def match(source, events, stores=0):
            return linked_counter.route(source, row, obj, key, events, stores)

        events = ["jne", "jne", "inc", "dec"]
        self.assertEqual(match(fn, events), ([0, 1], [3]))
        self.assertIsNone(match(fn, ["jne", "jne", "dec", "inc"]))
        self.assertIsNone(match(fn, events[:-1]))
        self.assertIsNone(match(fn, [*events[:3], ("call", "unknown"), "dec"]))
        # A matching store count is insufficient for an unknown write.
        body = fn["blocks"][1][1]
        body.insert(1, dict(op="store", raw="store i64 0, ptr @depth"))
        self.assertIsNone(match(fn, events, 1))
        site = dict(body[0]["site"], text="andq $$1, %gs:$0")
        body[1] = dict(body[0], site=site)
        self.assertIsNone(match(fn, events, 1))

    def test_barrier_admission(self):
        pack_text = (ROOT / "tests/extractor/preempt.toml").read_text().replace(
            "__preempt_count", "depth")
        blank = "call void asm sideeffect \"\", \"~{memory}\"()"
        source = IR.replace("invoke_pair()", "invoke_pair(i1 %p)").replace(
            "entry:", "entry:\n  " + blank + "\n  br i1 %p, label %take, label %done\ntake:")

        def route_with(line):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "pair.ll").write_text(source.replace(blank, line))
                (root / "pair.toml").write_text(pack_text)
                _, [(row, (obj, key, fn))] = linked_counter.candidates(
                    root, linked_counter.summary.load_pack(root / "pair.toml"))
                return linked_counter.route(fn, row, obj, key, ["jne", "inc", "dec"], 0)

        # Blank clobber-only calls, including literal whitespace, keep the route.
        for line in (blank, 'call void asm sideeffect " \t", "~{memory}"()',
                     'call void asm sideeffect "", "~{flags},~{memory}"()',
                     'call void asm sideeffect "", "~{memory},~{flags}"()'):
            with self.subTest(line=line):
                self.assertEqual(route_with(line), ([0, 1], [3]))
        # Result, output, input, non-sideeffect, escaped whitespace and a
        # branching site tagged emptyMemoryClobber all fail the barrier arm.
        noresult = 'call void asm sideeffect "\\0A\\09", "~{memory}"()'
        for line in (
                "%r = call i32 asm sideeffect \"\", \"=r,~{memory}\"()",
                'call void asm sideeffect "", "=r,~{memory}"()',
                'call void asm sideeffect "", "~{memory}"(i32 1)',
                'call void asm "", "~{memory}"()',
                noresult,
                'callbr void asm sideeffect "", "~{memory}"() to label %take [label %done]'):
            with self.subTest(line=line):
                self.assertIsNone(route_with(line))
        # A synthetic site keeps its emptyMemoryClobber tag with an arrow.
        for field, value in (("result", "%r"), ("callbr", True),
                             ("successors", ["%take"]), ("operands", ["i32 1"])):
            site = dict(triple="x86_64-pc-linux-gnu", callbr=False, text="",
                        flags=["sideeffect"], constraints="~{memory}",
                        clobbers=["memory"], signature="void", operands=[],
                        kind="emptyMemoryClobber")
            site[field] = value
            ins = dict(op="call_asm", result=None, site=site)
            with self.subTest(field=field):
                self.assertFalse(linked_counter.is_barrier(ins))

    def test_escaped_counter_store_is_the_counter(self):
        update = "  %z ="
        pack_text = (ROOT / "tests/extractor/preempt.toml").read_text().replace(
            "__preempt_count", "depth")
        for symbol, same in (("@depth", True), (r'@"de\70th"', True), ("@other", False)):
            with self.subTest(symbol=symbol), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "pair.ll").write_text(
                    IR.replace(update, f"  store i64 0, ptr {symbol}\n{update}"))
                (root / "pair.toml").write_text(pack_text)
                _, [(row, (obj, key, fn))] = linked_counter.candidates(
                    root, linked_counter.summary.load_pack(root / "pair.toml"))
                found = linked_counter.route(fn, row, obj, key, ["inc", "dec"], 1)
                self.assertEqual(found, None if same else ([0], [2]))

    def test_sequential_receipts_claim_no_preemption(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src, elf, pack = root / "routed.ll", root / "routed", root / "pair.toml"
            src.write_text(IR.replace(BODY, ROUTED))
            pack.write_text((ROOT / "tests/extractor/preempt.toml").read_text().replace(
                "__preempt_count", "depth"))
            subprocess.run(["clang", "-O2", "-fPIE", "-no-pie", "-nostdlib", "-Wl,-e,read_pair",
                            src, "-o", elf], check=True)
            report = linked_counter.replay(elf, root, pack, root / "out")
            self.assertEqual([(r["symbol"], r["contract"]) for r in report["receipts"]],
                             [("read_pair", "sequential")])
            self.assertEqual(report["preemption"]["receipts"], 0)

    def test_pair(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src, elf, pack = root / "pair.ll", root / "pair", root / "pair.toml"
            src.write_text(IR + ROUTED + CALLEE + CALLER + IMMEDIATE + LEAK + UNBALANCED)
            spec = (ROOT / "tests/extractor/preempt.toml").read_text()
            pack.write_text(spec.replace("__preempt_count", "depth") + """
[asm.preemptAdd]
forbid_while = ["pinned"]
acquire = "pinned"
[asm.preemptSub]
release = "pinned"
""")
            subprocess.run(["clang", "-O2", "-fPIE", "-no-pie", "-nostdlib", "-Wl,-e,invoke_pair",
                            src, "-o", elf], check=True)
            work = root / "out"

            def run():
                return subprocess.run([sys.executable, ROOT / "solver/flow/linked_counter.py",
                                       elf, "--ir", root, "--pack", pack, "--work", work],
                                      cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT)

            good = run()
            self.assertEqual(good.returncode, 0, good.stdout)
            report = json.loads((work / "counter.json").read_text())
            by_name = {r["symbol"]: r for r in report["receipts"]}
            self.assertEqual(set(by_name), {"invoke_pair", "read_pair", "inner", "outer", "arithmetic"})
            self.assertEqual(report["tiers"]["ClosedForProperty"], 5)
            self.assertGreater(report["profile"]["guarded_walk"], 5)
            self.assertNotIn("bad_outer", by_name)
            self.assertEqual(report["profile"]["calls_while_held"], 1)
            outer = by_name["outer"]
            self.assertEqual([c["callee"] for c in outer["calls"]], ["inner"])
            self.assertTrue(outer["calls"][0]["held"])
            self.assertIn(by_name["inner"]["pc"], outer["pcs"])
            self.assertEqual(len(outer["nested_updates"]), 2)
            receipt, routed = by_name["invoke_pair"], by_name["read_pair"]
            self.assertEqual(receipt["symbol"], "invoke_pair")
            self.assertEqual(receipt["counter"], "depth")
            # The checked proof also carries the two counter actions under preemption.
            # The routed receipt covers sequential execution only.
            proof_text = (work / "Counter.lean").read_text()
            self.assertEqual((receipt["contract"], routed["contract"]), ("preempted", "sequential"))
            for item in report["receipts"]:
                self.assertEqual(f"theorem {item['theorem']} : LinkedCounter.Receipt " in proof_text,
                                 item["contract"] == "preempted", item["symbol"])
            self.assertEqual(report["preemption"]["receipts"],
                             proof_text.count("(LinkedCounter.preempt "))

            self.assertEqual(routed["symbol"], "read_pair")
            self.assertEqual(routed["blocks"], [[0, 2], [4]])
            self.assertEqual(routed["witness"], [0, []])
            self.assertEqual(routed["residual"], [])
            pcs = [int(pc, 16) for pc in routed["pcs"]]
            self.assertTrue(any(a + size != b for a, size, b in zip(pcs, routed["lengths"], pcs[1:])))
            self.assertEqual(len(bytes.fromhex(routed["bytes"])), sum(routed["lengths"]))

            # Force the other edge in the sample only. The kernel must
            # reject the resulting empty witness for the proposed walk.
            proof = (work / "Counter.lean").read_text()
            wrong = work / "Wrong.lean"
            # Check the unmodified plan also rejects a CALL that pushes
            # onto the observed slot, and a missing nested symbol.
            idx = outer["theorem"].removeprefix("counter")
            pc, slot = int(outer["pc"], 16), int(outer["slot"], 16)
            check = work / "Check.lean"
            check.write_text(proof + f"""
def collision := sample {pc} {slot} 0 []
#guard !domain plan{idx} {pc} {slot}
  {{ collision with isa := {{ collision.isa with regs := {{ collision.isa.regs with rsp := {slot + 8} }} }} }}
#guard !symbolWalk plan{idx}.code ⟨[], 0, 0, {pc}, {outer['size']}⟩ [] []
""")
            subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", check], cwd=ROOT,
                           env=dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(work)), check=True)
            wrong.write_text(proof.replace(" 0 []) (by decide +kernel)",
                                           " 0 [(0, 1)]) (by decide +kernel)"))
            rejected = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", wrong], cwd=ROOT,
                                      env=dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(work)), text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("false", rejected.stdout)

            # A same-shaped CFG with the cold and fast successors reversed.
            src.write_text(IR.replace("label %cold, label %done", "label %done, label %cold"))
            rules = linked_counter.summary.load_pack(pack)
            _, [(row, (obj, key, source))] = linked_counter.candidates(root, rules)
            self.assertIsNone(linked_counter.route(source, row, obj, key, ["inc", "dec"], 0))
            src.write_text(IR + ROUTED.replace("icmp eq i64", "icmp ne i64"))
            _, rows = linked_counter.candidates(root, rules)
            row, (obj, key, source) = next(item for item in rows if item[0]["name"] == "read_pair")
            table = linked_counter.instructions(elf)
            fn = dict(addr=pcs[0], size=routed["size"])
            _, events, stores, _ = linked_counter.match_trace(table, fn, {}, pcs, int(routed["slot"], 16))
            self.assertIsNone(linked_counter.route(source, row, obj, key, events, stores))

            # Changing a load into a store must not earn a scalar frame.
            src.write_text(IR + ROUTED)
            pristine = elf.read_bytes()
            raw = bytearray(pristine)
            start = raw.index(bytes.fromhex(routed["bytes"])[:12])
            load = raw.index(bytes.fromhex("488b"), start)
            raw[load + 1] = 0x89
            elf.write_bytes(raw)
            changed = run()
            self.assertEqual(changed.returncode, 0, changed.stdout)
            reduced = json.loads((work / "counter.json").read_text())
            self.assertEqual([r["symbol"] for r in reduced["receipts"]], ["invoke_pair"])
            elf.write_bytes(pristine)
            src.write_text(IR)

            # Change only the displacement. The partition and opcode still match.
            raw = bytearray(elf.read_bytes())
            raw[raw.index(bytes.fromhex(receipt["bytes"])) + 16] ^= 1
            elf.write_bytes(raw)
            bad = run()
            self.assertEqual(bad.returncode, 0, bad.stdout)
            self.assertEqual(json.loads((work / "counter.json").read_text())["receipts"], [])


if __name__ == "__main__":
    unittest.main()
