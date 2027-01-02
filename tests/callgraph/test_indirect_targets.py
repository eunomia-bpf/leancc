"""Regression tests for indirect call-table linkage and cross-unit ambiguity."""
import json
import re
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver" / "flow"))

import indirect_targets as indirect  # noqa: E402


class IndirectTargetsLinkageTest(unittest.TestCase):
    def test_stable_global_field(self):
        sys.path.insert(0, str(ROOT / "solver/Solver/CallGraph"))
        import replay

        source = self._header + """
@ops = dso_local global %record { %tag zeroinitializer, ptr @handler }
define internal i32 @handler() {
entry:
  ret i32 0
}
"""
        reader = self._header + """
@ops = external global %record
define i32 @invoke() {
entry:
  store i32 1, ptr @ops
  %p = load ptr, ptr getelementptr inbounds (i8, ptr @ops, i64 8)
  %v = call i32 %p()
  ret i32 %v
}
"""

        def site(unit):
            rows, _, _, _ = replay.propose({"def.ll": source, "use.ll": unit}, None)
            return rows[1]["sites"][0]

        self.assertEqual(site(reader)["slots"], [("ops", 8)])
        self.assertEqual(site(reader)["targets"], [0])
        for change in ("store i64 1, ptr getelementptr inbounds (i8, ptr @ops, i64 4)",
                       "call void @escape(ptr @ops)", "store ptr null, ptr getelementptr (i8, ptr @ops, i64 8)"):
            self.assertFalse(site(reader.replace("store i32 1, ptr @ops", change))["targets"])
        self.assertFalse(site(reader.replace("call i32", "call i64"))["targets"])

    def test_static_field_names_are_complete_global_identities(self):
        sys.path.insert(0, str(ROOT / "solver/Solver/CallGraph"))
        import replay

        def site(name, change="", spelled=None, extra=""):
            source = self._header + f"""
{name} = dso_local global %record {{ %tag zeroinitializer, ptr @before }}
define internal i32 @before() {{
entry:
  ret i32 0
}}
"""
            reader = self._header + f"""
{name} = external global %record
@ops = external global %record
{extra}
define i32 @invoke() {{
entry:
  store i32 1, ptr {spelled or name}
  {change}
  %p = load ptr, ptr getelementptr inbounds (i8, ptr {name}, i64 8)
  %v = call i32 %p()
  ret i32 %v
}}
"""
            rows, _, _, _ = replay.propose({"def.ll": source, "use.ll": reader}, None)
            return rows[1]["sites"][0]

        overlap = "store ptr null, ptr getelementptr (i8, ptr {}, i64 8)"
        for name, respelled in (("@ops", '@"o\\70s"'), ("@ops-aux", '@"ops\\2Daux"'),
                                ('@"ops aux"', '@"ops\\20aux"')):
            with self.subTest(name=name):
                self.assertEqual(site(name)["targets"], [0])
                self.assertEqual(site(name, spelled=respelled)["targets"], [0])
                for spelled in (name, respelled):
                    self.assertFalse(site(name, overlap.format(spelled))["targets"])
                    self.assertFalse(site(name, f"call void @escape(ptr {spelled})")["targets"])
                    self.assertFalse(site(name, extra=f"@held = global ptr {spelled}")["targets"])
        # A write to a different object sharing a prefix does not overlap.
        self.assertEqual(site("@ops-aux", overlap.format("@ops"))["targets"], [0])
        # Text inside a string constant neither names the object nor hides a later use.
        self.assertEqual(site("@ops", extra='@text = constant [4 x i8] c"@ops"')["targets"], [0])
        self.assertFalse(site(
            "@ops", extra='@held = global { [2 x i8], ptr } { [2 x i8] c"a@", ptr @ops }')["targets"])

    def test_interposable_linkages_are_skipped(self):
        interposable = [
            "weak",
            "weak_odr",
            "linkonce",
            "linkonce_odr",
            "common",
            "extern_weak",
            "available_externally",
            "appending",
        ]
        for linkage in interposable:
            ir = f"@ops = {linkage} constant [1 x ptr] [ptr @quiet]\n"
            roots, slots, mutable = indirect.initializers(ir, set())
            self.assertEqual(roots, {}, f"{linkage} root must be rejected")
            self.assertEqual(slots, {}, f"{linkage} slot must be rejected")
            self.assertEqual(mutable, set(), f"{linkage} mutable set must be empty")

    def test_strong_and_local_constant_tables_remain_accepted(self):
        ir = (
            "@ops = dso_local local_unnamed_addr constant [1 x ptr] [ptr @quiet]\n"
            "@local_ops = internal constant [1 x ptr] [ptr @quiet]\n"
            "@priv_ops = private constant [1 x ptr] [ptr @quiet]\n"
        )
        roots, slots, mutable = indirect.initializers(ir, set())
        self.assertIn("@ops", roots)
        self.assertIn("@local_ops", roots)
        self.assertIn("@priv_ops", roots)
        self.assertEqual(slots[("@ops", 0)].initial, frozenset(["quiet"]))
        self.assertEqual(slots[("@local_ops", 0)].initial, frozenset(["quiet"]))
        self.assertEqual(slots[("@priv_ops", 0)].initial, frozenset(["quiet"]))
        self.assertEqual(mutable, set())

    def test_ambiguous_non_local_rejected_while_local_preserved(self):
        unit_a = (
            "@ops = constant [1 x ptr] [ptr @quiet]\n"
            "@priv = internal constant [1 x ptr] [ptr @quiet]\n"
        )
        unit_b = (
            "@ops = constant [1 x ptr] [ptr @writer]\n"
            "@priv = constant [1 x ptr] [ptr @writer]\n"
        )
        amb = indirect.ambiguous_globals([unit_a, unit_b])
        self.assertEqual(amb, frozenset(["@ops"]))
        _, slots_a, _ = indirect.initializers(unit_a, set(), ambiguous=amb)
        self.assertNotIn(("@ops", 0), slots_a)
        self.assertEqual(slots_a[("@priv", 0)].initial, frozenset(["quiet"]))

    def _run_scc(self, units, *args, replay=False):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            for name, content in units.items():
                (work / name).write_text(content, encoding="utf-8")
            out_json = work / "report.json"
            proc = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "solver/flow/scc_summary.py"),
                    "--work-dir",
                    str(work),
                    *([] if replay else ["--propose-only"]), *args,
                    "--json",
                    str(out_json),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=True,
            )
            return json.loads(out_json.read_text(encoding="utf-8")), json.loads(proc.stdout)

    _header = """target datalayout = "e-p:64:64"
target triple = "x86_64-unknown-linux-gnu"
%record = type { %tag, ptr }
%tag = type { i32 }
"""
    _caller = """
define i32 @caller(i64 %i) {
entry:
  %slot = getelementptr [2 x %record], ptr @ops, i64 0, i64 %i, i32 1
  %fn = load ptr, ptr %slot
  %r = call i32 %fn()
  ret i32 %r
}
"""
    _consumer = _header + """
@ops = external local_unnamed_addr constant [2 x %record], align 8

define internal i32 @callback() {
entry:
  ret i32 0
}
""" + _caller
    _table = ("@ops = dso_local constant [2 x %record] "
              "[%record { %tag zeroinitializer, ptr @callback }, "
              "%record { %tag zeroinitializer, ptr @other }]\n")
    _producer = _header + _table + """
@g = global i32 0

define private i32 @callback() {
entry:
  %p = getelementptr i32, ptr @g, i64 0
  store i32 1, ptr %p
  ret i32 1
}

define internal i32 @other() {
entry:
  ret i32 2
}
"""

    _borrow = """
define hidden i32 @invoke(ptr %record) {
entry:
  %addr = getelementptr i8, ptr %record, i64 8
  %fn = load ptr, ptr %addr
  %result = call i32 %fn()
  ret i32 %result
}
"""
    _owner = """
declare hidden i32 @invoke(ptr)
declare void @other()
define internal i32 @callback() {
entry:
  ret i32 7
}
define i32 @outer(i1 %choose) {
entry:
  %frame = alloca [16 x i8], align 8
  %cell = getelementptr [16 x i8], ptr %frame, i64 0, i64 8
  store ptr @callback, ptr %cell
  call void @other()
  store i64 0, ptr %frame
  %value = call i32 @invoke(ptr %frame)
  ret i32 %value
}
"""

    def test_borrowed_field_across_call(self):
        report, stats = self._run_scc({"a.ll": self._header + self._borrow,
                                       "b.ll": self._header + self._owner}, replay=True)
        self.assertEqual(stats["callback_sites"], 1)
        rows = report["rows"]
        site, = next(r["sites"] for r in rows if r["name"] == "invoke")
        self.assertEqual([rows[i]["name"] for i in site["targets"]], ["callback"])
        witness, = site["callback_inputs"]
        self.assertEqual((witness["offset"], witness["extent"], witness["writes"]), (8, 16, [[0, 8]]))

    def test_unknown_borrow_stays_open(self):
        owner = self._owner
        for change in [
            owner.replace("store i64", "store i128"),
            owner.replace("store i64 0", "store ptr %cell"),
            owner.replace("call void @other()", "call void @other(ptr %frame)").replace(
                "declare void @other()", "declare void @other(ptr)"),
            owner.replace("  store ptr", "  br i1 %choose, label %init, label %join\ninit:\n  store ptr")
                 .replace("  call void", "  br label %join\njoin:\n  call void"),
            owner.replace("i64 8", "i64 7"),
            owner.replace("i32 @callback()", "i64 @callback()").replace("ret i32 7", "ret i64 7"),
            owner + "@escaped = global ptr @invoke\n",
            owner.replace("store ptr @callback, ptr %cell", ""),
        ]:
            with self.subTest(ir=change):
                _, stats = self._run_scc({"a.ll": self._header + self._borrow,
                                          "b.ll": self._header + change})
                self.assertEqual(stats["resolved_indirect"], 0)

    def test_all_incoming_arguments_are_required(self):
        ir = self._header + """
define internal i32 @apply(ptr %fn) {
entry:
  %result = call i32 %fn()
  ret i32 %result
}
define i32 @first() {
entry:
  ret i32 1
}
define i32 @second() {
entry:
  ret i32 2
}
define i32 @both(ptr %unknown) {
entry:
  %a = call i32 @apply(ptr @first)
  %b = call i32 @apply(ptr @second)
  ret i32 %b
}
"""
        report, stats = self._run_scc({"args.ll": ir}, replay=True)
        self.assertEqual(stats["callback_sites"], 1)
        rows = report["rows"]
        self.assertEqual([rows[i]["name"] for i in rows[0]["sites"][0]["initial"]], ["first", "second"])
        for changed in [ir.replace("ptr @second", "ptr %unknown"), ir.replace("internal ", ""),
                        ir.replace("ptr %fn)", "ptr inreg %fn)")]:
            _, stats = self._run_scc({"args.ll": changed})
            self.assertEqual(stats["resolved_indirect"], 0)

    _forwarding = """
define internal i32 @apply(ptr %fn, i1 %recur) {
entry:
  br i1 %recur, label %again, label %use
again:
  %a = call i32 @apply(ptr %fn, i1 false)
  ret i32 %a
use:
  %r = call i32 %fn()
  ret i32 %r
}
define hidden i32 @wrap(ptr %p, i1 %c) {
entry:
  br i1 %c, label %left, label %right
left:
  br label %join
right:
  br label %join
join:
  %x = phi ptr [ %p, %left ], [ @other, %right ]
  %r = call i32 @apply(ptr %x, i1 %c)
  ret i32 %r
}
define private i32 @other() {
entry:
  ret i32 3
}
"""
    _supply = """
declare hidden i32 @wrap(ptr, i1)
define private i32 @other() {
entry:
  ret i32 4
}
define i32 @entrypoint(i1 %c, ptr %unknown) {
entry:
  %r = call i32 @wrap(ptr @other, i1 %c)
  ret i32 %r
}
"""

    def test_recursive_phi_keeps_originating_units(self):
        units = {"a.ll": self._header + self._forwarding, "b.ll": self._header + self._supply}
        rows = self._run_scc(units, replay=True)[0]["rows"]
        site, = [s for r in rows for s in r["sites"] if s["indirect"]]
        self.assertEqual({rows[i]["unit"] for i in site["targets"]}, set(units))
        self.assertIn(0, site["callback_ports"][0][1])
        missing = units["a.ll"].replace(", [ @other, %right ]", "")
        self.assertEqual(self._run_scc({**units, "a.ll": missing})[1]["resolved_indirect"], 0)
        for changed in [
            self._supply.replace("ptr @other,", "ptr %unknown,"),
            self._supply.replace("ptr @other,", "ptr null,"),
            self._supply + "@escaped = global ptr @wrap\n",
            "",
        ]:
            _, stats = self._run_scc({**units, "b.ll": self._header + changed})
            self.assertEqual(stats["resolved_indirect"], 0)

    def test_dso_incoming_closure_is_explicit(self):
        units = {"a.ll": self._header + self._forwarding.replace("hidden", "dso_local"),
                 "b.ll": self._header + self._supply.replace("hidden", "dso_local")}
        self.assertEqual(self._run_scc(units)[1]["resolved_indirect"], 0)
        _, stats = self._run_scc(units, "--closed-dso")
        self.assertTrue(stats["assumes_closed_dso"])
        self.assertEqual(stats["resolved_indirect"], 1)
        units["b.ll"] += "@published = global ptr @wrap\n"
        self.assertEqual(self._run_scc(units, "--closed-dso")[1]["resolved_indirect"], 0)

    _recursive_field = """
define internal void @visit(ptr %p, i1 %recur) {
entry:
  %slot = getelementptr i8, ptr %p, i64 8
  %fn = load ptr, ptr %slot
  call void %fn(ptr %p)
  br i1 %recur, label %again, label %done
again:
  store i64 1, ptr %p
  call void @visit(ptr %p, i1 false)
  br label %done
done:
  ret void
}
define internal void @reader(ptr nocapture readonly %p) {
entry:
  ret void
}
define internal void @prepare(ptr %cb) {
entry:
  %buf = alloca [16 x i8], align 8
  %dst = getelementptr i8, ptr %buf, i64 8
  %absent = icmp eq ptr %cb, null
  %chosen = select i1 %absent, ptr @reader, ptr %cb
  store ptr %chosen, ptr %dst
  call void @visit(ptr %buf, i1 true)
  ret void
}
define void @start(ptr %unknown) {
entry:
  call void @prepare(ptr null)
  ret void
}
"""

    def test_recursive_borrow_and_null_default(self):
        ir = self._header + self._recursive_field
        rows = self._run_scc({"f.ll": ir}, replay=True)[0]["rows"]
        site = rows[0]["sites"][0]
        self.assertEqual([rows[i]["name"] for i in site["targets"]], ["reader"])
        self.assertEqual(site["callback_inputs"][0]["writes"], [[0, 8]])
        for changed in [
            ir.replace("nocapture ", ""), ir.replace("readonly ", ""),
            ir.replace("store i64 1", "store i128 1"),
            ir.replace("icmp eq", "icmp ne"),
            ir.replace("ptr null)", "ptr %unknown)"),
            ir.replace("store ptr %chosen, ptr %dst", ""),
            ir.replace("ptr @reader, ptr %cb", "ptr @reader, ptr poison"),
        ]:
            with self.subTest(ir=changed):
                self.assertEqual(self._run_scc({"f.ll": changed})[1]["resolved_indirect"], 0)

    def test_guarded_installation_needs_unique_store_and_guard(self):
        ir = self._header + """
@slot = hidden global ptr null
define void @use() {
entry:
  %p = load ptr, ptr @slot
  %test = icmp ne ptr %p, null
  br i1 %test, label %hit, label %exit
hit:
  call void %p()
  br label %exit
exit:
  ret void
}
"""
        installer = self._header + """
@slot = external hidden global ptr
define internal void @target() {
entry:
  ret void
}
define void @install(ptr %q) {
entry:
  store ptr @target, ptr @slot
  ret void
}
"""
        units = {"a.ll": ir, "b.ll": installer}
        rows = self._run_scc(units, replay=True)[0]["rows"]
        self.assertEqual(rows[0]["sites"][0]["targets"], [1])
        for changed in [
            {"a.ll": ir.replace("icmp ne", "icmp eq")},
            {"a.ll": ir.replace("global ptr null", "global ptr undef")},
            {"a.ll": ir.replace("label %exit", "label %hit", 1)},
            {"b.ll": installer.replace("ptr @target,", "ptr %q,")},
            {"b.ll": installer.replace("  store", "  store ptr %q, ptr @slot\n  store")},
            {"b.ll": installer + "@escaped = global ptr @slot\n"},
            {"b.ll": installer.replace("external hidden", "external")},
        ]:
            self.assertEqual(self._run_scc({**units, **changed})[1]["resolved_indirect"], 0)

    def test_external_table_binds_in_the_defining_unit(self):
        units = {"a.ll": self._consumer, "b.ll": self._producer}
        for flags in [(), ("--memory",), ("--dispatch",)]:
            with self.subTest(flags=flags):
                report, _ = self._run_scc(units, *flags)
                caller = next(r for r in report["rows"] if r["name"] == "caller")
                site, = caller["sites"]
                targets = [report["rows"][j] for j in site["targets"]]
                self.assertEqual([(t["unit"], t["name"]) for t in targets],
                                 [("b.ll", "callback"), ("b.ll", "other")])
                self.assertIn("write", caller["effects"])
                self.assertEqual(site["imported_tables"][0]["table"], "@ops")

    def test_byte_projection_observes_padding_and_linkage(self):
        call = """define i32 @invoke() {
entry:
  %f = load ptr, ptr getelementptr inbounds (i8, ptr @ops, i64 24)
  %r = call i32 %f()
  ret i32 %r
}
"""
        units = {"a.ll": self._consumer.split("define internal")[0] + call, "b.ll": self._producer}
        report, stats = self._run_scc(units, replay=True)
        site, = report["rows"][0]["sites"]
        self.assertEqual(site["slots"], [["ops", 24]])
        self.assertEqual([report["rows"][j]["name"] for j in site["initial"]], ["other"])
        self.assertEqual(stats["step_bound"]["after"]["indirect_sites"], 1)
        for offset in ("4", "23", "32", "-8"):
            self.assertEqual(self._run_scc({**units, "a.ll": units["a.ll"].replace(
                "i64 24", "i64 " + offset)})[1]["resolved_indirect"], 0)

    def test_signed_installation_binds_every_phi_arm_and_receiver(self):
        ir = self._header + """
define internal void @left(ptr %p) {
entry:
  ret void
}
define internal void @right(ptr %p) {
entry:
  ret void
}
define void @install(ptr %p, i1 %c) {
entry:
  br i1 %c, label %yes, label %no
yes:
  br label %write
no:
  br label %write
write:
  %v = phi ptr [ @left, %yes ], [ @right, %no ]
  %slot = getelementptr i8, ptr %p, i64 8
  store ptr %v, ptr %slot
  ret void
}
define void @invoke(ptr %p) {
entry:
  %slot = getelementptr i8, ptr %p, i64 8
  %fn = load ptr, ptr %slot
  call void %fn(ptr %p)
  ret void
}
"""
        asm = """
.text
.type left,@function
left: ret
.size left,.-left
.type right,@function
right: ret
.size right,.-right
.globl install
.type install,@function
install:
  test %sil,%sil
  jz 1f
  movq $left,%rax
  jmp 2f
1:movq $right,%rax
2:movq %rax,8(%rdi)
  ret
.size install,.-install
"""
        with tempfile.TemporaryDirectory() as tmp:
            obj, image = Path(tmp) / "ops.o", Path(tmp) / "ops"
            subprocess.run(["clang", "--target=x86_64-unknown-linux-gnu", "-c", "-x", "assembler",
                            "-", "-o", obj], input=asm, text=True, check=True)
            subprocess.run(["ld", "-e", "install", "-o", image, obj], check=True)
            result, stats = self._run_scc({"a.ll": ir}, "--snapshot", "--slot-elf", obj, image, replay=True)
            self.assertEqual(stats["elf_bound_sites"], 1)
            installed = stats["indirect_properties"]["installed"]
            self.assertEqual(installed["ownership"], 1)
            for metric in ("read_only", "step_bound", "caller_read_only", "caller_step_bound"):
                self.assertEqual(installed[metric], 0, metric)
            site, = result["identities"]["indirect"]["sites"]
            self.assertEqual(site["targets"], [0, 1])
            self.assertEqual(site["family"], "install+8")
            self.assertTrue(site["own_steps"])
            self.assertTrue(site["write_frame"])
            records = result["rows"][site["row"]]["sites"][0]["installation"]["records"]
            self.assertEqual(len(records), 2)
            sys.path.insert(0, str(ROOT / "solver/Solver/CallGraph"))
            import replay
            data = replay.scc.snapshot_inputs({"a.ll": ir}, (obj, image))
            # Keep the original certificate and change only the linked word.
            # Combine the tiny fixture's modules for the negative replay.
            imports, body = set(), []
            for name, code in replay.scc.snapshot_modules(*data, (obj, image)):
                if name in ("GraphProof", "Images", "InstallProof") or name.startswith(("Inputs", "UseProof")):
                    for line in code.splitlines():
                        if line.startswith("import Solver."):
                            imports.add(line)
                        elif not line.startswith("import "):
                            body.append(line)
            proof = "\n".join([*sorted(imports), *body])

            def check(code, expected=None):
                result = subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true",
                                         "--stdin"], cwd=ROOT, input=code, text=True, capture_output=True)
                log = result.stdout + result.stderr
                self.assertEqual(result.returncode, int(expected is not None), log)
                if expected:
                    self.assertIn(expected, log)
                    self.assertIn("decide", log)
                    self.assertNotRegex(log.lower(), "out of memory|killed|stack overflow|unknown identifier")

            check(proof)
            receiver = 'args := [(Val.reg "p")]'
            self.assertEqual(proof.count(receiver), 1)
            check(proof.replace(receiver, 'args := [(Val.reg "slot")]'), "Use.check")
            arm = 'Val.glob "right"'
            self.assertIn(arm, proof)
            check(proof.replace(arm, 'Val.glob "left"'), "Installation.check")
            original = image.read_bytes()
            changed = bytearray(original)
            changed[records[1]["file_offset"]] ^= 1
            image.write_bytes(changed)
            check(proof, "Installation.check")
            rows, _, _, _ = replay.scc.snapshot_inputs({"a.ll": ir}, (obj, image))
            self.assertFalse(rows[site["row"]]["sites"][0]["targets"])
            image.write_bytes(original)

            # The installer's bytes and the receiver syntax still match in each
            # caller below, but none establishes what the load observes.
            uninstalled = """
define void @root(ptr %p) {
entry:
  call void @invoke(ptr %p)
  ret void
}
"""
            other_receiver = """
define void @root(ptr %a, ptr %b) {
entry:
  call void @install(ptr %a, i1 true)
  call void @invoke(ptr %b)
  ret void
}
"""
            overwritten = """
define void @root(ptr %p, ptr %q) {
entry:
  call void @install(ptr %p, i1 true)
  %slot = getelementptr i8, ptr %p, i64 8
  store ptr %q, ptr %slot
  call void @invoke(ptr %p)
  ret void
}
"""
            for root in (uninstalled, other_receiver, overwritten):
                with self.subTest(root=root):
                    result, _ = self._run_scc({"a.ll": ir + root}, "--snapshot", "--slot-elf",
                                              obj, image, replay=True)
                    rows = {r["name"]: r for r in result["rows"]}
                    site, = rows["invoke"]["sites"]
                    self.assertIn("installation", site)
                    self.assertTrue(site["needs_ownership"])
                    self.assertIn("write", rows["invoke"]["effects"])
                    for name in ("invoke", "root"):
                        self.assertNotIn("read_only", rows[name])
                        self.assertNotIn("step_bound", rows[name])

    def test_relocation_must_match_the_linked_word(self):
        ir = """target triple = "x86_64-unknown-linux-gnu"
target datalayout = "e-p:64:64"
@ops = constant [2 x ptr] [ptr @left, ptr @right]
define i32 @left() {
entry:
  ret i32 1
}
define i32 @right() {
entry:
  ret i32 2
}
define i32 @caller(i64 %i) {
entry:
  %p = getelementptr [2 x ptr], ptr @ops, i64 0, i64 %i
  %f = load ptr, ptr %p
  %v = call i32 %f()
  ret i32 %v
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            obj, image = Path(tmp) / "table.o", Path(tmp) / "table"
            subprocess.run(["clang", "--target=x86_64-unknown-linux-gnu", "-c", "-x", "ir", "-", "-o", obj], input=ir, text=True, check=True)
            subprocess.run(["ld", "-e", "caller", "-o", image, obj], check=True)
            report, stats = self._run_scc({"a.ll": ir}, "--slot-elf", obj, image, replay=True)
            self.assertEqual(stats["relocated_sites"], 1)
            slots = report["rows"][2]["sites"][0]["relocations"]
            self.assertEqual(len(slots), 2)
            with image.open("r+b") as out:
                out.seek(slots[0]["file_offset"])
                out.write(slots[1]["pc"].to_bytes(8, "little"))
            changed, _ = self._run_scc({"a.ll": ir}, "--slot-elf", obj, image)
            self.assertNotIn("relocations", changed["rows"][2]["sites"][0])

    def test_relocation_receipt_binds_headers_type_and_site(self):
        # Static callees give section-symbol-plus-addend rows; `left` occurs
        # twice. The second site reads a different column in the same caller.
        ir = """target triple = "x86_64-unknown-linux-gnu"
target datalayout = "e-p:64:64"
@pad = internal constant [1 x ptr] [ptr @left]
@ops = internal constant [3 x ptr] [ptr @left, ptr @right, ptr @left]
@alt = internal constant [2 x ptr] [ptr @right, ptr @right]
@twin = internal constant [2 x ptr] [ptr @right, ptr @right]
@spare = internal constant [1 x ptr] [ptr @left]
define internal i32 @left() {
entry:
  ret i32 1
}
define internal i32 @right() {
entry:
  ret i32 2
}
define i32 @caller(i64 %i) {
entry:
  %p = getelementptr [3 x ptr], ptr @ops, i64 0, i64 %i
  %f = load ptr, ptr %p
  %v = call i32 %f()
  %q = getelementptr [2 x ptr], ptr @alt, i64 0, i64 %i
  %g = load ptr, ptr %q
  %w = call i32 %g()
  %r = getelementptr [2 x ptr], ptr @twin, i64 0, i64 %i
  %h = load ptr, ptr %r
  %x = call i32 %h()
  ret i32 %x
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            obj, image = Path(tmp) / "table.o", Path(tmp) / "table"
            replay = Path(tmp) / "Replay.lean"
            subprocess.run(["clang", "--target=x86_64-unknown-linux-gnu", "-c", "-x", "ir", "-", "-o", obj],
                           input=ir, text=True, check=True)
            subprocess.run(["ld", "-e", "caller", "-o", image, obj], check=True)
            report, stats = self._run_scc({"a.ll": ir}, "--slot-elf", obj, image,
                                          "--out-lean", replay, replay=True)
            self.assertEqual(stats["relocated_sites"], 3)
            caller = next(r for r in report["rows"] if r["name"] == "caller")
            first = caller["sites"][0]["relocations"][0]
            self.assertNotEqual(caller["sites"][0]["relocations"][1]["input_function"][2], 0)

            def check():
                return subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", replay], cwd=ROOT,
                                      capture_output=True, text=True)

            good = check()
            self.assertEqual(good.returncode, 0, good.stdout)

            def kernel_rejects():
                result = check()
                log = result.stdout + result.stderr
                self.assertEqual(result.returncode, 1, log)
                self.assertIn("decide", log)
                self.assertNotRegex(log.lower(), "out of memory|killed|stack overflow|unknown identifier")

            original, code = obj.read_bytes(), replay.read_text()
            with self.subTest("extra ABI-compatible target not backed by any entry"):
                alt = caller["sites"][1]
                old = f'.known {alt["abi"]} ⟨{alt["initial"]}, [], {alt["targets"]}⟩'
                extra = caller["sites"][0]["targets"]
                forged = old.replace(f', [], {alt["targets"]}⟩', f', [], {extra}⟩')
                self.assertIn(old, code)
                self.assertNotEqual(old, forged)
                replay.write_text(code.replace(old, forged, 1))
                kernel_rejects()
                replay.write_text(code)
            shoff, = struct.unpack_from("<Q", original, 40)
            header = shoff + 64 * first["rela"]
            start, = struct.unpack_from("<Q", original, header + 24)
            record = start + 24 * first["index"]
            # sh_info, sh_link, then r_info's relocation type (R_X86_64_PC64).
            for offset, width, value in [(header + 44, 4, 1), (header + 40, 4, 1), (record + 8, 4, 24)]:
                with self.subTest(offset=offset):
                    changed = bytearray(original)
                    changed[offset:offset + width] = value.to_bytes(width, "little")
                    obj.write_bytes(changed)
                    kernel_rejects()
            with self.subTest("swap two complete relocation records"):
                changed = bytearray(original)
                second = start + 24 * caller["sites"][0]["relocations"][1]["index"]
                changed[record:record+24], changed[second:second+24] = (
                    original[second:second+24], original[record:record+24])
                obj.write_bytes(changed)
                self.assertNotEqual(check().returncode, 0)
            # The section's last record belongs to @spare, which no column
            # names. Move only its r_offset onto the first record's slot.
            with self.subTest("second record"):
                changed = bytearray(original)
                size, = struct.unpack_from("<Q", original, header + 32)
                spare = start + size - 24
                self.assertEqual(size // 24, 9)
                changed[spare:spare + 8] = original[record:record + 8]
                obj.write_bytes(changed)
                self.assertNotEqual(check().returncode, 0)
            # Both premises of the ordered-section proof reject a kind of
            # unknown width: `sole` for the trailing record, which has no
            # right neighbour, and `spacing` for the others.
            size, = struct.unpack_from("<Q", original, header + 32)
            spare = start + size - 24
            slot, = struct.unpack_from("<Q", original, record)
            obj.write_bytes(original)

            def probe(sole, spaced):
                replay.write_text(code.split("theorem bound")[0] +
                    f"example : sole obj {first['rela']} {start} 9 = {sole} := by decide +kernel\n"
                    f"example : spacing obj {start} 0 8 = {spaced} := by decide +kernel\n"
                    "end SlotReplay\n")
                result = check()
                self.assertEqual(result.returncode, 0, result.stdout)

            probe("true", "true")
            for position, sole, spaced in [(spare, "false", "true"), (record, "true", "false")]:
                with self.subTest("unsupported kind in the ordered section", record=position):
                    changed = bytearray(original)
                    changed[position + 8:position + 12] = (36).to_bytes(4, "little")  # TLSDESC
                    obj.write_bytes(changed)
                    probe(sole, spaced)
            with self.subTest("unsupported trailing kind"):
                changed = bytearray(original)
                changed[spare + 8:spare + 12] = (36).to_bytes(4, "little")
                obj.write_bytes(changed)
                replay.write_text(code)
                self.assertNotEqual(check().returncode, 0)

            # A second RELA section applied to the same data section.
            def second(offset, kind, entsize=24):
                changed = bytearray(original)
                changed += bytes(-len(changed) % 8)
                records = len(changed)
                changed += struct.pack("<QQq", offset, kind, 0)
                count, = struct.unpack_from("<H", original, 60)
                extra = bytearray(original[header:header + 64])
                struct.pack_into("<QQ", extra, 24, records, 24)
                struct.pack_into("<Q", extra, 56, entsize)
                table = len(changed)
                changed += original[shoff:shoff + 64 * count] + extra
                struct.pack_into("<Q", changed, 40, table)
                struct.pack_into("<H", changed, 60, count + 1)
                obj.write_bytes(changed)

            # The bytes just below the first slot belong to no column.
            self.assertEqual(slot, 16)  # 16-byte alignment leaves a gap
            replay.write_text(code)
            with self.subTest("second section, four bytes ending at the slot"):
                second(slot - 4, 10)  # R_X86_64_32
                accepted = check()
                self.assertEqual(accepted.returncode, 0, accepted.stdout)
            for name, args in [("one byte into the slot", (slot - 3, 10)),
                               ("eight bytes from the same place", (slot - 4, 1)),
                               ("unsupported kind", (slot - 4, 36)),
                               ("entry size", (slot - 4, 10, 16))]:
                with self.subTest("second section", case=name):
                    second(*args)
                    self.assertNotEqual(check().returncode, 0)
            obj.write_bytes(original)
            replay.write_text(code)
            with self.subTest("missing read binding"):
                replay.write_text(re.sub(r"^def reads : .*", "def reads : List Read := []", code, flags=re.M))
                self.assertNotEqual(check().returncode, 0)
            with self.subTest("site has a different signature"):
                abi = caller["sites"][0]["abi"]
                site = f'.known {abi} ⟨{caller["sites"][0]["initial"]},'
                self.assertIn(site, code)
                replay.write_text(code.replace(site, site.replace(f".known {abi}", f".known {abi+1}"), 1))
                failed = check()
                self.assertNotEqual(failed.returncode, 0)
                proof_line = next(n for n, line in enumerate(code.splitlines(), 1) if "Column.bound (" in line)
                self.assertIn(f"Replay.lean:{proof_line}:", failed.stdout)
            # The twin table has equal targets; only its identity differs.
            with self.subTest("other table"):
                lines = code.splitlines()
                caller_index = report["rows"].index(caller)
                alt, twin = (next(n for n, line in enumerate(lines) if line.startswith(
                    f"def column{caller_index}_{k} : Column")) for k in (1, 2))
                lines[alt] = lines[twin].replace(f"column{caller_index}_2", f"column{caller_index}_1").replace(
                    f"⟨{caller_index}, 2, [", f"⟨{caller_index}, 1, [")
                replay.write_text("\n".join(lines))
                self.assertNotEqual(check().returncode, 0)
            # Object, image and column all agree on `right` for the first slot,
            # while the graph still selects `left` there.
            with self.subTest("evidence for another function"):
                second = caller["sites"][0]["relocations"][1]
                moved = bytearray(original)
                other = start + 24 * second["index"]
                moved[record+8:record+24] = original[other+8:other+24]
                obj.write_bytes(moved)
                linked = image.read_bytes()
                rebound = bytearray(linked)
                rebound[first["file_offset"]:first["file_offset"]+8] = (
                    linked[second["file_offset"]:second["file_offset"]+8])
                image.write_bytes(rebound)
                column = next(line for line in code.splitlines() if line.startswith(
                    f"def column{report['rows'].index(caller)}_0 : Column"))
                changed = column.replace(str(list(b"left")), str(list(b"right")), 1)
                for symbol in ("input_function", "function"):
                    old, new = ("⟨" + ", ".join(map(str, r[symbol])) + "⟩" for r in (first, second))
                    self.assertIn(old, changed)
                    changed = changed.replace(old, new, 1)
                replay.write_text(code.replace(column, changed))
                failed = check()
                self.assertNotEqual(failed.returncode, 0)
                proof_line = next(n for n, line in enumerate(code.splitlines(), 1) if "Column.bound (" in line)
                self.assertIn(f"Replay.lean:{proof_line}:", failed.stdout)
                # The two file checks alone accept this evidence.
                probe = replay.read_text().split(f"theorem bound")[0] + (
                    f"example : column{report['rows'].index(caller)}_0.entries.all"
                    " (Entry.check obj linked) = true := by decide +kernel\nend SlotReplay\n")
                replay.write_text(probe)
                alone = check()
                self.assertEqual(alone.returncode, 0, alone.stdout)
                obj.write_bytes(original)
                image.write_bytes(linked)
            key = f": Column := ⟨{report['rows'].index(caller)}, 0, ["
            self.assertIn(key, code)
            replay.write_text(code.replace(key, key.replace(", 0, [", ", 1, [")))
            self.assertNotEqual(check().returncode, 0)

    def test_sparse_column_needs_a_guard_on_the_loaded_register(self):
        ir = self._header + self._table.replace("ptr @other", "ptr null") + """
define i32 @callback() {
entry:
  ret i32 1
}
define i32 @invoke(i64 %i, i1 %gate, ptr %other) {
entry:
  %row = getelementptr [2 x %record], ptr @ops, i64 0, i64 %i
  %slot = getelementptr i8, ptr %row, i64 8
  %f = load ptr, ptr %slot
  %test = icmp ne ptr %f, null
  %ok = and i1 %test, %gate
  br i1 %ok, label %hit, label %miss
hit:
  %r = call i32 %f()
  ret i32 %r
miss:
  ret i32 0
}
"""
        self.assertEqual(self._run_scc({"a.ll": ir}, replay=True)[1]["resolved_indirect"], 1)
        for changed in (ir.replace("and i1", "or i1"), ir.replace("ptr %f,", "ptr %other,"),
                        ir.replace("icmp ne", "icmp eq"), ir.replace("ptr null", "ptr poison"),
                        ir.replace("label %miss", "label %hit")):
            self.assertEqual(self._run_scc({"a.ll": changed})[1]["resolved_indirect"], 0)

    def test_gep_payload_after_table_call(self):
        # Keep the computed slot across the call. The emitted SSA first
        # scales the record index, then adds the nonzero field offset.
        caller = self._consumer.replace("@caller(i64 %i)", "@caller(i64 %i, ptr %out, ptr %table.slot)")
        caller = caller.replace("  ret i32 %r", """  store ptr %slot, ptr %out
  store i32 %r, ptr %table.slot
  ret i32 %r""")
        for value in ("2", "poison"):
            producer = self._producer.replace("ret i32 2", "ret i32 " + value)
            report, _ = self._run_scc({"a.ll": caller, "b.ll": producer}, "--memory", replay=True)
            row = next(r for r in report["rows"] if r["name"] == "caller")
            site, = row["sites"]
            self.assertEqual((site["index"], len(site["targets"])), (2, 2))
            if value == "poison":
                self.assertNotIn("return_stores", row)
            else:
                self.assertTrue(row["return_stores"]["relevant"])
                self.assertTrue({"slot", "table.slot.", "r"} <= set(row["return_stores"]["sources"]))

    def test_quoted_table_gep_keeps_existing_replay(self):
        extra = '  %"aux slot" = getelementptr [2 x %record], ptr @ops, i64 0, i64 %i, i32 1\n'
        caller = self._consumer.replace("  %slot =", extra + "  %slot =")
        report, _ = self._run_scc({"a.ll": caller, "b.ll": self._producer}, "--memory", replay=True)
        row = next(r for r in report["rows"] if r["name"] == "caller")
        self.assertIn('"aux slot"', row["return_stores"]["sources"])

    def test_gep_returned_to_store(self):
        source = self._header + """
define internal ptr @offset(ptr %p, i32 %i) {
entry:
  %q = getelementptr i8, ptr %p, i32 %i
  ret ptr %q
}
define void @save(ptr %p, i32 %i, ptr %out) {
entry:
  %r = call ptr @offset(ptr %p, i32 %i)
  store ptr %r, ptr %out
  ret void
}
"""
        for index in ("%i", "poison"):
            unit = source.replace("ptr %p, i32 %i\n", "ptr %p, i32 " + index + "\n")
            report, _ = self._run_scc({"offset.ll": unit}, "--memory", replay=True)
            rows = {r["name"]: r for r in report["rows"]}
            self.assertIn("definition_sha256", rows["offset"])
            self.assertEqual("return_stores" in rows["save"], index == "%i")
            self.assertNotIn("defined_stores", rows["save"])

    def test_external_table_preserves_distinct_targets_through_select(self):
        consumer = self._consumer.replace("%r = call i32 %fn()", """%c = icmp eq i64 %i, 0
  %selected = select i1 %c, ptr %fn, ptr @callback
  %r = call i32 %selected()""")
        report, _ = self._run_scc({"a.ll": consumer, "b.ll": self._producer})
        caller = next(r for r in report["rows"] if r["name"] == "caller")
        self.assertEqual(len(caller["sites"][0]["targets"]), 3)

    _writer = _producer.replace("@callback()", "@writer()")
    _alias = """@callback = internal alias i32 (), ptr @middle
@middle = private alias i32 (), ptr @writer
"""
    _shadow = """define i32 @callback() {
entry:
  ret i32 0
}
"""

    def test_local_alias_never_binds_to_a_public_namesake(self):
        # Keep the table and caller in the same unit. Previously this
        # resolved to the other unit's read-only function.
        source = self._writer + self._alias + self._caller
        report, _ = self._run_scc({"a.ll": source, "b.ll": self._header + self._shadow})
        caller = next(r for r in report["rows"] if r["name"] == "caller")
        site, = caller["sites"]
        self.assertEqual([report["rows"][i]["name"] for i in site["targets"]], ["writer", "other"])
        self.assertIn("write", caller["effects"])
        self.assertEqual(site["aliases"], [
            {"unit": "a.ll", "name": "callback", "target": "middle"},
            {"unit": "a.ll", "name": "middle", "target": "writer"},
        ])

    def test_imported_alias_keeps_the_table_scope_across_replays(self):
        source = self._writer + self._alias
        for flags in [(), ("--memory",), ("--dispatch",)]:
            with self.subTest(flags=flags):
                report, _ = self._run_scc({"a.ll": self._consumer, "b.ll": source}, *flags)
                caller = next(r for r in report["rows"] if r["name"] == "caller")
                site, = caller["sites"]
                targets = [report["rows"][j] for j in site["initial"]]
                self.assertEqual([(t["unit"], t["name"]) for t in targets],
                                 [("b.ll", "writer"), ("b.ll", "other")])
                self.assertEqual(site["imported_tables"][0]["unit"], "b.ll")
                self.assertIn("write", caller["effects"])

    def test_resource_rule_on_intermediate_alias_is_retained(self):
        with tempfile.TemporaryDirectory() as tmp:
            pack = Path(tmp) / "rules.toml"
            pack.write_text('[calls.middle]\nacquire = "token"\n')
            units = {"a.ll": self._consumer, "b.ll": self._writer + self._alias}
            report, stats = self._run_scc(units, "--pack", str(pack))
        self.assertEqual(stats["resolved_indirect"], 1)
        caller = next(r for r in report["rows"] if r["name"] == "caller")
        self.assertIn("resource", caller["direct"])

    def test_incomplete_alias_or_data_keeps_entire_site_open(self):
        source = self._writer + self._caller
        for binding in [
            "@callback = private global i32 0",
            "@callback = internal ifunc i32 (), ptr @resolve",
            "@callback = weak alias i32 (), ptr @writer",
            "@callback = internal alias i32 (), ptr @g",
            "@callback = private alias i64 (), ptr @writer",
            "@callback = internal alias i32 (), ptr @callback",
            "@callback = private alias i32 (), ptr @missing",
        ]:
            with self.subTest(binding=binding):
                report, stats = self._run_scc({"a.ll": source + binding, "b.ll": self._header + self._shadow})
                caller = next(r for r in report["rows"] if r["name"] == "caller")
                self.assertEqual(stats["open_sites"], 1)
                self.assertEqual(caller["sites"][0]["targets"], [])
                self.assertIn("write", caller["effects"])

    def test_direct_alias_cannot_substitute_a_different_function_name(self):
        source = self._writer + self._alias + """
define i32 @caller() {
entry:
  %r = call i32 @callback()
  ret i32 %r
}
"""
        _, stats = self._run_scc({"a.ll": source, "b.ll": self._header + self._shadow})
        self.assertEqual(stats["open_sites"], 1)

    def test_competing_public_alias_blocks_a_function_import(self):
        source = self._writer + "declare i32 @callback()\n" + self._caller
        units = {"a.ll": source, "b.ll": self._header + self._shadow}
        _, stats = self._run_scc(units)
        self.assertEqual(stats["resolved_indirect"], 1)
        units["c.ll"] = self._header + self._shadow.replace("@callback", "@impl") + (
            "@callback = weak alias i32 (), ptr @impl\n")
        _, stats = self._run_scc(units)
        self.assertEqual(stats["open_sites"], 1)

    def test_projected_slots_keep_initializer_order_and_duplicates(self):
        consumer = self._consumer.replace("[2 x", "[3 x")
        producer = self._producer.replace("[2 x", "[3 x").replace(
            "[%record {", "[%record { %tag zeroinitializer, ptr @other }, %record {")
        for flags in [(), ("--memory",), ("--dispatch",)]:
            with self.subTest(flags=flags):
                report, _ = self._run_scc({"a.ll": consumer, "b.ll": producer}, *flags)
                rows = report["rows"]
                caller = next(r for r in rows if r["name"] == "caller")
                site, = caller["sites"]
                self.assertEqual([(rows[j]["unit"], rows[j]["name"]) for j in site["initial"]],
                                 [("b.ll", "other"), ("b.ll", "callback"), ("b.ll", "other")])
                self.assertEqual(site["targets"], sorted(set(site["initial"])))
                self.assertIn("write", caller["effects"])

    def test_slot_join_is_idempotent_on_loop_back_edges(self):
        consumer = self._consumer.replace("  %r = call i32 %fn()", """  br label %loop
loop:
  %p = phi ptr [ %fn, %entry ], [ %next, %loop ]
  %c = icmp eq i64 %i, 0
  %next = select i1 %c, ptr %p, ptr %fn
  br i1 %c, label %loop, label %exit
exit:
  %r = call i32 %next()""")
        producer = self._producer.replace("ptr @other", "ptr @callback")
        report, _ = self._run_scc({"a.ll": consumer, "b.ll": producer})
        caller = next(r for r in report["rows"] if r["name"] == "caller")
        site, = caller["sites"]
        target, = site["targets"]
        self.assertEqual(site["initial"], [target, target])

    def test_owned_table_separates_initial_slots_from_replacements(self):
        ir = """@ops = global [3 x ptr] [ptr @b, ptr @a, ptr @b]
define void @a() {
  ret void
}
define void @b() {
  ret void
}
define void @c() {
  ret void
}
define void @caller(i64 %i) {
  %slot = getelementptr [3 x ptr], ptr @ops, i64 0, i64 %i
  store ptr @c, ptr %slot
  %fn = load ptr, ptr %slot
  call void %fn()
  ret void
}
"""
        report, _ = self._run_scc({"a.ll": ir}, "--owned", "ops")
        site, = report["rows"][3]["sites"]
        self.assertTrue(site["needs_ownership"])
        self.assertEqual(site["initial"], [1, 0, 1])
        self.assertEqual(site["updates"], [2])
        self.assertEqual(site["targets"], [0, 1, 2])

    def test_external_table_rejects_incomplete_or_incompatible_definitions(self):
        for old, new in [
            ("dso_local", "internal"), ("dso_local", "weak"), ("constant", "global"),
            ("dso_local", "thread_local"), ("dso_local", "externally_initialized"),
            ("e-p:64:64", "e-p:32:32"), ("%tag = type { i32 }", "%tag = type { i64 }"),
            ("ptr @other", "ptr null"), ("@other()", "@other(i32 %x)"),
        ]:
            with self.subTest(change=new):
                report, stats = self._run_scc({"a.ll": self._consumer,
                                               "b.ll": self._producer.replace(old, new)})
                self.assertEqual(stats["resolved_indirect"], 0)
                self.assertEqual(stats["open_sites"], 1)
                caller = next(r for r in report["rows"] if r["name"] == "caller")
                self.assertIn("write", caller["effects"])

    def test_external_table_rejects_competing_definitions(self):
        for conflict in [self._producer, "@ops = weak global i64 0",
                         "@data = global i32 0\n@ops = alias i32, ptr @data"]:
            with self.subTest(conflict=conflict):
                _, stats = self._run_scc({"a.ll": self._consumer, "b.ll": self._producer,
                                         "c.ll": conflict})
                self.assertEqual(stats["resolved_indirect"], 0)

    def test_table_only_unit_is_a_summary_dependency(self):
        table = self._header + self._table + "declare i32 @callback()\ndeclare i32 @other()\n"
        functions = self._producer.replace(self._table, "").replace("private ", "").replace("internal ", "")

        def scan(source):
            report, stats = self._run_scc({"a.ll": self._consumer, "b.ll": source, "c.ll": functions})
            self.assertEqual(stats["resolved_indirect"], 1)
            caller = next(r for r in report["rows"] if r["name"] == "caller")
            return report["components"][caller["rank"]]["key"]

        # Even a permutation with the same two targets changes the input.
        swapped = table.replace("ptr @other", "ptr @tmp").replace(
            "ptr @callback", "ptr @other").replace("ptr @tmp", "ptr @callback")
        self.assertNotEqual(scan(table), scan(swapped))
        data = table.replace("declare i32 @callback()", "@callback = private global i32 0")
        _, stats = self._run_scc({"a.ll": self._consumer, "b.ll": data, "c.ll": functions})
        self.assertEqual(stats["resolved_indirect"], 0)
    def test_dispatch_replays_independent_ranges_for_each_register(self):
        # Joining the two registers together would allow both a zero divisor
        # and a shift by 32. Either endpoint is legal in the other register.
        ir = """@divisors = internal constant [2 x ptr] [ptr @one, ptr @wide]
@shifts = internal constant [2 x ptr] [ptr @zero, ptr @high]

define internal i32 @one() {
entry:
  ret i32 1
}
define internal i32 @wide() {
entry:
  ret i32 32
}
define internal i32 @zero() {
entry:
  ret i32 0
}
define internal i32 @high() {
entry:
  ret i32 31
}
define internal i32 @choose(i64 %i, i32 %x) {
entry:
  %p = getelementptr [2 x ptr], ptr @divisors, i64 0, i64 %i
  %q = getelementptr [2 x ptr], ptr @shifts, i64 0, i64 %i
  %divisor = load ptr, ptr %p
  %shift = load ptr, ptr %q
  %d = call i32 %divisor()
  %n = call i32 %shift()
  %a = udiv i32 %x, %d
  %b = shl i32 %a, %n
  %c = icmp eq i32 %b, 0
  br i1 %c, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 0
}
"""
        report, stats = self._run_scc({
            "valid.ll": ir,
            "zero.ll": ir.replace("ptr @one,", "ptr @zero,"),
            "wide.ll": ir.replace("ptr @high]", "ptr @wide]"),
            "poison.ll": ir.replace("ret i32 31", "ret i32 poison"),
            "mutable.ll": ir.replace("@divisors = internal constant", "@divisors = internal global"),
        }, "--dispatch", "--owned", "divisors", replay=True)
        self.assertTrue(stats["replayed"])
        self.assertEqual(stats["symbolic_dispatch"]["additional_callers"], 1)
        callers = {r["unit"]: r for r in report["rows"] if r["name"] == "choose"}
        valid = callers.pop("valid.ll")
        self.assertEqual(valid["symbolic_dispatch"]["return_ranges"], {
            "%divisor": {"lower": 1, "upper": 32},
            "%shift": {"lower": 0, "upper": 31},
        })
        for name, row in callers.items():
            self.assertNotIn("symbolic_dispatch", row, name)

    def test_two_unit_weak_table_overridden_by_strong_writer_stays_open(self):
        unit_caller = """target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@ops = weak constant [1 x ptr] [ptr @quiet]

define void @quiet() {
entry:
  ret void
}

define void @caller() {
entry:
  %slot = getelementptr inbounds [1 x ptr], ptr @ops, i64 0, i64 0
  %fn = load ptr, ptr %slot
  call void %fn()
  ret void
}
"""
        unit_strong = """target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = global i32 0
@ops = constant [1 x ptr] [ptr @writer]

define void @writer() {
entry:
  store i32 1, ptr @g
  ret void
}
"""
        report, stats = self._run_scc({"a_caller.ll": unit_caller, "b_strong.ll": unit_strong})
        self.assertEqual(stats["resolved_indirect"], 0)
        caller = next(r for r in report["rows"] if r["name"] == "caller")
        self.assertIn("write", caller["effects"])
        self.assertEqual(caller["sites"][0]["targets"], [])

    def test_two_unit_duplicate_strong_table_stays_open(self):
        unit_a = """target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@ops = constant [1 x ptr] [ptr @quiet]

define void @quiet() {
entry:
  ret void
}

define void @caller() {
entry:
  %slot = getelementptr inbounds [1 x ptr], ptr @ops, i64 0, i64 0
  %fn = load ptr, ptr %slot
  call void %fn()
  ret void
}
"""
        unit_b = """target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = global i32 0
@ops = constant [1 x ptr] [ptr @writer]

define void @writer() {
entry:
  store i32 1, ptr @g
  ret void
}
"""
        report, stats = self._run_scc({"a_dup.ll": unit_a, "b_dup.ll": unit_b})
        self.assertEqual(stats["resolved_indirect"], 0)
        caller = next(r for r in report["rows"] if r["name"] == "caller")
        self.assertIn("write", caller["effects"])
        self.assertEqual(caller["sites"][0]["targets"], [])

    def test_two_unit_unique_strong_table_still_resolves(self):
        unit_a = """target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@ops = dso_local constant [1 x ptr] [ptr @quiet]

define void @quiet() {
entry:
  ret void
}

define void @caller() {
entry:
  %slot = getelementptr inbounds [1 x ptr], ptr @ops, i64 0, i64 0
  %fn = load ptr, ptr %slot
  call void %fn()
  ret void
}
"""
        report, stats = self._run_scc({"a_unique.ll": unit_a})
        self.assertEqual(stats["resolved_indirect"], 1)
        caller = next(r for r in report["rows"] if r["name"] == "caller")
        self.assertNotIn("write", caller["effects"])
        self.assertEqual(len(caller["sites"][0]["targets"]), 1)

    def test_table_import_follows_module_local_record_names(self):
        producer = self._producer.replace("%record", "%record.7").replace("%tag", '%"tag 2"')
        # The producer also has an unrelated type with the consumer's spelling.
        producer += "\n%record = type { i64 }\n"
        for flags in [(), ("--memory",), ("--dispatch",)]:
            with self.subTest(flags=flags):
                report, _ = self._run_scc({"a.ll": self._consumer, "b.ll": producer}, *flags)
                rows = report["rows"]
                caller = next(r for r in rows if r["name"] == "caller")
                site, = caller["sites"]
                self.assertEqual([(rows[j]["unit"], rows[j]["name"]) for j in site["targets"]],
                                 [("b.ll", "callback"), ("b.ll", "other")])
                self.assertIn("write", caller["effects"])

    def test_renamed_records_require_complete_matching_field_types(self):
        producer = self._producer.replace("%record", "%record.7").replace("%tag", "%tag.2")
        for old, new in [
            ("[2 x", "[3 x"), ("{ %tag.2, ptr }", "<{ %tag.2, ptr }>"),
            ("{ i32 }", "{ float }"), ("{ i32 }", "opaque"),
            ("%tag.2 = type { i32 }", ""), ("{ i32 }", "{ ptr addrspace(1) }"),
        ]:
            with self.subTest(change=new):
                _, imports, _ = indirect.table_imports({"a": self._consumer, "b": producer.replace(old, new)})
                self.assertFalse(imports["a"])

    def test_type_comparison_checks_each_pair_and_rejects_by_value_cycles(self):
        left = {"a": "{ i32 }"}
        right = {"b": "{ i32 }", "c": "{ i32 }"}

        def matches():
            return indirect._same_types("{ %a, %a }", "{ %b, %c }", left, right)

        self.assertTrue(matches())
        right["b"] = "{ float }"
        self.assertFalse(matches())
        left["a"], right["c"] = "{ %a }", "{ %c }"
        self.assertFalse(indirect._same_types("%a", "%c", left, right))

    def test_two_unit_constant_vs_non_pointer_global_rejected(self):
        unit_a = "@ops = constant [1 x ptr] [ptr @quiet]\n"
        unit_b = "@ops = global i64 0\n"
        amb = indirect.ambiguous_globals([unit_a, unit_b])
        self.assertIn("@ops", amb)
        _, slots, _ = indirect.initializers(unit_a, set(), ambiguous=amb)
        self.assertEqual(slots, {})


class ReturnStoresTest(unittest.TestCase):
    def test_replay_and_withdraw_recursive_result(self):
        source = Path(__file__).with_name("payload.ll").read_text()
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            ir, report = work / "payload.ll", work / "report.json"

            def replay(text):
                ir.write_text(text)
                subprocess.run([sys.executable, str(ROOT / "solver/flow/scc_summary.py"),
                                "--memory", "--ir", str(ir), "--json", str(report),
                                "--cache", str(work / "cache.db")],
                               cwd=ROOT, stdout=subprocess.PIPE, check=True)
                result = json.loads(report.read_text())
                roots = {r["name"] for r in result["rows"] if r.get("return_stores", {}).get("relevant")}
                self.assertEqual(result["stats"]["return_stores"]["after"]["ClosedForProperty"], len(roots))
                return roots, result["stats"]

            roots, stats = replay(source)
            self.assertEqual(roots, {"save_table", "save_caller", "save_frozen", "save_recursive"})
            self.assertEqual(stats["return_stores"]["after"]["indirect_in_closed_callers"], 1)
            self.assertEqual(stats["defined_stores"]["after"]["ClosedForProperty"], 0)
            cached, stats = replay(source)
            self.assertEqual(cached, roots)
            self.assertEqual(stats["cache_hits"], stats["components"])
            # The poison base case propagates through both members of the cycle.
            changed, _ = replay(source.replace("ret i32 7", "ret i32 poison"))
            self.assertEqual(changed, roots - {"save_recursive"})

            # Both dispatch slots depend on first(), one via a nested call.
            # Preserve the table and change only the producer of its return.
            def with_intrinsic(call):
                return source.replace("and i32 %x, 127", "call i32 " + call) + """
declare i32 @llvm.bswap.i32(i32)
declare i32 @llvm.ctlz.i32(i32, i1)
declare i32 @llvm.uadd.sat.i32(i32, i32)
"""

            good = with_intrinsic("@llvm.bswap.i32(i32 %x)")
            self.assertEqual(replay(good)[0], roots)
            self.assertEqual(replay(with_intrinsic("@llvm.uadd.sat.i32(i32 %x, i32 1)"))[0], roots)
            for call in ("@llvm.bswap.i32(i32 poison)", "@llvm.ctlz.i32(i32 0, i1 true)"):
                self.assertEqual(replay(with_intrinsic(call))[0], roots - {"save_table"})
            cached, stats = replay(good)
            self.assertEqual(cached, roots)
            self.assertEqual(stats["cache_hits"], stats["components"])


if __name__ == "__main__":
    unittest.main()
