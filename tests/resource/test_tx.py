#!/usr/bin/env python3
"""Counter summaries from LLVM IR through the Lean replay."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PACK = ROOT / "tests/resource/preempt.toml"
sys.path.insert(0, str(ROOT / "solver" / "flow"))
from resource_tx import blockers, counters
from summary import load_pack
HEAD = 'target triple = "x86_64-unknown-linux-gnu"\n@__preempt_count = external global i64\n'


def site(text, value=None):
    ptr = "ptr elementtype(i64) @__preempt_count"
    if value is None:
        return f'  call void asm sideeffect "{text} %gs:$0", "=*m,*m"({ptr}, {ptr})\n'
    return f'  call void asm sideeffect "{text} $1, %gs:$0", "=*m,re,*m"({ptr}, i64 {value}, {ptr})\n'


def define(name, body):
    return f"define void @{name}(i1 %c, i64 %v) {{\n{body}}}\n"


INC, DEC = site("incq"), site("decq")


FLAG = -9223372036854775808
READ = 'call i64 asm "movq %gs:$1, $0", "=r,*m"(ptr elementtype(i64) @__preempt_count)'


def write_back(name, source="%saved", mask=9223372036854775807, before="", after="",
               done="%ok, label %out, label %retry"):
    """Read, call a function which keeps a unit, and write the read value back."""
    ptr = "ptr elementtype(i64) @__preempt_count"
    return define(name, f"""  %saved = {READ}
{before}  call void @lock(i1 true, i64 0)
  %first = {READ}
  %wide = shl i64 {source}, 32
  %low = ashr exact i64 %wide, 32
  %value = and i64 %low, {mask}
  br label %retry
retry:
  %old = phi i64 [ %first, %0 ], [ %seen, %retry ]
  %flags = and i64 %old, {FLAG}
  %new = or disjoint i64 %flags, %value
  %pair = call {{ i8, i64 }} asm "cmpxchgq $3, %gs:$2", "={{@ccz}},={{ax}},=*m,r,1,*m,~{{memory}}"({ptr}, i64 %new, i64 %old, {ptr})
  %seen = extractvalue {{ i8, i64 }} %pair, 1
  %zf = extractvalue {{ i8, i64 }} %pair, 0
  %ok = trunc nuw i8 %zf to i1
  call void @llvm.assume(i1 %ok)
{after}  br i1 {done}
out:
  ret void
""")


def reset(name, new, done="%ok, label %out, label %retry", before=""):
    """Replace the counter bits of whatever value the exchange finds."""
    ptr = "ptr elementtype(i64) @__preempt_count"
    return define(name, f"""{before}  %first = {READ}
  br label %retry
retry:
  %old = phi i64 [ %first, %0 ], [ %seen, %retry ]
  %flags = and i64 %old, {FLAG}
  %other = or disjoint i64 %flags, 2
  %pair = call {{ i8, i64 }} asm "cmpxchgq $3, %gs:$2", "={{@ccz}},={{ax}},=*m,r,1,*m,~{{memory}}"({ptr}, i64 {new}, i64 %old, {ptr})
  %seen = extractvalue {{ i8, i64 }} %pair, 1
  %zf = extractvalue {{ i8, i64 }} %pair, 0
  %ok = trunc nuw i8 %zf to i1
  br i1 {done}
out:
  ret void
""")


def call(name):
    return f"  call void @{name}(i1 true, i64 0)\n"


def raw_exchange(name, template, new, done="%ok, label %out, label %retry"):
    """A cmpxchg retry block with a caller-chosen template and new value."""
    ptr = "ptr elementtype(i64) @__preempt_count"
    return define(name, f"""  %first = {READ}
  br label %retry
retry:
  %old = phi i64 [ %first, %0 ], [ %seen, %retry ]
  %pair = call {{ i8, i64 }} asm "{template}", "={{@ccz}},={{ax}},=*m,r,1,*m,~{{memory}}"({ptr}, i64 {new}, i64 %old, {ptr})
  %seen = extractvalue {{ i8, i64 }} %pair, 1
  %zf = extractvalue {{ i8, i64 }} %pair, 0
  %ok = trunc nuw i8 %zf to i1
  br i1 {done}
out:
  ret void
""")


def flag_site(op, value):
    """An and/or on %gs:$1 whose constant operand names the other input."""
    ptr = "ptr elementtype(i64) @__preempt_count"
    return (f'  %v = call i64 asm "{op}q $2, %gs:$1", "=r,=*m,r,*m"'
            f'({ptr}, i64 {value}, {ptr})\n')


def straight(name, *body):
    return define(name, "".join(body) + "  ret void\n")


UNITS = {
    "a.ll": straight("unlock", DEC) + straight("lock", INC)
            + straight("nested", call("lock"), call("lock"), call("unlock"), call("unlock"))
            + straight("weighted", site("addq", 512), site("addq", -511), DEC)
            + straight("opaque", site("addq", "%v"))
            + straight("above", call("opaque"))
            + define("again", "  br i1 %c, label %more, label %out\nmore:\n" + INC
                     + DEC + call("again") + "  br label %out\nout:\n  ret void\n")
            # Holding across recursion has no finite peak.
            + define("deeper", "  br i1 %c, label %more, label %out\nmore:\n" + INC
                     + call("deeper") + DEC + "  br label %out\nout:\n  ret void\n")
            + define("grows", "  br label %loop\nloop:\n" + INC
                     + "  br i1 %c, label %loop, label %out\nout:\n  ret void\n")
            # Callers of unbounded recursion keep their net change.
            + straight("over", call("deeper"), INC, call("deeper"), DEC)
            # Releasing before each recursion has no finite requirement.
            + define("drains", "  br i1 %c, label %more, label %out\nmore:\n" + DEC
                     + call("drains") + "  br label %out\nout:\n  ret void\n")
            + straight("twice", call("either")),
    "b.ll": straight("either", INC)
            + straight("handler_fn", INC, DEC) + straight("nonhandler_fn", INC),
    "c.ll": straight("either"),
    # LLVM instructions which write the counter or expose its address.
    "d.ll": straight("stores", "  store i64 5, ptr @__preempt_count\n")
            + straight("segment", "  store volatile i64 %v, ptr addrspace(256) @__preempt_count\n")
            + straight("rmw", "  %o = atomicrmw add ptr @__preempt_count, i64 1 seq_cst\n")
            + straight("swaps", "  %o = cmpxchg ptr @__preempt_count, i64 0, i64 1 seq_cst seq_cst\n")
            + straight("fills", "  call void @llvm.memset.p0.i64(ptr @__preempt_count, i8 0, i64 8, i1 false)\n")
            + straight("offset", "  store i8 0, ptr getelementptr (i8, ptr @__preempt_count, i64 1)\n")
            + straight("escapes", "  call void @opaque_sink(ptr @__preempt_count)\n")
            + straight("shifted", '  call void asm sideeffect "incq %gs:$0", "=*m,*m"('
                       + ", ".join(["ptr elementtype(i64) getelementptr (i8, ptr @__preempt_count, i64 8)"] * 2)
                       + ")\n")
            + straight("quoted", '  store i64 5, ptr @"__preempt_count"\n')
            + straight("escaped", '  store i64 5, ptr @"__preempt\\5Fcount"\n')
            + straight("indirectly", call("quoted"))
            + define("via_indirect", "  %f = load ptr, ptr @fn\n  call void %f(i1 true, i64 0)\n  ret void\n")
            + straight("via_undefined", call("missing_callee"))
            + straight("via_asm", '  call void asm sideeffect "nop", ""()\n')
            # Templates which spell the symbol need no operand to write it.
            + straight("named", '  call void asm sideeffect "incq %gs:__preempt_count(%rip)", ""()\n')
            + straight("immediate", '  call void asm sideeffect "movq $$__preempt_count, %rax", "~{rax}"()\n')
            + straight("spelled", '  call void asm sideeffect "incq __preempt\\5Fcount+4(%rip)", ""()\n')
            + straight("namesake", '  call void asm sideeffect "incq __preempt_count.copy(%rip)", ""()\n')
            # Reads and a global whose name only starts alike change nothing.
            + straight("reads", "  %a = load i64, ptr @__preempt_count\n",
                       "  %b = load volatile i64, ptr addrspace(256) @__preempt_count\n")
            + straight("other", "  store i64 0, ptr @__preempt_count.copy\n",
                       '  store i64 0, ptr @"__preempt_count copy"\n'),
    # Only a value read earlier in the same invocation restores the counter.
    "f.ll": write_back("restores") + straight("restoring", call("restores"), call("unlock"))
            + write_back("argument", source="%v")
            + write_back("elsewhere", source="%g",
                         before="  %g = load i64, ptr @stash\n")
            + write_back("keeps_flags", mask=-1)
            # Leaving on failure keeps the unit, so both net changes remain.
            + write_back("on_failure", done="%ok, label %retry, label %out")
            + write_back("later", after="  call void @lock(i1 true, i64 0)\n")
            + write_back("unchecked", done="%c, label %out, label %retry"),
    # An exchange may write a constant next to the flag bits.
    "g.ll": reset("to_two", "%other") + reset("to_zero", "%flags")
            + straight("after_reset", call("to_two"), DEC)
            + straight("too_far", call("to_zero"), DEC)
            + reset("kept", "%other", before=INC)
            + reset("unknown", "%v")
            # The failure edge writes nothing.
            + reset("one_try", "%other", done="%ok, label %out, label %quit\nquit:\n  ret void\n"
                    "dead:\n  br i1 %c, label %out, label %retry"),
    # The same flag guards the acquisition and the release.
    "e.ll": define("guarded", "  br i1 %c, label %take, label %mid\ntake:\n" + INC
                   + "  br label %mid\nmid:\n  br i1 %c, label %drop, label %out\ndrop:\n"
                   + DEC + "  br label %out\nout:\n  ret void\n")
            + straight("usesguarded", call("guarded"))
            # A new value of the flag says nothing about the old one.
            + define("refreshed", "  br label %head\nhead:\n  %f = icmp eq i64 %v, 0\n"
                     + "  br i1 %f, label %take, label %mid\ntake:\n" + INC
                     + "  br label %mid\nmid:\n  %g = freeze i1 %f\n"
                     + "  br i1 %g, label %drop, label %out\ndrop:\n" + DEC
                     + "  br label %out\nout:\n  ret void\n")
            # Inside a loop the flag is defined again before each use.
            + define("looped", "  br label %head\nhead:\n  %f = icmp eq i64 %v, 0\n"
                     + "  br i1 %f, label %take, label %mid\ntake:\n" + INC
                     + "  br label %mid\nmid:\n  br i1 %f, label %drop, label %latch\ndrop:\n"
                     + DEC + "  br label %latch\nlatch:\n  br i1 %c, label %head, label %out\n"
                     + "out:\n  ret void\n"),
}


ALIAS_UNITS = {
    # A public alias, an alias chain, and a local alias to a local definition.
    "e.ll": straight("lock", INC) + straight("unlock", DEC)
            + "@lock_alias = alias void (i1, i64), ptr @lock\n"
            + "@lock_alias2 = alias void (i1, i64), ptr @lock_alias\n"
            + "define internal void @held(i1 %c, i64 %v) {\n" + INC + "  ret void\n}\n"
            + "@held_alias = internal alias void (i1, i64), ptr @held\n"
            + "define internal void @priv(i1 %c, i64 %v) {\n" + INC + "  ret void\n}\n"
            + "@shared = internal alias void (i1, i64), ptr @priv\n"
            + "@loop1 = alias void (i1, i64), ptr @loop2\n"
            + "@loop2 = alias void (i1, i64), ptr @loop1\n"
            + "@dangling = alias void (i1, i64), ptr @missing\n"
            + "@data_alias = alias i64, ptr @__preempt_count\n"
            + straight("via_public_alias", call("lock_alias"))
            + straight("via_chain", call("lock_alias2"))
            + straight("via_internal_alias", call("held_alias"))
            + straight("via_local_shared", call("shared"))
            + straight("via_loop", call("loop1"))
            + straight("via_dangling", call("dangling"))
            + straight("via_data", call("data_alias")),
    # The public definition of a name a local alias in another unit shadows,
    # and a weak alias of the same name as a public definition.
    "f.ll": straight("shared", DEC)
            + straight("mixed", DEC)
            + "@mixed = weak alias void (i1, i64), ptr @lock\n"
            + straight("via_public_shared", call("shared"))
            + straight("via_mixed", call("mixed")),
    # A public alias to a name with several public definitions.
    "g.ll": "@either_alias = alias void (i1, i64), ptr @either\n"
            + straight("via_either_alias", call("either_alias")),
    "h.ll": straight("either", INC),
    "i.ll": straight("either"),
}


FLAG_UNITS = {
    # Bit 63 is a flag in tests/resource/preempt.toml; the counter is the rest.
    "flag.ll": straight("flag_set", flag_site("or", -9223372036854775808))
            + straight("flag_clear", flag_site("and", 9223372036854775807))
            + straight("flag_mixed", flag_site("or", 1))
            + straight("flag_wide", flag_site("and", 0)),
}


class ResourceTest(unittest.TestCase):
    def run_tool(self, *extra, units=None, pack=None):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            pack_path = pack or PACK
            if isinstance(pack_path, str):
                pack_path = tmp / "pack.toml"
                pack_path.write_text(pack)
            for name, body in (UNITS if units is None else units).items():
                (tmp / name).write_text(HEAD + body)
            done = subprocess.run(
                [sys.executable, ROOT / "solver/flow/resource_tx.py", "--work-dir", tmp,
                 "--pack", pack_path, "--out-dir", tmp / "out", "--json", tmp / "r.json", *extra],
                cwd=ROOT, text=True, capture_output=True)
            self.assertTrue((tmp / "r.json").exists(), done.stderr + done.stdout)
            self.source = (tmp / "out/ResourceReplay.lean").read_text()
            return done.returncode, json.loads((tmp / "r.json").read_text())

    def listed_handlers(self):
        return {int(k) for group in re.findall(r"def handlers\d+ : List Nat := \[(.*)\]", self.source)
                for k in group.split(",") if k}

    def check_source(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "ResourceReplay.lean"
            path.write_text(source)
            return subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", path],
                                  cwd=ROOT, text=True, capture_output=True)

    def test_replay(self):
        code, report = self.run_tool("--root", "nested", "--flag-mask", "0x8000000000000000")
        self.assertEqual(code, 0)
        self.assertTrue(report["stats"]["replayed"])
        found = {f["name"]: (f["req"], f["peak"], f["deltas"]) for f in report["functions"]
                 if f["unit"] != "g.ll"}
        fixed = {f["name"]: (f["req"], f["peak"], f["deltas"], f["consts"])
                 for f in report["functions"] if f["unit"] == "g.ll"}
        self.assertEqual(fixed, {
            "to_two": (0, 2, [], [2]), "to_zero": (0, 0, [], [0]),
            "after_reset": (0, 2, [], [1]), "kept": (0, 2, [], [2]),
            "one_try": (0, 2, [0], [2])})
        # Both linked candidates keep their own summary.
        self.assertEqual(sorted(f["peak"] for f in report["functions"] if f["name"] == "either"), [0, 1])
        del found["either"]
        self.assertEqual(found, {
            "unlock": (1, 0, [-1]), "lock": (0, 1, [1]), "nested": (0, 2, [0]),
            "weighted": (0, 512, [0]), "again": (0, 1, [0]),
            "twice": (0, 1, [0, 1]), "guarded": (0, 1, [0]), "usesguarded": (0, 1, [0]),
            "refreshed": (1, 1, [-1, 0, 1]), "looped": (0, 1, [0]),
            "reads": (0, 0, [0]), "other": (0, 0, [0]),
            "handler_fn": (0, 1, [0]), "nonhandler_fn": (0, 1, [1]),
            "via_indirect": (0, 0, [0]), "via_undefined": (0, 0, [0]),
            "via_asm": (0, 0, [0]), "namesake": (0, 0, [0]),
            # The unit kept by `lock` is gone again.
            "restores": (0, 1, [0]), "restoring": (1, 1, [-1]), "on_failure": (0, 1, [0, 1])})
        self.assertEqual(sorted(f["name"] for f in report["functions"] if f["split"]),
                         ["guarded", "looped"])
        self.assertEqual(
            {f["name"]: (f["req"], f["deltas"]) for f in report["net_only"]},
            {"deeper": (0, [0]), "over": (0, [0])})
        # Handler-eligible: entry requirement 0 and no nonzero net change.
        # nested, guarded, usesguarded, looped, weighted, again, reads, other,
        # handler_fn, restores, and both either summaries qualify; lock, refreshed
        # and nonhandler_fn do not. Among the qualifying, those resting on assumed
        # callees are restores, the via_* and namesake functions.
        self.assertEqual(report["stats"]["interrupt_handlers"], 15)
        self.assertEqual(report["stats"]["interrupt_handlers_without_assumed_callees"], 10)
        self.assertEqual(report["stats"]["unsummarized"], {
            "unmodeled counter update": 20, "callee without summary": 3, "unbounded height": 2,
            "no fixed point": 1, "release below a constant": 1})
        # Root-cause blockers, largest blast radius first. `opaque` leaves
        # `above` behind and `quoted` leaves `indirectly`; the other
        # root failures have no defined caller reaching them. Inference
        # failures (`grows`, `deeper`) are not blockers.
        self.assertEqual(report["stats"]["unsummarized_blockers"], [
            {"unit": "a.ll", "name": "opaque", "reason": "unmodeled counter update", "affected": 1},
            {"unit": "d.ll", "name": "quoted", "reason": "unmodeled counter update", "affected": 1},
            *[{"unit": "d.ll", "name": n, "reason": "unmodeled counter update", "affected": 0}
              for n in ("escaped", "escapes", "fills", "immediate", "named", "offset",
                        "rmw", "segment", "shifted", "spelled", "stores", "swaps")],
            # Constant writes that stay rejected.
            *[{"unit": u, "name": n, "reason": "unmodeled counter update", "affected": 0}
              for u, n in (("f.ll", "argument"), ("f.ll", "elsewhere"), ("f.ll", "keeps_flags"),
                           ("f.ll", "later"), ("f.ll", "unchecked"), ("g.ll", "unknown"))]])
        # Per-kind premises: via_indirect/via_undefined/via_asm and their caller.
        by_name = {f["name"]: f for f in report["functions"]}
        self.assertEqual(by_name["via_indirect"]["assumptions"], ["indirect"])
        self.assertEqual(by_name["via_undefined"]["assumptions"], ["undefined"])
        self.assertEqual(by_name["via_asm"]["assumptions"], ["assembly"])
        # `twice` resolves to a linked choice between the two `either`s, not an assumption.
        self.assertEqual(by_name["twice"]["assumptions"], [])
        self.assertEqual(by_name["namesake"]["assumptions"], ["assembly"])
        self.assertEqual(report["stats"]["assumed_callees_by_kind"],
                         {"assembly": 2, "indirect": 1,
                          "narrow-restore-bound": 3, "undefined": 4})
        # The active assumed callees are the three undefined fixtures and the
        # three narrow-restore carriers (restores, restoring, and the caller
        # inheriting from them).
        self.assertEqual(report["stats"]["active_assumed_callees_by_kind"],
                         {"narrow-restore-bound": 3, "undefined": 3})
        self.assertEqual(report["stats"]["largest_assumed_premise"], ["undefined", 4])
        # The replay lists exactly the keys that require nothing and net zero.
        listed = self.listed_handlers()
        keys = {f["key"]: f["name"] for f in report["functions"]}
        self.assertEqual({keys[k] for k in listed if k in keys},
                         {"nested", "guarded", "usesguarded", "looped", "weighted", "again",
                          "reads", "other", "namesake", "handler_fn",
                          "via_indirect", "via_undefined", "via_asm", "either", "restores"})
        # Lean rejects a list which names a function with a net change.
        lock = next(k for k, name in keys.items() if name == "lock")
        forged = re.sub(r"(def handlers0 : List Nat := \[)", rf"\g<1>{lock}, ", self.source)
        self.assertNotEqual(forged, self.source)
        done = self.check_source(forged)
        self.assertNotEqual(done.returncode, 0, done.stdout)
        self.assertIn("decide", done.stdout)
        print(f"nested handlers: {len(listed)} of {self.source.count('⟨⟨')} table entries")

    def test_aliases(self):
        code, report = self.run_tool("--propose-only", units=ALIAS_UNITS)
        self.assertEqual(code, 0)
        found = {f["name"]: (f["req"], f["peak"], f["deltas"], f["assumed_callees"])
                 for f in report["functions"]}
        # A public alias, an alias chain and local aliases carry the aliasee.
        self.assertEqual(found["via_public_alias"], (0, 1, [1], False))
        self.assertEqual(found["via_chain"], (0, 1, [1], False))
        self.assertEqual(found["via_internal_alias"], (0, 1, [1], False))
        self.assertEqual(found["via_local_shared"], (0, 1, [1], False))
        # A local alias in one unit does not bind a public definition elsewhere.
        self.assertEqual(found["via_public_shared"], (1, 0, [-1], False))
        # Weak alias plus public definition of one name allows each candidate.
        self.assertEqual(found["via_mixed"], (1, 1, [-1, 1], False))
        # A public alias to a name with several definitions allows each.
        self.assertEqual(found["via_either_alias"], (0, 1, [0, 1], False))
        # Cycles, dangling and non-function aliases stay assumed.
        for name in ("via_loop", "via_dangling", "via_data"):
            self.assertEqual(found[name], (0, 0, [0], True), name)
        self.assertEqual(report["stats"]["unsummarized"], {})

    def test_root_underflow(self):
        code, report = self.run_tool("--root", "unlock", "--propose-only")
        self.assertEqual(code, 1)
        self.assertEqual(report["stats"]["rejected_roots"], ["unlock"])

    def test_root_emits_lean_theorem(self):
        # `nested` is summarized and requires nothing, so the replay carries a
        # theorem applying `sound` from counter zero, under the axiom audit.
        code, report = self.run_tool("--root", "nested")
        self.assertEqual(code, 0)
        key = next(f["key"] for f in report["functions"] if f["name"] == "nested")
        self.assertIn(f"theorem root{key}Req", self.source)
        self.assertIn(f"theorem root{key} ", self.source)
        self.assertIn(f"(run : Steps graph (initial {key} B 0) u) : Safe F.sum 0 u",
                      self.source)
        self.assertIn(f"``root{key}", self.source)
        self.assertNotIn("sorry", self.source)

    def test_root_ambiguous_or_unknown_rejected(self):
        # Two defined summaries share the name `either`, and `missing` is not
        # defined at all: neither can carry a single root theorem.
        code, report = self.run_tool("--root", "either", "--root", "missing",
                                     "--propose-only")
        self.assertEqual(code, 1)
        self.assertEqual(report["stats"]["rejected_roots"], ["either", "missing"])
        self.assertNotIn("theorem root", self.source)
    def test_flag_bits_from_pack(self):
        code, report = self.run_tool("--propose-only", units=FLAG_UNITS)
        self.assertEqual(code, 0)
        found = {f["name"]: (f["req"], f["peak"], f["deltas"], f["assumed_callees"])
                 for f in report["functions"]}
        # and/or confined to the declared flag bit change no nesting.
        self.assertEqual(found["flag_set"], (0, 0, [0], False))
        self.assertEqual(found["flag_clear"], (0, 0, [0], False))
        # Touching a nesting bit, or clearing the whole word, is unmodeled.
        self.assertEqual(report["stats"]["unsummarized"], {"unmodeled counter update": 2})
        self.assertEqual(report["stats"]["flag_mask"], 0)

    def test_flag_mask_cli(self):
        bare = ('[asm_globals]\n__preempt_count = "preempt"\n\n'
                '[asm.preemptInc]\nacquire = "pinned"\n\n'
                '[asm.preemptDec]\nrelease = "pinned"\n')
        units = {"flag.ll": straight("lock", INC)
                 + straight("flag_set", flag_site("or", -9223372036854775808))}
        code, report = self.run_tool("--propose-only", units=units, pack=bare)
        self.assertEqual(code, 0)
        self.assertEqual(report["stats"]["unsummarized"], {"unmodeled counter update": 1})
        code, report = self.run_tool("--propose-only", "--flag-mask", "0x8000000000000000",
                                     units=units, pack=bare)
        self.assertEqual(code, 0)
        found = {f["name"]: (f["req"], f["peak"], f["deltas"]) for f in report["functions"]}
        self.assertEqual(found, {"lock": (0, 1, [1]), "flag_set": (0, 0, [0])})
        self.assertEqual(report["stats"]["flag_mask"], 9223372036854775808)

    def test_sparse_flag_mask_rejects_adds(self):
        # With flag bit 1, adding 1 to the word 1 gives 2, whose counter bits
        # are 0. No add projects onto such a field, while and/or still do.
        bare = ('[asm_globals]\n__preempt_count = "preempt"\n\n'
                '[asm.preemptInc]\nacquire = "pinned"\n\n'
                '[asm.preemptDec]\nrelease = "pinned"\n')
        units = {"f.ll": straight("unit", INC) + straight("weighted", site("addq", 512))
                 + straight("released", site("subq", 1))
                 + straight("parameter", "  %d = sub i32 1, %arg\n  %wide = sext i32 %d to i64\n",
                            site("addq", "%wide")).replace("i64 %v", "i32 %arg")
                 + straight("caller", "  call void @parameter(i1 true, i32 0)\n")
                 + straight("flag_set", flag_site("or", 2))}
        for extra, pack in ((("--flag-mask", "0x2"), bare),
                            ((), bare + "\n[flag_masks]\n__preempt_count = 2\n")):
            code, report = self.run_tool("--propose-only", *extra, units=units, pack=pack)
            self.assertEqual(code, 0)
            self.assertEqual([f["name"] for f in report["functions"]], ["flag_set"])
            self.assertIsNone(report["stats"]["counter_limit"])

    def test_counter_limit(self):
        # Flag bit 63 leaves a 63-bit field; a caller entering at B needs
        # B + peak within it.
        units = {"f.ll": straight("up", INC) + straight("down", DEC)}
        code, report = self.run_tool("--propose-only", units=units)
        self.assertEqual(code, 0)
        self.assertEqual(report["stats"]["counter_limit"], 2**63 - 1)
        self.assertEqual({f["name"]: (f["req"], f["peak"]) for f in report["functions"]},
                         {"up": (0, 1), "down": (1, 0)})

    def test_word_replay_headroom(self):
        # `up` is function 0 with peak 1: the last entry count with room for
        # its add is accepted by the replayed theorem, the next one is not.
        self.run_tool("--propose-only", units={"f.ll": straight("up", INC)})

        def use(count):
            return self.source + f"""
example {{F B}} (hf : graph.lookup 0 = some F) (hb : F.blocks[0]? = some B)
    (peak : F.sum.peak = 1) (req : F.sum.req = 0) (s : Word.State 63)
    (run : Word.Steps graph ⟨BitVec.ofNat 63 {count}, [⟨0, 0, B.acts, none⟩]⟩ s) :
    Safe F.sum {count} ⟨s.count.toNat, false, s.stack⟩ :=
  replayWord 0 F B hf hb {count} (by omega) (by rw [peak]; decide) s run
"""
        done = self.check_source(use(2**63 - 2))
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assertNotEqual(self.check_source(use(2**63 - 1)).returncode, 0)

    def test_add_width_must_match_operand(self):
        # A 32-bit add on a 64-bit operand drops the carry the graph predicts.
        units = {"f.ll": straight("unit", INC) + straight("short_inc", site("incl"))
                 + straight("short_add", site("addl", 1)) + straight("short_sub", site("subl", 1))
                 + straight("short_xadd", site("xaddl", 1))}
        code, report = self.run_tool("--propose-only", units=units)
        self.assertEqual(code, 0)
        self.assertEqual([f["name"] for f in report["functions"]], ["unit"])
        self.assertEqual(report["stats"]["counter_limit"], 2**63 - 1)

    def test_rule_cannot_override_the_write(self):
        # The rule for `add` claims a unit acquisition, or an effect on
        # another resource only; the instruction adds 5 either way.
        units = {"f.ll": straight("unit", INC) + straight("five", site("addq", 5))
                 + straight("one", site("addq", 1))}
        for claimed, accepted in (("pinned", ["one", "unit"]), ("other", ["unit"])):
            pack = (PACK.read_text()
                    + f'\n[asm.preemptAdd]\nacquire = "{claimed}"\n')
            code, report = self.run_tool("--propose-only", "--resource", "pinned",
                                         units=units, pack=pack)
            self.assertEqual(code, 0)
            self.assertEqual(sorted(f["name"] for f in report["functions"]), accepted, claimed)

    def test_counter_binding_covers_every_changing_rule(self):
        # With flag bit 1, `incq` takes the word 1 to 2, whose count is 0.
        head = '[asm_globals]\n__preempt_count = "preempt"\n[flag_masks]\n__preempt_count = 2\n'
        extra = ('[asm.preemptInc]\nrequires = ["pinned"]\nacquire = "pinned"\n'
                 '[asm.preemptDec]\nrelease = "pinned"\n')
        units = {"f.ll": straight("unit", INC) + straight("idle", "")}
        code, report = self.run_tool("--propose-only", units=units, pack=head + extra)
        self.assertEqual(code, 0)
        self.assertEqual([f["name"] for f in report["functions"]], ["idle"])
        self.assertEqual(report["stats"]["unsummarized"], {"unmodeled counter update": 1})
        # With a low field the extra requirement stays part of the summary.
        code, report = self.run_tool("--propose-only", units=units,
                                     pack=head.replace("= 2", "= 0x8000000000000000") + extra)
        self.assertEqual(code, 0)
        self.assertEqual({f["name"]: (f["req"], f["deltas"]) for f in report["functions"]},
                         {"unit": (1, [1]), "idle": (0, [0])})
        # Rules which change the resource without an acquiring increment are
        # refused, since nothing would check the instructions against them.
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "pack.toml"
            for rules in ('[asm.preemptDec]\nrelease = "pinned"\n',
                          '[asm.preemptAdd]\nacquire = "pinned"\n',
                          '[asm.preemptInc]\nrelease = "pinned"\n'):
                path.write_text(head + rules)
                with self.assertRaisesRegex(ValueError, "unsupported counter binding"):
                    counters(load_pack(path), "pinned")
                self.assertEqual(counters(load_pack(path), "other"), set())

    def test_rejected_function_does_not_narrow_the_counter_limit(self):
        # `mixed` has an accepted 32-bit add but no summary.
        units = {"f.ll": straight("unit", INC)
                 + straight("mixed", site("incl").replace("i64", "i32"), site("addq", "%v"))}
        code, report = self.run_tool("--propose-only", units=units)
        self.assertEqual(code, 0)
        self.assertEqual([f["name"] for f in report["functions"]], ["unit"])
        self.assertEqual(report["stats"]["counter_limit"], 2**63 - 1)
        self.assertIn("Word.Verified graph 63", self.source)

    def test_immediates_are_signed_at_the_access_width(self):
        def xadd(value):
            ptr = "ptr elementtype(i64) @__preempt_count"
            return (f'  %o = call i64 asm "xaddq $0, %gs:$1", "=r,=*m,0,*m"'
                    f'({ptr}, i64 {value}, {ptr})\n')

        units = {"f.ll": straight("down", site("addq", 2**64 - 1))
                 + straight("up", site("subq", 2**64 - 1))
                 + straight("fetch", xadd(2**64 - 2))
                 # A 32-bit literal on a 64-bit add is not that literal widened.
                 + straight("narrow", site("addq", 2**32 - 1).replace("i64 4", "i32 4"))
                 # The template, not the unused operand, gives the addend.
                 + straight("fixed", site("addq", 1).replace("$1, %gs", "$$5, %gs"))}
        code, report = self.run_tool("--propose-only", units=units)
        self.assertEqual(code, 0)
        self.assertEqual({f["name"]: (f["req"], f["peak"], f["deltas"])
                          for f in report["functions"]},
                         {"down": (1, 0, [-1]), "up": (0, 1, [1]), "fetch": (2, 0, [-2])})

    def test_cmpxchg_recognition(self):
        # An unrecognized cmpxchg before a recognized one in the same block
        # must not be silently skipped: the function gets no summary.
        ptr = "ptr elementtype(i64) @__preempt_count"
        bad_first = define("bad_first", f"""  %first = {READ}
  %pair0 = call {{ i8, i64 }} asm "cmpxchgq $3, %gs:$2", "={{@ccz}},={{ax}},=*m,r,1,*m,~{{memory}}"({ptr}, i64 7, i64 %first, {ptr})
  br label %retry
retry:
  %old = phi i64 [ %first, %0 ], [ %seen, %retry ]
  %pair = call {{ i8, i64 }} asm "cmpxchgq $3, %gs:$2", "={{@ccz}},={{ax}},=*m,r,1,*m,~{{memory}}"({ptr}, i64 2, i64 %old, {ptr})
  %seen = extractvalue {{ i8, i64 }} %pair, 1
  %zf = extractvalue {{ i8, i64 }} %pair, 0
  %ok = trunc nuw i8 %zf to i1
  br i1 %ok, label %out, label %retry
out:
  ret void
""")
        units = {"x.ll": bad_first
                 + raw_exchange("swapped", "cmpxchgq $2, %gs:$3", 2)
                 + raw_exchange("narrow", "cmpxchgl $3, %gs:$2", 2)
                 # Pack flag bit 63 set: still a counter constant of 2.
                 + raw_exchange("flagged", "cmpxchgq $3, %gs:$2",
                                -9223372036854775806)}
        code, report = self.run_tool("--propose-only", units=units)
        self.assertEqual(code, 0)
        found = {f["name"]: f for f in report["functions"]}
        self.assertEqual(found["flagged"]["consts"], [2])
        # Rejected functions leave the summary list; their root cause is a
        # blocker in the statistics instead.
        self.assertTrue({b["name"] for b in report["stats"]["unsummarized_blockers"]}
                        >= {"bad_first", "swapped", "narrow"})
        self.assertFalse({"bad_first", "swapped", "narrow"} & set(found))
        self.assertEqual(report["stats"]["unsummarized"], {"unmodeled counter update": 3})

    def test_masked_exchange_delta(self):
        def exchange(name, expr, mask=2**63 - 1, flag_source="%old"):
            return reset(name, "%new").replace(
                "%other = or disjoint i64 %flags, 2",
                f"%next = {expr}\n  %low = and i64 %next, {mask}\n"
                "  %new = or disjoint i64 %low, %flags").replace(
                "and i64 %old,", f"and i64 {flag_source},")

        add = "add i64 %old, 2"
        body = (exchange("increase", add) + exchange("decrease", "sub i64 %old, 3")
                + reset("identity", "%old") + straight("caller", call("increase"))
                + exchange("dynamic", "add i64 %old, %v")
                + exchange("wrong_value", "add i64 %first, 2")
                + exchange("wrong_flags", add, flag_source="%first")
                + exchange("wrong_mask", add, 255)
                + exchange("wrong_op", "xor i64 %old, 2")
                + exchange("unchecked", add).replace("br i1 %ok", "br i1 %c")
                + exchange("mismatch", add).replace("i64 %new, i64 %old", "i64 %new, i64 %first"))
        code, report = self.run_tool(units={"delta.ll": body})
        self.assertEqual(code, 0)
        found = {f["name"]: f for f in report["functions"]}
        self.assertEqual({n: (r["req"], r["peak"], r["deltas"]) for n, r in found.items()},
                         {"increase": (0, 2, [2]), "decrease": (3, 0, [-3]),
                          "identity": (0, 0, [0]), "caller": (0, 2, [2])})
        self.assertEqual(found["identity"]["assumptions"], [])
        self.assertEqual(found["caller"]["assumptions"], ["counter-no-wrap"])
        self.assertEqual(report["stats"]["unsummarized"], {"unmodeled counter update": 7})

    def test_atomic_flags_and_other_object(self):
        def rmw(name, op, value):
            return straight(name, f"  %x = atomicrmw {op} ptr @__preempt_count, i64 {value} seq_cst\n")

        foreign = raw_exchange("foreign", "cmpxchgq $3, %gs:$2", "%v").replace(
            "@__preempt_count", "@other")
        mixed = foreign.replace("@foreign", "@mixed").replace(
            "i64 %old, ptr elementtype(i64) @other", "i64 %old, ptr elementtype(i64) @__preempt_count")
        foreign = foreign.replace("elementtype(i64)", "elementtype(ptr)")
        alias = foreign.replace("@foreign", "@via_alias").replace("@other", "@alias")
        body = ("@other = internal global ptr null\n@alias = alias i64, ptr @__preempt_count\n"
                + foreign + alias + mixed + rmw("set_flag", "or", FLAG) + rmw("clear_flag", "and", ~FLAG)
                + rmw("dynamic", "and", "%v") + rmw("counter", "or", 1) + rmw("clear", "and", 0))
        code, report = self.run_tool(units={"atom.ll": body})
        self.assertEqual(code, 0)
        self.assertEqual({r["name"]: r["assumptions"] for r in report["functions"]},
                         {"set_flag": [], "clear_flag": [], "foreign": ["assembly"]})

    def test_literal_counter_argument(self):
        update = straight("adjust", "  %d = sub i32 1, %arg\n  %wide = sext i32 %d to i64\n",
                          site("addq", "%wide"), DEC).replace("i64 %v", "i32 %arg")
        body = (update + straight("a", "  call void @adjust(i1 true, i32 512)\n")
                + straight("b", "  call void @adjust(i1 true, i32 513)\n")
                + straight("variable", "  %arg = trunc i64 %v to i32\n",
                           "  call void @adjust(i1 true, i32 %arg)\n"))
        code, report = self.run_tool(units={"args.ll": body})
        self.assertEqual(code, 0)
        self.assertEqual({r["name"]: (r["req"], r["deltas"]) for r in report["functions"]},
                         {"a": (512, [-512]), "b": (513, [-513])})
        self.assertEqual(report["stats"]["unsummarized_blockers"][0]["affected"], 1)

    def test_narrow_restore_bound_is_open(self):
        # `restores` uses the shl/ashr-32 form, so its restore is valid only
        # while the saved counter stays below 2^31. No checked bound proves
        # that, so it carries the explicit premise instead of an unconditional
        # certificate, and the caller inherits it.
        code, report = self.run_tool("--propose-only")
        self.assertEqual(code, 0)
        by_name = {f["name"]: f for f in report["functions"]}
        self.assertIn("narrow-restore-bound", by_name["restores"]["assumptions"])
        self.assertTrue(by_name["restores"]["assumed_callees"])
        self.assertIn("narrow-restore-bound", by_name["restoring"]["assumptions"])
        self.assertEqual(report["stats"]["assumed_callees_by_kind"].get("narrow-restore-bound"), 3)

    def test_blockers_deep_chain_and_choice_cycle(self):
        def row(unit, name, callees, reason=None, summary_=False):
            r = {"unit": unit, "name": name,
                 "blocks": [{"acts": [("call", j) for j in callees]}]}
            if reason:
                r["reason"] = reason
            if summary_:
                r["summary"] = (0, 0, [0], [])
            return r

        # 2,000 unsummarized callers in a chain ending at one root cause:
        # the recursive forward search raised RecursionError on this.
        rows = [row("c.ll", "deep_root", [], reason="unmodeled counter update")]
        for k in range(2000):
            rows.append(row("c.ll", f"f{k}", [k + 2 if k < 1999 else 0]))
        self.assertEqual(blockers(rows), [
            {"unit": "c.ll", "name": "deep_root",
             "reason": "unmodeled counter update", "affected": 2000}])

        # A cycle through a synthetic choice row: each defined caller is
        # counted once, the choice row is traversed but not counted, and
        # reachability continues through a summarized caller.
        rows = [
            row("c.ll", "root", [], reason="unmodeled counter update"),
            row("*", "leaf", [0]),
            row("c.ll", "a", [1, 3]),
            row("c.ll", "b", [1, 2]),
            row("c.ll", "c", [2, 3]),
            row("c.ll", "summarized", [1], summary_=True),
            row("c.ll", "via_summary", [5]),
        ]
        self.assertEqual(blockers(rows), [
            {"unit": "c.ll", "name": "root",
             "reason": "unmodeled counter update", "affected": 4}])

    def test_flag_masks_validation(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "p.toml"
            for text in ('[asm_globals]\nx = "preempt"\n[flag_masks]\ny = 1\n',
                         '[asm_globals]\nx = "preempt"\n[flag_masks]\nx = -1\n',
                         '[asm_globals]\nx = "preempt"\n[flag_masks]\nx = true\n'):
                path.write_text(text)
                with self.assertRaises(ValueError, msg=text):
                    load_pack(path)


if __name__ == "__main__":
    unittest.main()
