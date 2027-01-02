"""Function-local LLVM fingerprints used by the Flow certificate cache."""

from collections import Counter
from contextlib import closing
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
sys.path.insert(0, str(ROOT / "solver" / "isa"))
import cache as cache
import summary as summary


IR = '''define i32 @visit(ptr %p) #1 !dbg !2 {
entry:
    #dbg_value(ptr %p, !3, !DIExpression(), !4)
  %v = load i32, ptr %p, !dbg !4, !range !5
  call void @checkpoint(i32 %v) #6, !dbg !4
  br label %loop

loop:                                             ; preds = %loop, %entry
  %c = icmp eq i32 %v, 0
  br i1 %c, label %loop, label %done, !llvm.loop !7

done:
  ret i32 %v, !dbg !4
}
attributes #1 = { noinline }
attributes #6 = { nounwind }
!4 = !DILocation(line: 7, column: 8, scope: !2)
!5 = !{i32 0, i32 8}
!7 = distinct !{!7, !4, !8}
!8 = !{!"llvm.loop.unroll.count", i32 4}
!9 = !{!"unused"}
'''


def fingerprint(text):
    return next(summary.summarize(text))["ir_hash"]


class FunctionHash(unittest.TestCase):
    def test_local_numbering(self):
        shifted = IR.replace("#1", "#19").replace("#6", "#1").replace("!5", "!22")
        shifted = shifted.replace("!7", "!42").replace("!8", "!7")
        self.assertEqual(fingerprint(IR), fingerprint(shifted))
        self.assertEqual(fingerprint(IR), fingerprint(IR.replace("unused", "changed")))
        self.assertEqual(fingerprint(IR), fingerprint(IR.replace("%loop, %entry", "%entry, %loop")))
        for old, new in (("nounwind", "readonly"), ("noinline", "alwaysinline"),
                         ("i32 8", "i32 9"), ("i32 4", "i32 6"), ("icmp eq", "icmp ne")):
            with self.subTest(change=old):
                self.assertNotEqual(fingerprint(IR), fingerprint(IR.replace(old, new)))

    def test_debug_stripping(self):
        clean = IR.replace(" !dbg !2", "").replace(", !dbg !4", "").replace("!7, !4,", "!7,")
        clean = "\n".join(line for line in clean.splitlines() if "#dbg_" not in line)
        legacy = IR.replace("    #dbg_value(ptr %p, !3, !DIExpression(), !4)",
                            "  tail call void @llvm.dbg.value(metadata ptr %p, metadata !3, "
                            "metadata !DIExpression()), !dbg !4")
        for ir in (clean, legacy, IR.replace("line: 7", "line: 77"),
                   IR.replace("!range !5", "!range !5, !DIAssignID !99")):
            self.assertEqual(fingerprint(ir), fingerprint(IR))
        bare = IR.replace(", !llvm.loop !7", "")
        self.assertEqual(fingerprint(bare), fingerprint(IR.replace("!7, !4, !8", "!7, !4")))
        self.assertNotEqual(fingerprint(bare), fingerprint(IR))

    def test_quotes(self):
        asm = '  call void asm sideeffect "nop; #6, !dbg !4, !srcloc !5, !9", ""(), !srcloc !11'
        ir = IR.replace("  call void @checkpoint(i32 %v) #6, !dbg !4", asm)
        self.assertEqual(fingerprint(ir), fingerprint(ir.replace("nounwind", "readonly")))
        self.assertEqual(fingerprint(ir), fingerprint(ir.replace("!11", "!20")))
        for old in ("#6", "!dbg !4", "!srcloc !5", "!9"):
            changed = ir.replace(asm, asm.replace(old, "!"))
            self.assertNotEqual(fingerprint(ir), fingerprint(changed))

    def test_metadata_graph(self):
        ir = IR.replace("!range !5", "!custom !10") + """
!10 = distinct !{!11, !11}
!11 = distinct !{!10, !"#1, !dbg !4"}
!12 = distinct !{!10, !"#1, !dbg !4"}
"""
        self.assertNotEqual(fingerprint(ir), fingerprint(ir.replace("!11, !11", "!11, !12")))
        self.assertNotEqual(fingerprint(ir), fingerprint(ir.replace("!10, !", "!11, !")))
        self.assertNotEqual(fingerprint(ir), fingerprint(ir.replace('!"#1', '!"#2')))
        self.assertNotEqual(fingerprint(ir), fingerprint(ir.replace("!custom !10", "!custom !99")))

    def test_deep_metadata(self):
        chain = "".join(f"!{i} = !{{!{i + 1}}}\n" for i in range(20, 2020))
        ir = IR.replace("!range !5", "!custom !20") + chain
        self.assertNotEqual(fingerprint(ir), fingerprint(ir + '!2020 = !{i32 0}\n'))

    def test_type_closure(self):
        ir = '''%outer = type <{ [3 x %"part; %other"], i32 }>
%"part; %other" = type { %0, %0 } ; %other
%0 = type { i16 }
%other = type { i8 }
define ptr @lookup(ptr %p) {
  %addr = getelementptr %outer, ptr %p, i64 0, i32 1
  ret ptr %addr
}
'''
        before = fingerprint(ir)
        for old, new in (("i16", "i32"), ("3 x", "2 x"), ("%0, %0", "%0")):
            self.assertNotEqual(before, fingerprint(ir.replace(old, new)))
        self.assertEqual(before, fingerprint(ir.replace("i8", "i64")))
        self.assertEqual(before, fingerprint(ir.replace(" ; %other", "")))
        types, fn = ir.split("define")
        self.assertEqual(before, fingerprint("\n".join(reversed(types.splitlines())) + "\ndefine" + fn))

    def test_type_reference_context(self):
        types = "%item = type { i16 }\n"
        for use in ("define void @f(ptr byval(%item) %p) {\n  ret void\n}\n",
                    "define void @f() {\n  ret void, !tag !1\n}\n!1 = !{%item zeroinitializer}\n"):
            self.assertNotEqual(fingerprint(types + use), fingerprint(types.replace("i16", "i8") + use))
        quoted = '''define void @"%item"(ptr %item.ptr) {
    #dbg_value(%item zeroinitializer, !3, !DIExpression(), !4)
  call void asm sideeffect "nop; %item", ""()
  ret void ; %item
}
'''
        self.assertEqual(fingerprint(types + quoted), fingerprint(quoted))

    def test_deep_type_graph(self):
        ir = "define void @f() {\n  %p = alloca %t0\n  ret void\n}\n"
        ir += "".join(f"%t{i} = type {{ %t{i+1} }}\n" for i in range(2000))
        self.assertNotEqual(fingerprint(ir + "%t2000 = type { i8 }\n"),
                            fingerprint(ir + "%t2000 = type { i32 }\n"))

    def test_deep_type_graph_with_layout(self):
        # A readable layout asks for strides through every named record before
        # emission; the chain must compute without recursing and keep the
        # containing function and its fingerprint.
        sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
        import extract as K
        depth = 2000
        types = "".join(f"%t{i} = type {{ i8, %t{i+1} }}\n" for i in range(depth))
        types += f"%t{depth} = type {{ i64 }}\n"
        wide = ('target datalayout = "e-p:64:64-i64:64"\n' + types +
                "define ptr @f() {\n  %p = alloca %t0\n  ret ptr %p\n}\n")
        narrow = wide.replace("i64:64", "i64:32")
        for text, ok in ((wide, True), (narrow, False)):
            fn, = list(K.iter_functions(text))
            ins = fn["blocks"][0][1][0]
            emitted = K.emit_insn(ins)
            self.assertEqual("Instr.alloca" in emitted, ok)
            self.assertEqual("Instr.extram" in emitted, not ok)
            self.assertIn("= alloca", K.canon_insn(ins))
            self.assertIn("ir_hash", next(summary.summarize(text)))
        self.assertNotEqual(fingerprint(wide), fingerprint(narrow))
        # A deep array chain computes the same way.
        arrays = ("target datalayout = \"e-p:64:64-i64:64\"\n" +
                  "".join(f"%a{i} = type [2 x %a{i+1}]\n" for i in range(depth)) +
                  f"%a{depth} = type {{ i8 }}\n" +
                  "define ptr @f() {\n  %p = alloca %a0\n  ret ptr %p\n}\n")
        fn, = list(K.iter_functions(arrays))
        self.assertIn("Instr.alloca", K.emit_insn(fn["blocks"][0][1][0]))
        # Shallow controls keep matching strides accepted and mismatched
        # strides declined, including a cycle embedded by value.
        shallow = ('target datalayout = "e-p:64:64-i64:ALIGN"\n'
                   "%inner = type { i64 }\n%outer = type { i8, %inner }\n"
                   "define ptr @g() {\n  %p = alloca %outer\n  ret ptr %p\n}\n")
        for al, ok in ((64, True), (32, False)):
            fn, = list(K.iter_functions(shallow.replace("ALIGN", str(al))))
            emitted = K.emit_insn(fn["blocks"][0][1][0])
            self.assertEqual("Instr.alloca" in emitted, ok)
            self.assertEqual("Instr.extram" in emitted, not ok)
        cycle = ('target datalayout = "e-p:64:64-i64:64"\n'
                 "%a = type { %b }\n%b = type { %a }\n"
                 "define ptr @h() {\n  %p = alloca %a\n  ret ptr %p\n}\n")
        fn, = list(K.iter_functions(cycle))
        emitted = K.emit_insn(fn["blocks"][0][1][0])
        self.assertIn("Instr.extram", emitted)
        self.assertNotIn("Instr.alloca", emitted)

    @unittest.skipUnless(shutil.which("clang"), "requires clang")
    def test_clang_nested_layout_reuse(self):
        source = """
        struct inner { int words[COUNT]; };
        struct outer { struct inner data; int x; };
        int read_x(struct outer *p) { return p->x; }
        int unrelated(int x) { return x; }
        """
        names = ["read_x", "unrelated"]
        rules = {("functions", name): [[], []] for name in names}
        for target in ("x86_64-linux-gnu", "aarch64-linux-gnu"):
            with (self.subTest(target=target), tempfile.TemporaryDirectory() as tmp,
                  closing(sqlite3.connect(":memory:")) as db):
                path = Path(tmp) / "layout.ll"
                for count, expected in ((1, names), (2, ["read_x"]), (1, [])):
                    subprocess.run(["clang", "--target=" + target, "-O0", "-S", "-emit-llvm",
                                    f"-DCOUNT={count}", "-x", "c", "-", "-o", path],
                                   input=source, text=True, check=True)
                    stats = Counter()
                    units, public = cache.index(db, [("layout.c", path)], stats, rules)
                    todo = list(cache.misses(db, units, public, {}, "test", None, stats))
                    self.assertCountEqual([item[2] for item in todo], expected)
                    db.executemany("INSERT INTO checked VALUES (?)", [(item[0],) for item in todo])

    @unittest.skipUnless(shutil.which("clang"), "requires clang")
    def test_clang_incremental(self):
        source = """
        extern void checkpoint(void);
        int first(int i) { checkpoint(); return i + 1; }
        int second(int count, int *p) {
            for (int i = 0; i < count; i++) {
                asm volatile ("" ::: "memory");
                checkpoint();
                p[i]++;
            }
            return count;
        }
        """
        edited = source.replace("return i + 1;", "checkpoint();\nreturn i + 2;")
        for target in ("x86_64-linux-gnu", "aarch64-linux-gnu"):
            for opt in ("-O0", "-O2"):
                with (self.subTest(target=target, opt=opt), tempfile.TemporaryDirectory() as tmp,
                      closing(sqlite3.connect(":memory:")) as db):
                    path = Path(tmp) / "example.ll"
                    revisions = []
                    for text in (source, edited):
                        subprocess.run(["clang", "--target=" + target, opt, "-g", "-S", "-emit-llvm",
                                        "-x", "c", "-", "-o", path], input=text, text=True, check=True)
                        stats = Counter()
                        units, public = cache.index(db, [("example.c", path)], stats,
                                                    {("calls", "checkpoint"): ["ban:busy"]})
                        todo = list(cache.misses(db, units, public, {}, "test", None, stats))
                        self.assertEqual(stats["unit_hits"], 0)
                        revisions.append({item[2]: item[0] for item in todo})
                    before, after = revisions
                    self.assertNotEqual(before["first"], after["first"])
                    self.assertEqual(before["second"], after["second"])


if __name__ == "__main__":
    unittest.main()
