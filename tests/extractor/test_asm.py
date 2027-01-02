"""Run after lake build with python3 -m unittest discover -s tests/extractor."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
sys.path.insert(0, str(ROOT / "solver" / "isa"))
import extract as K

X86 = "x86_64-linux-gnu"
ARM = "aarch64-linux-gnu"


def kind(template, target=X86):
    return K.parse_one_insn(f'call void asm sideeffect "{template}", ""()', target)["site"]["kind"]


class AsmTest(unittest.TestCase):
    def test_x86(self):
        for template, expected in [
            ("cli", "x86Cli"), ("sti", "x86Sti"), ("mfence", "x86Mfence"),
            (r"lock;\0A\09xaddl $0, $1", "x86LockXadd"),
            ("lock cmpxchgq $3, $1", "x86LockCmpxchg"),
            ("lock cmpxchg16b $1", "x86LockCmpxchg"),
            ("lock decl $0", "x86LockRmw"), ("lock orb ${1:b},$0", "x86LockRmw"),
            ("xaddl $0, $1", "unknown"), ("cli; sti", "unknown"),
            (r"lock xaddq $0,$1\0Asti", "unknown"), ("# cli", "unknown"),
        ]:
            with self.subTest(template=template):
                self.assertEqual(kind(template), expected)
                self.assertEqual(kind(template, ARM), "unknown")
        self.assertEqual(kind("mfence", ""), "unknown")

    def test_empty_memory_clobber(self):
        for triple in (ARM, X86):
            line = 'call void asm sideeffect "", "~{memory}"()'
            self.assertEqual(K.parse_one_insn(line, triple)["site"]["kind"], "emptyMemoryClobber")
            self.assertEqual(kind("", triple), "unknown")
            # Byte escapes decoding to only whitespace are the same blank
            # template, while a decoded literal backslash is not.
            esc = r'call void asm sideeffect "\0A\09", "~{memory}"()'
            self.assertEqual(K.parse_one_insn(esc, triple)["site"]["kind"], "emptyMemoryClobber")
            lit = r'call void asm sideeffect "\\0A", "~{memory}"()'
            self.assertEqual(K.parse_one_insn(lit, triple)["site"]["kind"], "unknown")
            # Flag and clobber requirements are retained for escaped blanks.
            self.assertEqual(K.parse_one_insn(
                r'call void asm "\0A\09", "~{memory}"()', triple)["site"]["kind"], "unknown")
            self.assertEqual(K.parse_one_insn(
                r'call void asm sideeffect "\0A\09", ""()', triple)["site"]["kind"], "unknown")

    def test_arm(self):
        for template, expected in [
            (r".arch_extension lse\0A\09ldaddal ${2:w}, ${1:w}, $0", "armLse"),
            ("casal $1, $2, $0", "armLse"), ("staddl $1, $0", "armLse"),
            ("dmb ish", "armDmb"), ("dsb sy", "armDsb"), ("isb", "armIsb"),
            ("msr daifset, #2", "armIrqMask"), ("msr daifclr, #2", "armIrqUnmask"),
            ("msr daifclr, #1", "unknown"), (r"dsb sy\0Aisb", "unknown"),
        ]:
            with self.subTest(template=template):
                self.assertEqual(kind(template, ARM), expected)
                self.assertEqual(kind(template), "unknown")

    def test_preempt_uses_the_referenced_memory_operand(self):
        def classify(line, symbol="depth", target=X86):
            rules = K.asm_global_rules({symbol: "preempt"})
            ir = f'target triple = "{target}"\ndefine void @f() {{\n  {line}\n  ret void\n}}\n'
            fn, = K.iter_functions(ir, asm_rules=rules)
            site, = K.asm_sites(fn)
            return site["kind"]

        for mnemonic, expected in [("incq", "preemptInc"), ("decl", "preemptDec"),
                                   ("addl $1,", "preemptAdd"), ("subq $1,", "preemptSub")]:
            line = (f'call void asm "{mnemonic} %gs:$0", "=*m,*m"'
                    '(ptr elementtype(i64) @depth, ptr elementtype(i64) @depth)')
            self.assertEqual(classify(line), expected)
            unrelated = line.replace("@depth", "@other_count", 1)
            self.assertEqual(classify(unrelated), "unknown")
        for op in ("xadd", "cmpxchg", "and", "or"):
            line = (f'%v = call i64 asm "{op}q $2, %gs:$1", "=r,=*m,r,*m"'
                    '(ptr @depth, i64 1, ptr @depth)')
            self.assertEqual(classify(line), "preempt" + op.capitalize())
        read = '%r = call i64 asm "movq %gs:$1, $0", "=r,*m"(ptr @depth)'
        self.assertEqual(classify(read), "preemptRead")

        self.assertEqual(K.parse_one_insn(read, X86)["site"]["kind"], "unknown")
        self.assertEqual(classify(read, target=ARM), "unknown")
        self.assertEqual(classify(read.replace("asm ", "asm inteldialect ")), "unknown")
        self.assertEqual(classify(read.replace("@depth", "%depth")), "unknown")
        self.assertEqual(classify(read.replace("@depth", "@depth2")), "unknown")
        self.assertEqual(classify(read.replace("@depth", '@"a,b"'), '"a,b"'), "preemptRead")
        self.assertEqual(classify(read.replace("*m", "r")), "unknown")
        self.assertEqual(classify(read.replace("$1", "$0")), "unknown")

    def test_invalid_bindings(self):
        for table in (None, {}, [], {"@n": "preempt"}, {"n": "x86Cli"}, {"n": ["preempt"]}):
            with self.subTest(table=table), self.assertRaises(ValueError):
                K.asm_global_rules(table)

    def test_quoted_metadata_and_nested_operands(self):
        text = r'callbr \22 #42, !dbg !7\22'
        args = ['ptr elementtype(i32) getelementptr (i32, ptr @p, i32 3)',
                'ptr @"comma,name"', 'i32 noundef 9']
        line = (f'call void asm sideeffect alignstack inteldialect unwind "{text}", '
                f'"*m,r,r,~{{cc}},~{{memory}}"({", ".join(args)}) #9, !dbg !11')
        ins = K.parse_one_insn(line, X86)
        site = ins["site"]
        self.assertTrue(ins["sideeffect"])
        self.assertEqual(site["flags"], ["sideeffect", "alignstack", "inteldialect", "unwind"])
        self.assertEqual(site["clobbers"], ["cc", "memory"])
        self.assertEqual(site["operands"], args)
        self.assertEqual(ins["args"][-1], "9")
        self.assertEqual(site["text"], text)
        self.assertEqual(site["kind"], "unknown")
        self.assertEqual(len(K.parse_fn_body([line, "ret void"], X86)[0][1]), 2)

    def test_hash_inputs(self):
        def canonical(line, triple=X86):
            return K.canon_fn({"blocks": K.parse_fn_body([line], triple)})

        base = 'call void asm sideeffect "cli", "r,~{memory}"(i32 2)'
        cases = [base, base.replace("cli", "sti"), base.replace("memory", "cc"),
                 base.replace("i32 2", "i32 3"), base.replace("sideeffect ", "")]
        self.assertEqual(len({canonical(line) for line in cases}), len(cases))
        self.assertNotEqual(canonical(base), canonical(base, ARM))
        self.assertEqual(canonical(base), canonical(base + " #7, !dbg !123"))

    def test_outputs(self):
        ir = r'''target triple = "x86_64-linux-gnu"
@__preempt_count = external global i64
define void @sample(ptr %p, i64 %v) {
entry:
  %pair = tail call { i8, i64 } asm sideeffect "lock cmpxchgq $3, $1", "={@ccz},=*m,={ax},r,*m,2,~{memory}"(ptr elementtype(i64) %p, i64 %v, ptr elementtype(i64) %p, i64 0)
  call void asm sideeffect "incq %gs:$0", "=*m,*m"(ptr elementtype(i64) @__preempt_count, ptr elementtype(i64) @__preempt_count)
  callbr void asm sideeffect "jmp ${0:l}\0A", "!i,!i,~{memory}"() #1
          to label %fall [label %jump, label %extra]
fall:
  ret void
jump:
  ret void
extra:
  ret void
}
'''
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            entry = {"file": "sample.c"}
            (work / "compile_commands.json").write_text(json.dumps([entry]))
            Path(K.ll_path(work, entry)).write_text(ir)
            report, sites, lean = work / "report.json", work / "sites.jsonl", work / "Sample.lean"
            subprocess.run([sys.executable, K.__file__, "--ir-only", "--build-dir", work, "--work-dir", work,
                            "--pack", Path(__file__).with_name("preempt.toml"),
                            "--json", report, "--asm-jsonl", sites, "--emit-lean", lean], check=True)
            data = json.loads(report.read_text())
            self.assertEqual(data["inline_asm_calls"], 3)
            self.assertEqual(data["asm_kinds"], {"x86LockCmpxchg": 1, "preemptInc": 1, "unknown": 1})
            rows = [json.loads(line) for line in sites.read_text().splitlines()]
            self.assertEqual([(r["function"], r["block"], r["index"]) for r in rows],
                             [("sample", "entry", i) for i in range(3)])
            self.assertEqual(rows[0]["signature"], "{ i8, i64 }")
            self.assertEqual(rows[0]["result"], "%pair")
            self.assertEqual(rows[2]["successors"], ["%fall", "%jump", "%extra"])
            self.assertTrue(rows[2]["callbr"])
            self.assertEqual(rows[2]["kind"], "unknown")
            self.assertIn("Term.callbr", lean.read_text())
            with lean.open("a") as out:
                out.write("""
open Extracted Klean.Llvm
#guard asmSites_sample.map (·.kind) == [.x86LockCmpxchg, .preemptInc, .unknown]
#guard match fn_sample.blocks with
  | {body := [{body := .call c, ..}, _], ..} :: _ =>
    c.ret == some (.agg [.i 8, .i 64]) &&
    c.args == [.reg "p", .reg "v", .reg "p", .int 64 0]
  | _ => false
""")
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)


if __name__ == "__main__":
    unittest.main()
