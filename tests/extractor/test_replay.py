"""Compilation database replay and snapshot selection."""

import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
sys.path.insert(0, str(ROOT / "solver" / "isa"))
import extract as K


class Replay(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root / "source dir"
        self.src.mkdir()
        self.work = self.root / "ir"
        self.db = self.root / "compile_commands.json"
        self.report = self.root / "report.json"
        self.entry = dict(file="input file.c", directory=self.src.name,
                          arguments=["clang", "-c", "input file.c"])
        self.ll = Path(K.ll_path(self.work, self.entry))

    def extract(self, *options, ok=True, entries=None):
        self.db.write_text(json.dumps(entries if entries is not None else [self.entry]))
        proc = subprocess.run([sys.executable, K.__file__, "--build-dir", ".", "--work-dir",
                               self.work.name, "--jobs", "2", *options], cwd=self.root,
                              capture_output=True, text=True)
        self.assertEqual(proc.returncode == 0, ok, proc.stderr or proc.stdout)
        return proc.stderr

    @unittest.skipUnless(shutil.which("clang"), "requires clang")
    def test_refresh_and_output_isolation(self):
        source = self.src / self.entry["file"]
        source.write_text("int f(void) { return 1; }")
        protected = ["x.o", "x.d", "x.json", "wp.d", "input file.s"]
        for name in protected:
            (self.src / name).write_text("keep")
        self.entry["arguments"] += ["-Wp,-MMD,wp.d", "-MMD", "-MF", "x.d",
                                    "-MTfoo", "-MQ", "bar", "-MJx.json", "-o", "x.o"]
        self.extract("--emit-only")
        self.assertIn("ret i32 1", self.ll.read_text())
        source.write_text("int f(void) { return 2; }")
        self.entry["command"] = shlex.join(self.entry.pop("arguments")[:3])
        self.extract("--json", self.report, entries=[self.entry, {"file": "other.S"}])
        self.assertIn("ret i32 2", self.ll.read_text())
        data = json.loads(self.report.read_text())
        self.assertEqual((data["config_sources"], data["tus_parsed"], data["functions_total"]),
                         (2, 1, 1))
        self.entry["command"] = "clang -ox.o -save-temps -- 'input file.c'"
        self.extract("--emit-only")
        for name in protected:
            self.assertEqual((self.src / name).read_text(), "keep")
        self.assertEqual(set(self.src.iterdir()), {source, *(self.src / n for n in protected)})

    @unittest.skipUnless(shutil.which("clang") and shutil.which("ccache"), "requires clang + ccache")
    def test_cache_dependencies(self):
        (self.src / self.entry["file"]).write_text(
            '#include "outer.h"\nint f(void) { return N + OFFSET; }')
        (self.src / "outer.h").write_text(
            '#if __has_include("new.h")\n#include "new.h"\n#else\n#include "inner.h"\n#endif\n')
        header = self.src / "inner.h"
        header.write_text("#define N 1\n")
        old = header.stat()
        args = self.entry["arguments"]
        args += ["--target=x86_64-linux-gnu", "-DOFFSET=1"]
        opts = ("--ccache-dir", "local-cache", "--emit-only")
        self.extract(*opts)
        first = self.ll.read_bytes()
        self.assertIn(b"ret i32 2", first)
        self.ll.write_text("stale")
        self.extract(*opts)
        self.assertEqual(self.ll.read_bytes(), first)
        header.write_text("#define N 2\n")
        os.utime(header, ns=(old.st_atime_ns, old.st_mtime_ns))
        self.extract(*opts)
        self.assertIn("ret i32 3", self.ll.read_text())
        args[-1] = "-DOFFSET=3"
        self.extract(*opts)
        self.assertIn("ret i32 5", self.ll.read_text())
        args[-2] = "--target=aarch64-linux-gnu"
        self.extract(*opts)
        self.assertIn('target triple = "aarch64-', self.ll.read_text())
        new = self.src / "new.h"
        new.write_text("#define N 9\n")
        self.extract(*opts)
        self.assertIn("ret i32 12", self.ll.read_text())
        new.unlink()
        header.unlink()
        self.extract(*opts, ok=False)
        self.assertFalse(self.ll.exists())

    def test_snapshot_requires_explicit_trust(self):
        self.entry.pop("arguments")
        self.assertIn("missing or empty", self.extract("--ir-only", ok=False))
        self.ll.touch()
        self.assertIn("missing or empty", self.extract("--ir-only", ok=False))
        self.ll.write_text("define void @f() {\n  ret void\n}\n")
        self.assertIn("missing compile command", self.extract(ok=False))
        self.extract("--ir-only", "--json", self.report)
        self.assertEqual(json.loads(self.report.read_text())["functions_total"], 1)
        self.extract("--emit-only", "--json", self.report, ok=False)
        self.extract("--ir-only", "--ccache-dir", "cache", ok=False)

    def test_failed_refresh_never_parses_old_or_partial_output(self):
        self.work.mkdir()
        for script in ["pass", "import sys; sys.exit(1)",
                       "import sys; open(sys.argv[-1], 'w').write('not IR')",
                       "import sys; open(sys.argv[-1], 'w').write('partial'); sys.exit(1)"]:
            with self.subTest(script=script):
                self.ll.write_text("define void @old() {\n  ret void\n}\n")
                compiler = self.src / "compiler.py"
                compiler.write_text(script)
                self.entry["arguments"] = [sys.executable, compiler.name]
                self.assertIn("emit failures", self.extract("--json", self.report, ok=False))
                self.assertFalse(self.report.exists())
                self.assertEqual(list(self.work.iterdir()), [])

    def test_path_collision(self):
        entries = [dict(self.entry, file=f) for f in ("a/b.c", "a_b.c")]
        self.assertIn("nonunique IR", self.extract(entries=entries, ok=False))
        self.assertEqual(list(self.work.iterdir()), [])

    def test_repeated_helpers(self):
        self.work.mkdir()
        sources = ["a@b/common.c", "a%b/common.c"]
        entries = [{"file": s} for s in sources]
        for i, entry in enumerate(entries):
            Path(K.ll_path(self.work, entry)).write_text(f'''target triple = "x86_64-linux-gnu"
@counter = internal global i32 0
define internal i32 @helper() {{
  call void asm sideeffect "{("cli", "sti")[i]}", "~{{memory}}"()
  ret i32 {i}
}}
define internal i32 @read.counter() {{
  %v = load i32, ptr @counter
  ret i32 %v
}}
''')
        lean = self.root / "Helpers.lean"
        opts = ("--ir-only", "--json", self.report, "--emit-lean", lean)
        self.extract(*opts, entries=entries)
        hashes = json.loads(self.report.read_text())["function_hashes"]
        self.assertEqual(set(hashes), {f"{n}@{s}" for s in sources for n in ("helper", "read.counter")})
        self.assertNotEqual(*(hashes["helper@" + s] for s in sources))
        self.assertEqual(*(hashes["read.counter@" + s] for s in sources))
        self.extract(*opts, entries=entries[::-1])
        self.assertEqual(json.loads(self.report.read_text())["function_hashes"], hashes)
        with lean.open("a") as out:
            for i, src in enumerate(sources):
                unit = "Extracted.Unit_" + src.encode().hex()
                kind = ("x86Cli", "x86Sti")[i]
                # A void inline-assembly call with a memory clobber is not
                # stepped over by the word evaluator: skipsVoid admits only
                # no-memory-effect intrinsics (#887, #1386), so runEntry
                # refuses the function rather than reporting success.
                out.write(f"""
#guard {unit}.fn_helper.name == "helper"
#guard Klean.Llvm.runEntry {unit}.fn_helper 4 [] == none
#guard {unit}.asmSites_helper.map (·.kind) == [.{kind}]
""")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)

    def test_symbol_escaping(self):
        self.work.mkdir()
        names = ["a-b", "a_b", "encoded_612d62", "a.b", "$name", '"a@b"', '"a%40b"']
        self.ll.write_text("".join(f"define i1 @{n}() {{\n  %v = xor i1 true, false\n"
                                   "  ret i1 %v\n}\n" for n in names))
        lean = self.root / "Symbols.lean"
        self.extract("--ir-only", "--json", self.report, "--emit-lean", lean,
                     entries=[self.entry, {"file": "skip.S"}])
        hashes = json.loads(self.report.read_text())["function_hashes"]
        self.assertEqual([(unquote(n), s) for n, s in (k.split("@", 1) for k in hashes)],
                         [(n, self.entry["file"]) for n in names])
        self.assertEqual(K.lean_symbol("a_b"), "a_b")
        with lean.open("a") as out:
            for name in names:
                out.write(f"#guard Extracted.fn_{K.lean_symbol(name)}.name == {json.dumps(name)}\n")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)

    def test_duplicate_definition(self):
        self.work.mkdir()
        self.ll.write_text("define void @f() {\n  ret void\n}\n" * 2)
        self.assertIn("duplicate function f", self.extract("--ir-only", "--json", self.report, ok=False))
        self.assertFalse(self.report.exists())

    def test_unexpanded_options(self):
        for arg in ("@compile.rsp", "-Wp,-MMD,file.d,-DVALUE=1"):
            with self.subTest(arg=arg), self.assertRaises(ValueError):
                K.ir_command(["clang", "-c", arg, "input.c"], "unit.ll")


if __name__ == "__main__":
    unittest.main()
