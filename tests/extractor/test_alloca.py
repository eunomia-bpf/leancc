"""`alloca` must carry its element type and count, not one guessed element."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


def module(body, types=""):
    return next(K.iter_functions(f"""
{types}
define ptr @f() {{
entry:
{body}
  ret ptr %p
}}
"""))


class AllocaTypeTest(unittest.TestCase):
    def test_count_is_emitted(self):
        # `alloca i32, i64 0` and `alloca i8, i64 64` differ in storage.
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 64 0))",
                      emit("%p = alloca i32, i64 0"))
        self.assertIn("Instr.alloca (Ty.i 8) (some (Val.int 64 64))",
                      emit("%p = alloca i8, i64 64"))
        self.assertIn("Instr.alloca (Ty.i 64) (some (Val.reg \"n\"))",
                      emit("%p = alloca i64, i64 %n"))
        # A bare `alloca` keeps the single-element default.
        self.assertIn("Instr.alloca (Ty.i 64) none", emit("%p = alloca i64"))

    def test_array_and_aggregate_types(self):
        self.assertIn("Instr.alloca (Ty.arr 64 (Ty.i 8)) none",
                      emit("%p = alloca [64 x i8], align 8"))
        self.assertIn("Instr.alloca (Ty.agg [(Ty.i 64), (Ty.i 8)]) none",
                      emit("%p = alloca { i64, i8 }"))
        self.assertIn("Instr.alloca (Ty.arr 3 (Ty.arr 2 (Ty.i 32))) (some (Val.int 64 1))",
                      emit("%p = alloca [3 x [2 x i32]], i64 1"))

    def test_named_types_resolve_through_the_module(self):
        fn = module("  %p = alloca %struct.rec, i64 2",
                    "%struct.rec = type { i64, [3 x i8] }\n"
                    "%struct.alias = type %struct.rec")
        self.assertIn("Instr.alloca (Ty.agg [(Ty.i 64), (Ty.arr 3 (Ty.i 8))]) "
                      "(some (Val.int 64 2))",
                      K.emit_insn(fn["blocks"][0][1][0]))
        alias = module("  %p = alloca %struct.alias, i64 2",
                       "%struct.rec = type { i64, [3 x i8] }\n"
                       "%struct.alias = type %struct.rec")
        self.assertIn("Instr.alloca (Ty.agg [(Ty.i 64), (Ty.arr 3 (Ty.i 8))])",
                      K.emit_insn(alias["blocks"][0][1][0]))

    def test_nested_record_stride_follows_the_module_layout(self):
        types = ("%inner = type { i64 }\n"
                 "%outer = type { i8, %inner }")

        def emitted(layout, ty="%outer"):
            fn = module(f"  %p = alloca {ty}", f"{layout}\n{types}")
            return K.emit_insn(fn["blocks"][0][1][0]), K.canon_insn(fn["blocks"][0][1][0])

        wide = 'target datalayout = "e-p:64:64-i64:64"'
        narrow = 'target datalayout = "e-p:64:64-i64:32"'
        for ty in ("%outer", "[2 x %outer]"):
            with self.subTest(ty=ty):
                kept, dropped = emitted(wide, ty), emitted(narrow, ty)
                self.assertIn("Instr.alloca", kept[0])
                self.assertIn("Instr.extram", dropped[0])
                self.assertNotIn("Instr.alloca", dropped[0])
                self.assertNotEqual(kept[1], dropped[1])
        # No layout, or one that cannot be read, is no evidence of a stride.
        for layout in ("", 'target datalayout = "e-pbad"'):
            with self.subTest(layout=layout):
                self.assertIn("Instr.extram", emitted(layout)[0])
        # LLVM's default aligns i64 to 32 bits, but a lone one has stride 8.
        self.assertIn("Instr.alloca", emitted(narrow, "%inner")[0])

    def test_directive_whitespace_does_not_hide_the_layout(self):
        def emitted(layout, ty="ptr"):
            fn = module(f"  %p = alloca {ty}", layout)
            ins = fn["blocks"][0][1][0]
            return K.emit_insn(ins), K.canon_insn(ins)

        spec = '"e-p:32:32"'
        narrow = emitted(f"target datalayout = {spec}")
        self.assertIn("Instr.extram", narrow[0])
        for layout in (f"  target datalayout = {spec}",
                       f"\ttarget  datalayout={spec}",
                       f"target\ndatalayout\n  =\n{spec}",
                       f"target ; gap\n datalayout = {spec}",
                       f'source_filename = "x" target datalayout = {spec}'):
            with self.subTest(layout=layout):
                self.assertEqual(emitted(layout), narrow)
        wide = '  target datalayout = "e-p:64:64"'
        self.assertIn("Instr.alloca", emitted(wide)[0])
        # Commented-out or quoted text declares nothing.
        for layout in (f"; target datalayout = {spec}",
                       f"source_filename = \"target datalayout = 'e-p:32:32'\""):
            with self.subTest(layout=layout):
                self.assertIn("Instr.alloca", emitted(layout)[0])
        # A declared layout that cannot be read gives no stride evidence.
        for layout in ('target datalayout = "e-pbad"',
                       '  target datalayout = "e\\2Dp:32:32"',
                       "target datalayout"):
            for ty in ("ptr", "i32", "[2 x ptr]"):
                with self.subTest(layout=layout, ty=ty):
                    self.assertIn("Instr.extram", emitted(layout, ty)[0])
            self.assertIn("Instr.alloca", emitted(layout, "[64 x i8]")[0])

    def test_unresolvable_types_have_no_result(self):
        # Opaque or forward-declared named types, vectors and floats must not
        # silently become a one-element `Ty.ptr` allocation.
        for line in ("%p = alloca %struct.missing",
                     "%p = alloca %struct.rec",
                     "%p = alloca <4 x i32>",
                     "%p = alloca float"):
            with self.subTest(line=line):
                self.assertIn("Instr.extram", emit(line))
                self.assertNotIn("Instr.alloca", emit(line))

    def test_canonical_form_binds_operands(self):
        def canon(body, params="i64 %a, i64 %b"):
            fn, = K.parse_ll(f"define i64 @f({params}) {{\nentry:\n{body}\n}}\n")
            return K.canon_fn(fn)
        locals_ = "  %x = add i64 %a, 1\n  %y = add i64 %b, 1\n  ret i64 "
        for before, after in (
                (canon("  ret i64 %a"), canon("  ret i64 %b")),
                (canon(locals_ + "%x"), canon(locals_ + "%y")),
                (canon("  %p = alloca i8, i64 %a\n  ret i64 0"),
                 canon("  %p = alloca i8, i64 %b\n  ret i64 0")),
                (canon("  ret i64 %a"), canon("  ret i64 %a", "i64 %b, i64 %a")),
                (canon("  ret i64 %0", "i64 %0, i64 %1"),
                 canon("  ret i64 %1", "i64 %0, i64 %1"))):
            self.assertNotEqual(before, after)
        self.assertEqual(canon(locals_ + "%x"), canon(locals_ + "%x"))

    def test_canonical_form_keeps_type_and_count(self):
        def canon(line):
            return K.canon_insn(K.parse_one_insn(line))
        self.assertNotEqual(canon("%p = alloca i32, i64 0"),
                            canon("%p = alloca i8, i64 64"))
        self.assertNotEqual(canon("%p = alloca i64, i64 1"),
                            canon("%p = alloca i64, i64 2"))
        self.assertNotEqual(canon("%p = alloca [64 x i8]"),
                            canon("%p = alloca i8, i64 64"))
        self.assertEqual(canon("%p = alloca i64, i64 2, align 8"),
                         canon("%p = alloca i64, i64 2, align 8"))


if __name__ == "__main__":
    unittest.main()
