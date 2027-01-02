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

    def test_count_keeps_its_declared_width(self):
        for count, want in (("i8 -1", "(some (Val.int 8 (-1))) 8"),
                            ("i8 255", "(some (Val.int 8 255)) 8"),
                            ("i32 4", "(some (Val.int 32 4)) 32"),
                            ("i64 -1", "(some (Val.int 64 (-1)))"),
                            ("i8 %n", '(some (Val.reg "n")) 8'),
                            ("i128 %n", '(some (Val.reg "n")) 128')):
            with self.subTest(count):
                self.assertIn(f"Instr.alloca (Ty.i 8) {want}",
                              emit(f"%p = alloca i8, {count}"))
        # A count type that is not an integer has no modelled width.
        self.assertNotIn("Instr.alloca", emit("%p = alloca i8, <2 x i8> %n"))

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

    def test_comma_led_operands_join_the_alloca(self):
        # A newline before the first comma does not end the instruction:
        # the split spelling must parse, emit and canonicalize exactly
        # like the single-line spelling.
        split = module("  %p = alloca i8\n  , i64 2, align 8")
        single = module("  %p = alloca i8, i64 2, align 8")
        self.assertEqual(K.canon_fn(split), K.canon_fn(single))
        self.assertEqual(K.emit_insn(split["blocks"][0][1][0]),
                         K.emit_insn(single["blocks"][0][1][0]))
        ins = split["blocks"][0][1][0]
        self.assertEqual((ins["ty"], ins["count"], ins["align"]), ("i8", "2", 8))
        self.assertEqual(len(split["blocks"][0][1]), 2)  # alloca + ret only
        self.assertNotIn("Instr.extram", K.emit_insn(ins))

    def test_split_count_keeps_its_distinction(self):
        def canon(body):
            return K.canon_fn(module(body))
        self.assertNotEqual(canon("  %p = alloca i8\n  , i64 2"),
                            canon("  %p = alloca i8\n  , i64 3"))

    def test_split_addrspace_is_one_refused_allocation(self):
        # Splitting before `, addrspace(1)` must refuse the whole
        # allocation, not emit an ordinary one plus a synthetic instruction.
        fn = module("  %p = alloca i8\n  , addrspace(1)")
        insns = fn["blocks"][0][1]
        self.assertEqual(len(insns), 2)  # alloca + ret only
        self.assertEqual(insns[0].get("unsupported_alloca_form"), "addrspace(1)")
        self.assertIn('Instr.extram "unsupported alloca form"',
                      K.emit_insn(insns[0]))
        self.assertNotIn("Instr.alloca", K.emit_insn(insns[0]))

    def test_module_allocation_space_gates_ordinary_alloca(self):
        # The module's `A` component decides where an omitted operand
        # allocates. Under `A0` omitted and explicit zero agree; under
        # `A1` every allocation needs target semantics, including an
        # explicit zero that does not match the module's space.
        def parsed(layout, body):
            fn = module(body, f'target datalayout = "{layout}"')
            ins = fn["blocks"][0][1][0]
            return K.canon_insn(ins), K.emit_insn(ins), ins

        forms = ("  %p = alloca i8",
                 "  %p = alloca i8, addrspace(0)",
                 "  %p = alloca i8, i64 1, addrspace(0)")
        for body in forms:
            with self.subTest(layout="A0", body=body):
                canon, emitted, ins = parsed("e-p:64:64-p1:64:64-A0", body)
                self.assertIn("Instr.alloca (Ty.i 8)", emitted)
                self.assertNotIn("unsupported_alloca_form", ins)
        self.assertEqual(parsed(*("e-p:64:64-p1:64:64-A0", forms[0]))[:2],
                         parsed(*("e-p:64:64-p1:64:64-A0", forms[1]))[:2])
        under_a1 = parsed("e-p:64:64-p1:64:64-A1", forms[0])
        for body in forms:
            with self.subTest(layout="A1", body=body):
                canon, emitted, ins = parsed("e-p:64:64-p1:64:64-A1", body)
                self.assertEqual(ins.get("unsupported_alloca_form"),
                                 "allocation space 1")
                self.assertIn("Instr.extram", emitted)
                self.assertNotIn("Instr.alloca", emitted)
                self.assertNotEqual(canon, parsed(*("e-p:64:64-p1:64:64-A0", body))[0])
        with self.subTest("A1 splits the two zero spellings too"):
            self.assertIn("allocation space 1", under_a1[0])
            self.assertIn("allocation space 1",
                          parsed("e-p:64:64-p1:64:64-A1", forms[1])[0])
        # An unreadable layout hides the allocation space too; an i8 element
        # still needs no stride evidence.
        canon, emitted, ins = parsed("e-pbad-A1", forms[0])
        self.assertIn("Instr.extram", emitted)
        self.assertNotIn("Instr.alloca", emitted)
        canon, emitted, ins = parsed("e-p:64:64-A", forms[0])
        self.assertIn("Instr.alloca (Ty.i 8)", emitted)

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
