"""Negative soundness tests for the constant-expression operand
`ptrtoint (ptr @name to i64)`, which the constant-operand suite pins
only at the spelling level: the i64 form must lower to
`Val.globAddr`, which the Lean checker rejects under its default
symbolic binding, while a tampered width, a missing closing
parenthesis on an address-space pointer, or an arithmetic
constant expression must never lower to it. The untampered i64
spelling keeps its form next to each refusal, so a refusal is
attributable to the tampered spelling, not to the operand shape.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


class NegativeGlobAddr(unittest.TestCase):
    def test_i64_spelling_is_globaddr(self):
        # Both spellings of the i64 constant expression lower to the
        # same `Val.globAddr`: operand splitting may drop the closing
        # parenthesis, but the width is the whole claim.
        for spelling in ("ptrtoint (ptr @g to i64", "ptrtoint (ptr @g to i64)"):
            with self.subTest(spelling=spelling):
                self.assertEqual(K.lean_val(spelling), '(Val.globAddr "g")')

    def test_tampered_width_is_unsupported(self):
        # Only the i64 form is a `ptrtoint` the model can read: a
        # narrower or wider target width must not become a `globAddr`
        # that the checker would read as the i64 address.
        for spelling in ("ptrtoint (ptr @g to i32", "ptrtoint (ptr @g to i32)",
                         "ptrtoint (ptr @g to i128)"):
            with self.subTest(spelling=spelling):
                self.assertEqual(K.lean_val(spelling), K.UNSUPPORTED)

    def test_address_space_and_arithmetic_forms_are_unsupported(self):
        # An address-space pointer names a different address space,
        # and an arithmetic constant expression is not a plain
        # `ptrtoint`: neither may collapse to the flat `globAddr`.
        for spelling in ("ptrtoint (ptr addrspace(1) @g to i64",
                         "ptrtoint (ptr @g to i64), i64 8",
                         "sub (i64 ptrtoint (ptr @g to i64), i64 8)"):
            with self.subTest(spelling=spelling):
                self.assertEqual(K.lean_val(spelling), K.UNSUPPORTED)

    def test_parsed_operand_keeps_globaddr_end_to_end(self):
        # The parsed form reaches the emitter as `Val.globAddr`: the
        # refusal is not a parse-level collapse, so the Lean checker
        # itself rejects the symbolic address.
        fn = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                        "define i64 @f(i64 %x) {\nentry:\n"
                        "  %r = add i64 %x, ptrtoint (ptr @g to i64)\n"
                        "  ret i64 %r\n}\n")[0]
        self.assertEqual(fn["blocks"][0][1][0]["rhs"],
                         "ptrtoint (ptr @g to i64")
        self.assertIn('(Val.globAddr "g")', K.emit_insn(fn["blocks"][0][1][0]))


if __name__ == "__main__":
    unittest.main()
