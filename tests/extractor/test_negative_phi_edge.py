"""Negative soundness tests for `phi` predecessor edges: the emitted
`Instr.phi` must keep exactly the incoming list written in the source,
with each predecessor label spelled as `%label`. A label written
without `%`, an entry carrying a third field, an entry with no
predecessor, and an empty incoming list all degrade to `extram`
instead of a phi whose replay would read the wrong edge or guess one.
Each rejection is paired with the untampered phi emission. The
duplicate-entry case is not rejected at parse level (it parses as a
phi); the Lean replay pins first-match there instead."""

from io import StringIO
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def parse(body):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"define i32 @f(i32 %x) {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def phi_line(body):
    return [line for line in emit(parse(body)).splitlines() if "Instr.phi" in line
            or 'Instr.extram "other"' in line][0]


class NegativePhiEdge(unittest.TestCase):
    def test_untampered_phi_keeps_both_edges(self):
        # Both incoming entries survive, in source order, with their
        # `%`-spelled labels.
        line = phi_line("  %p = phi i32 [ 1, %entry ], [ %x, %loop ]\n  ret i32 %p")
        self.assertIn('Instr.phi (Ty.i 32) [((Val.int 64 (1)), "entry"), '
                      '((Val.reg "x"), "loop")]', line)

    def test_label_without_percent_is_extram(self):
        # A predecessor written without `%` is not a label reference:
        # degrading to `extram` keeps the replay from reading an edge
        # that was never spelled.
        self.assertIn('Instr.extram "other"', phi_line(
            "  %p = phi i32 [ 1, entry ]\n  ret i32 %p"))

    def test_entry_with_third_field_is_extram(self):
        # An incoming entry is exactly a value and a predecessor; a
        # third field has no meaning and must not be silently dropped.
        self.assertIn('Instr.extram "other"', phi_line(
            "  %p = phi i32 [ 1, %entry, %x ]\n  ret i32 %p"))

    def test_entry_without_predecessor_is_extram(self):
        # A bare value with no predecessor names no edge at all.
        self.assertIn('Instr.extram "other"', phi_line(
            "  %p = phi i32 [ %entry ]\n  ret i32 %p"))

    def test_empty_incoming_is_extram(self):
        # No incoming entry means no edge can ever be read.
        self.assertIn('Instr.extram "other"', phi_line(
            "  %p = phi i32 []\n  ret i32 %p"))

    def test_duplicate_entry_parses_and_keeps_both(self):
        # A duplicate predecessor label is well-formed text, so it
        # parses as a phi carrying both entries; the replay's
        # first-match rule (tests/llvm/NegativePhiEdge.lean) is what
        # makes the duplicate harmless, not the parser.
        line = phi_line("  %p = phi i32 [ 9, %entry ], [ 3, %entry ]\n  ret i32 %p")
        self.assertIn('Instr.phi (Ty.i 32) [((Val.int 64 (9)), "entry"), '
                      '((Val.int 64 (3)), "entry")]', line)


if __name__ == "__main__":
    unittest.main()
