import Solver.Llvm.Semantics

/-! Negative soundness tests for `freeze` and `switch` edges the other
negative suites do not pin: `freeze` always produces a word, so a
poison or `undef` source must never bind poison even when the choice
witness itself is masked at a small width; a `switch` selector is read
at width 64 through `evalVal`, so a poison or unbound selector has no
successor even when a case value could match it, while an `undef`
selector reads as word 0 and takes a zero case (not the default); and a
selector that is a register bound to a word still dispatches by value.
Each rejection is paired with the untampered selector or source, which
dispatches or binds normally. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- `freeze` of a poison source picks the choice witness, masked to the
-- frozen width: choice 1 at width 8 binds word 1, never poison.
#guard (match applyInstr { empty with choices := fun _ => 1 } (some "v")
    (.freeze (.i 8) .poison) with
  | some st => st.get "v" == some (.word 1) | none => false)
-- The same freeze with the default choice 0 binds word 0, not poison.
#guard (match applyInstr empty (some "v") (.freeze (.i 8) .poison) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- `freeze` of `undef` under a choice that overflows the width binds the
-- masked witness (choice 511 at width 8 gives 255), never poison.
#guard (match applyInstr { empty with choices := fun _ => 511 } (some "v")
    (.freeze (.i 8) .undef) with
  | some st => st.get "v" == some (.word 255) | none => false)
-- `freeze` of a concrete word keeps it regardless of the choice: a
-- nonzero choice does not replace a definite value.
#guard (match applyInstr { empty with choices := fun _ => 9 } (some "v")
    (.freeze (.i 8) (.int 8 3)) with
  | some st => st.get "v" == some (.word 3) | none => false)
-- A `freeze` of an unbound register rejects outright: the choice
-- witness is only for poison and `undef`, not for a missing operand.
#guard (applyInstr empty (some "v") (.freeze (.i 8) (.reg "missing"))).isNone
-- A `freeze` of a register bound to poison takes the choice witness,
-- like a literal poison, and never binds poison.
private def poisonReg : Rt := { empty with choices := fun _ => 300, regs := [("p", .poison)] }

#guard (match applyInstr poisonReg (some "v") (.freeze (.i 8) (.reg "p")) with
  | some st => st.get "v" == some (.word 44) | none => false)
-- A `freeze` of a register bound to a word keeps that word.
private def wordReg : Rt := { empty with regs := [("p", .word 17)] }

#guard (match applyInstr wordReg (some "v")
    (.freeze (.i 8) (.reg "p")) with
  | some st => st.get "v" == some (.word 17) | none => false)

-- A poison `switch` selector has no successor even when a case value
-- would match its zero witness: poison is not word 0.
#guard (finish empty (.i 32) (.switch .poison "d" [⟨0, "zero"⟩])).isNone
-- A selector bound to poison in a register rejects the same way.
private def poisonSel : Rt := { empty with regs := [("s", .poison)] }

#guard (finish poisonSel (.i 32)
  (.switch (.reg "s") "d" [⟨1, "one"⟩])).isNone
-- An unbound selector rejects even with a default present: the default
-- is a fallthrough for a word that matches no case, not for a missing
-- selector.
#guard (finish empty (.i 32) (.switch (.reg "missing") "d" [⟨1, "one"⟩])).isNone
-- An `undef` selector reads as word 0, so a zero case wins over the
-- default instead of falling through.
#guard (match finish empty (.i 32) (.switch .undef "d" [⟨0, "zero"⟩, ⟨1, "one"⟩]) with
  | some (.jump "zero") => true | _ => false)
-- An `undef` selector with no zero case still falls through to the
-- default, as word 0.
#guard (match finish empty (.i 32) (.switch .undef "d" [⟨1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)
-- A selector register bound to a word dispatches by value.
private def wordSel : Rt := { empty with regs := [("s", .word 2)] }

#guard (match finish wordSel (.i 32)
    (.switch (.reg "s") "d" [⟨1, "one"⟩, ⟨2, "two"⟩]) with
  | some (.jump "two") => true | _ => false)
-- A selector wider than the case list masks to 64 bits before matching.
#guard (match finish empty (.i 32) (.switch (.int 64 (2 ^ 64 + 2)) "d" [⟨2, "two"⟩]) with
  | some (.jump "two") => true | _ => false)
