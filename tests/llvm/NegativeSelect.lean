import Solver.Llvm.Semantics

/-! Negative soundness tests for `select` and `cbr` conditions the other
negative suites do not pin: a poison condition defers only after both
arms are read, an `undef` condition takes the zero witness (the `false`
arm), a poison or unbound *chosen* arm defers or rejects, a poison
unbound *unchosen* arm is irrelevant, and a poison or unbound `cbr`
condition produces no successor. Each rejection is paired with the
untampered condition or chosen arm, which binds or branches normally. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A poison condition with both arms bound defers to poison.
#guard (match applyInstr empty (some "v")
    (.select .poison (.i 32) (.int 32 1) (.int 32 2)) with
  | some st => st.get "v" == some .poison | none => false)
-- A poison condition with an unbound arm rejects: both arms are read
-- before the choice defers, so a missing arm is not absorbed by poison.
#guard (applyInstr empty (some "v")
  (.select .poison (.i 32) (.reg "missing") (.int 32 2))).isNone
#guard (applyInstr empty (some "v")
  (.select .poison (.i 32) (.int 32 1) (.reg "missing"))).isNone
-- An `undef` condition takes the zero witness, so the `false` arm binds.
#guard (match applyInstr empty (some "v")
    (.select .undef (.i 32) (.int 32 1) (.int 32 2)) with
  | some st => st.get "v" == some (.word 2) | none => false)
-- The same select with a true condition binds the `true` arm.
#guard (match applyInstr empty (some "v")
    (.select (.int 1 1) (.i 32) (.int 32 1) (.int 32 2)) with
  | some st => st.get "v" == some (.word 1) | none => false)

private def chosen : Rt :=
  { empty with regs := [("c", .word 1), ("a", .word 7), ("b", .word 9)] }

-- The chosen arm binds when it is a word.
#guard (match applyInstr (chosen) (some "v")
    (.select (.reg "c") (.i 32) (.reg "a") (.reg "b")) with
  | some st => st.get "v" == some (.word 7) | none => false)
-- A poison chosen arm defers to poison, not to the other arm.
#guard (match applyInstr { (chosen) with regs := [("c", .word 1), ("a", .poison), ("b", .word 9)] }
    (some "v") (.select (.reg "c") (.i 32) (.reg "a") (.reg "b")) with
  | some st => st.get "v" == some .poison | none => false)
-- An unbound chosen arm rejects instead of falling back to the other arm.
#guard (applyInstr { (chosen) with regs := [("c", .word 1), ("b", .word 9)] }
  (some "v") (.select (.reg "c") (.i 32) (.reg "a") (.reg "b"))).isNone
-- A poison unchosen arm is irrelevant: the word chosen arm still binds.
#guard (match applyInstr { (chosen) with regs := [("c", .word 1), ("a", .word 7), ("b", .poison)] }
    (some "v") (.select (.reg "c") (.i 32) (.reg "a") (.reg "b")) with
  | some st => st.get "v" == some (.word 7) | none => false)

-- A poison `cbr` condition has no successor, neither does an unbound one.
#guard (finish empty .void (.cbr .poison "a" "b")).isNone
#guard (finish empty .void (.cbr (.reg "missing") "a" "b")).isNone
-- The untampered word condition branches on its value.
#guard (match finish { empty with regs := [("c", .word 1)] } .void
    (.cbr (.reg "c") "a" "b") with | some (.jump "a") => true | _ => false)
#guard (match finish { empty with regs := [("c", .word 0)] } .void
    (.cbr (.reg "c") "a" "b") with | some (.jump "b") => true | _ => false)
-- An `undef` condition takes the zero witness and takes the `false` edge.
#guard (match finish empty .void (.cbr .undef "a" "b") with
  | some (.jump "b") => true | _ => false)
