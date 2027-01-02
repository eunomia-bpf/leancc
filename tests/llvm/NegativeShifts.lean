import Solver.Llvm.Semantics

/-! Negative soundness tests for shifts and the `disjoint` `or` flag, the
flagged operations the main negative suites do not pin at their boundaries:
a shift amount at or above the width defers to poison, `disjoint` `or` of
overlapping operands defers to poison, and `nsw`/`nuw` shifts that lose a
significant bit defer to poison. Poison in a branch condition is
immediate UB (`none`) when the branch is reached, distinct from running
out of fuel. Each rejection is paired with the untampered in-width case. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A shift by the width itself defers to poison, in all three directions.
example : evalBinary .shl {} 8 (.word 1) (.word 8) = some .poison := by decide
example : evalBinary .lshr {} 8 (.word 1) (.word 8) = some .poison := by decide
example : evalBinary .ashr {} 8 (.word 1) (.word 8) = some .poison := by decide
-- A shift by more than the width defers to poison as well, not modulo 8.
example : evalBinary .shl {} 8 (.word 1) (.word 9) = some .poison := by decide
example : evalBinary .lshr {} 8 (.word 3) (.word 16) = some .poison := by decide
example : evalBinary .ashr {} 8 (.word 255) (.word 255) = some .poison := by decide
-- Width 0 has no in-width amount at all.
example : evalBinary .shl {} 0 (.word 0) (.word 0) = some .poison := by decide
-- The largest in-width shift still computes.
example : evalBinary .shl {} 8 (.word 1) (.word 7) = some (.word 128) := by decide
example : evalBinary .lshr {} 8 (.word 128) (.word 7) = some (.word 1) := by decide
example : evalBinary .ashr {} 8 (.word 255) (.word 7) = some (.word 255) := by decide
-- A shift amount read from an unbound register rejects, not default 0.
#guard (applyInstr empty (some "r") (.binop .shl {} 8 (.int 8 1) (.reg "missing"))).isNone
#guard (applyInstr empty (some "r") (.binop .lshr {} 8 (.int 8 1) (.reg "missing"))).isNone
-- The same shift through `applyInstr` binds poison, while the in-width one binds a word.
#guard (match applyInstr empty (some "r") (.binop .ashr {} 8 (.int 8 255) (.int 8 8)) with
  | some st => st.get "r" == some .poison | none => false)
#guard (match applyInstr empty (some "r") (.binop .ashr {} 8 (.int 8 255) (.int 8 7)) with
  | some st => st.get "r" == some (.word 255) | none => false)

-- `disjoint` `or` of overlapping operands defers to poison; the same
-- operands without the flag, and disjoint operands with it, give a word.
example : evalBinary .or { disjoint := true } 8 (.word 1) (.word 1) = some .poison := by decide
example : evalBinary .or { disjoint := true } 8 (.word 1) (.word 2) = some (.word 3) := by decide
example : evalBinary .or {} 8 (.word 1) (.word 1) = some (.word 1) := by decide
example : evalBinary .or { disjoint := true } 8 .poison (.word 1) = some .poison := by decide
#guard (match applyInstr empty (some "r") (.binop .or { disjoint := true } 8 (.int 8 3) (.int 8 1)) with
  | some st => st.get "r" == some .poison | none => false)
#guard (match applyInstr empty (some "r") (.binop .or { disjoint := true } 8 (.int 8 1) (.int 8 2)) with
  | some st => st.get "r" == some (.word 3) | none => false)

-- A `nsw` shift that loses a significant bit defers to poison, and a
-- `nuw` shift that wraps defers to poison; the in-range shifts compute.
example : evalBinary .shl { nsw := true } 8 (.word 64) (.word 1) = some .poison := by decide
example : evalBinary .shl { nuw := true } 8 (.word 128) (.word 1) = some .poison := by decide
example : evalBinary .shl { nsw := true } 8 (.word 32) (.word 1) = some (.word 64) := by decide
example : evalBinary .shl { nuw := true } 8 (.word 64) (.word 1) = some (.word 128) := by decide
example : evalBinary .ashr { exact := true } 8 (.word 3) (.word 1) = some .poison := by decide
example : evalBinary .lshr { exact := true } 8 (.word 4) (.word 1) = some (.word 2) := by decide

-- The shift result is consumed by the branch condition: an over-width
-- shift binds poison, the `icmp` propagates it, and the `cbr` on poison
-- fails immediately instead of exhausting fuel. Only the shift amount
-- differs from the in-width case, which branches on a concrete word and
-- returns it. Replacing the over-width shift by an ordinary concrete
-- word would make the first case return that word, so it is pinned.
private def shiftBranch (amount : Nat) : Fn :=
  { name := "shiftBranch", params := [], ret := .i 8, blocks := [
      ⟨"entry", [⟨some "n", .binop .shl {} 8 (.int 8 1) (.int 8 amount)⟩,
                 ⟨some "c", .icmp .ult 8 (.reg "n") (.int 8 2)⟩],
       .cbr (.reg "c") "small" "big"⟩,
      ⟨"small", [], .ret (some (.reg "n"))⟩,
      ⟨"big", [], .ret (some (.int 8 99))⟩] }
example : runEntry (shiftBranch 8) 10 [] = none := by decide
example : runEntry (shiftBranch 1) 10 [] = some 99 := by decide
