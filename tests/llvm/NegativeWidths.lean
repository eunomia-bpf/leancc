import Solver.Llvm.Semantics

/-! Negative soundness tests for width-`0` fallbacks, source-width masking
and literal packed pointers that the main negative suites do not pin: an
`icmp` or `binop` at width `0` is read at width 32 (signedness and `nuw`
included), an `.int` operand is masked to the target width regardless of
its written width, a literal packed pointer is resolved through its block
and offset (not as a flat offset), a poison or unbound `gep` index defers
to poison or rejects, and a `phi` whose incoming value is unbound rejects.
Each rejection is a kernel computation paired with the untampered case. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A width-`0` `icmp` is read at width 32: `2 ^ 31` is the unsigned
-- maximum neighbour of 1 but the signed value `-(2 ^ 31)`, so the two
-- predicates split exactly as they do at width 32.
#guard (match applyInstr empty (some "c") (.icmp .ult 0 (.int 32 (2 ^ 31)) (.int 32 1)) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .slt 0 (.int 32 (2 ^ 31)) (.int 32 1)) with
  | some st => st.get "c" == some (.word 1) | none => false)
-- At width `0` the operands are not first masked to zero: 255 and 1 stay
-- distinct, so `ne` fires where a 0-bit reading would report equality.
#guard (match applyInstr empty (some "c") (.icmp .ne 0 (.int 32 255) (.int 32 1)) with
  | some st => st.get "c" == some (.word 1) | none => false)

-- A width-`0` `binop` is likewise evaluated at width 32: a `nuw` addition
-- wrapping the 32-bit range defers to poison, not to the 0-bit word 0.
#guard (match applyInstr empty (some "v")
    (.binop .add { nuw := true } 0 (.int 32 (2 ^ 32 - 1)) (.int 32 1)) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v")
    (.binop .add {} 0 (.int 32 (2 ^ 32 - 1)) (.int 32 1)) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- The flag-free wrap above is the width-32 result; a 0-bit reading would
-- also give word 0, so the pair is only sound together with the `nuw` case.

-- An `.int` operand is masked to the target width, not its written width:
-- 300 reads as 44 in an 8-bit operation, and a written width of `0` does
-- not shrink it either.
#guard (match applyInstr empty (some "v") (.binop .add {} 8 (.int 0 300) (.int 8 1)) with
  | some st => st.get "v" == some (.word 45) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq 8 (.int 0 300) (.int 8 44)) with
  | some st => st.get "c" == some (.word 1) | none => false)
-- The same masking governs extensions: a source width of `0` masks the
-- value to zero before widening, at any written operand width.
#guard (match applyInstr empty (some "v") (.zext 0 32 (.int 32 5) false) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.zext 32 64 (.int 32 5) false) with
  | some st => st.get "v" == some (.word 5) | none => false)

-- A packed pointer bound in a register names block 1, offset 0, not a
-- flat address: a fresh block is uninitialised, so the load rejects,
-- and a store one byte past its 4-byte extent rejects as well.
private def inBlock (regs : List (String × Scalar)) : Rt :=
  { mem := (Mem.empty.alloc 4).1, regs }
#guard (applyInstr (inBlock [("p", .word (ptrOf 1 0))]) (some "r")
  (.load (.i 32) (.reg "p") 4)).isNone
#guard (applyInstr (inBlock [("p", .word (ptrOf 1 4))]) none
  (.store (.i 32) (.reg "p") (.int 32 7) 4)).isNone
-- A block that was never allocated rejects both ways.
#guard (applyInstr (inBlock [("p", .word (ptrOf 99 0))]) (some "r")
  (.load (.i 32) (.reg "p") 4)).isNone
#guard (applyInstr (inBlock [("p", .word (ptrOf 99 0))]) none
  (.store (.i 32) (.reg "p") (.int 32 7) 4)).isNone
-- The packed form only survives through a register: as an `.int` literal
-- it is masked to 64 bits, losing the block tag and reading as flat 0.
#guard (applyInstr { mem := (Mem.empty.alloc 4).1 } none
  (.store (.i 32) (.int 64 (ptrOf 1 0)) (.int 32 7) 4)).isNone
-- The untampered packed pointer round-trips through block 1.
#guard (match applyInstr (inBlock [("p", .word (ptrOf 1 0))]) none
    (.store (.i 32) (.reg "p") (.int 32 7) 4) with
  | some st => match applyInstr st (some "r") (.load (.i 32) (.reg "p") 4) with
      | some st' => st'.get "r" == some (.word 7) | none => false
  | none => false)
-- A poison store through a packed pointer poisons the bytes, so the
-- later load defers to poison rather than reading the zero witness.
#guard (match applyInstr (inBlock [("p", .word (ptrOf 1 0))]) none
    (.store (.i 32) (.reg "p") .poison 4) with
  | some st => match applyInstr st (some "r") (.load (.i 32) (.reg "p") 4) with
      | some st' => st'.get "r" == some .poison | none => false
  | none => false)

-- A poison `gep` index defers to poison; an unbound index register
-- rejects the instruction outright.
#guard (match applyInstr empty (some "q")
    (.gep (.i 32) .null [⟨.i 64, .poison⟩]) with
  | some st => st.get "q" == some .poison | none => false)
#guard (applyInstr empty (some "q")
  (.gep (.i 32) .null [⟨.i 64, .reg "missing"⟩])).isNone
-- The untampered zero index of a null base is the base itself.
#guard (match applyInstr empty (some "q")
    (.gep (.i 32) .null [⟨.i 64, .int 64 0⟩]) with
  | some st => st.get "q" == some (.word 0) | none => false)

-- A `phi` whose selected incoming value is unbound rejects; binding the
-- same register makes the phi read it.
#guard (applyInstr { empty with pred := "body" } (some "i")
  (.phi (.i 32) [(.reg "missing", "body")])).isNone
#guard (match applyInstr { empty with pred := "body", regs := [("x", .word 3)] } (some "i")
    (.phi (.i 32) [(.reg "x", "body")]) with
  | some st => st.get "i" == some (.word 3) | none => false)

-- Freezing an unbound operand rejects instead of taking the choice
-- witness; a bound operand freezes to its masked word.
#guard (applyInstr empty (some "v") (.freeze (.i 32) (.reg "missing"))).isNone
#guard (match applyInstr empty (some "v") (.freeze (.i 8) (.int 32 300)) with
  | some st => st.get "v" == some (.word 44) | none => false)
