import Solver.Llvm.Semantics

/-! Negative soundness tests for `ptrtoint` and the `nneg` sign promise that
the main negative suites do not pin: a block-tagged pointer has no integer
address, so a `ptrtoint` of an allocation, a packed `ptrOf` word, or an
unbound register must be rejected rather than truncated to its offset; a
flat word and poison still have a result; and an `nneg` extension of a word
with the sign bit set defers to poison, where the flag-free form masks. Each
rejection is paired with the untampered case. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A flat word is an address: the value passes through, masked to the
-- destination width.
#guard (match applyInstr empty (some "v") (.ptrtoint 64 (.int 64 42)) with
  | some st => st.get "v" == some (.word 42) | none => false)
#guard (match applyInstr empty (some "v") (.ptrtoint 32 (.int 64 0x1_0000_0005)) with
  | some st => st.get "v" == some (.word 5) | none => false)
-- An unbound operand rejects the whole instruction.
#guard (applyInstr empty (some "v") (.ptrtoint 64 (.reg "missing"))).isNone
-- Poison defers to poison; an `undef` operand takes the zero witness.
#guard (match applyInstr empty (some "v") (.ptrtoint 64 .poison) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.ptrtoint 64 .undef) with
  | some st => st.get "v" == some (.word 0) | none => false)

-- A packed pointer word carries a block tag, so it has no modeled address
-- at any destination width; truncating it would give every allocation
-- the same low offset.
#guard (match applyInstr { empty with regs := [("p", .word (ptrOf 1 7))] }
    (some "v") (.ptrtoint 64 (.reg "p")) with
  | none => true | _ => false)
#guard (match applyInstr { empty with regs := [("p", .word (ptrOf 2 0))] }
    (some "v") (.ptrtoint 64 (.reg "p")) with
  | none => true | _ => false)
#guard (match applyInstr { empty with regs := [("p", .word (ptrOf 1 0))] }
    (some "v") (.ptrtoint 32 (.reg "p")) with
  | none => true | _ => false)
-- The same rejection through a fresh allocation, the path the extractor
-- emits for a pointer operand.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st (some "v") (.ptrtoint 64 (.reg "p"))).isNone
  | none => false)

-- The `nneg` promise is checked on the source width: 127 keeps its reading,
-- but a set sign bit defers to poison at any higher value.
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 127) true) with
  | some st => st.get "v" == some (.word 127) | none => false)
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 128) true) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 255) true) with
  | some st => st.get "v" == some .poison | none => false)
-- Without the promise the same word masks, so the poison is attributable
-- to the `nneg` flag alone.
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 255) false) with
  | some st => st.get "v" == some (.word 255) | none => false)
-- Poison stays poison under `nneg`, never a masked word.
#guard (match applyInstr empty (some "v") (.zext 8 32 .poison true) with
  | some st => st.get "v" == some .poison | none => false)
