import Solver.Llvm.Semantics

/-! Negative soundness tests for `Val.glob` addresses and out-of-range
`Val.arg` slots, neither of which the other negative suites pin. A global's
symbolic address is block-tagged, so in a replay that never bound the block
a load, store or `ptrtoint` through it rejects instead of reading, writing
or truncating an unbound block; `icmp` on it still compares by identity,
and a `gep` from a bound block rejects past the end. An argument slot past
the supplied arguments has no word, so uses of it in arithmetic, control,
addresses, comparisons and returns reject, while the slot that was
supplied reads its word. Each rejection is paired with the bound global
or argument that succeeds. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A global's symbolic address is block-tagged at offset 0, never a flat
-- address: its block is nonzero, so it is not `null` and not an integer.
#guard (blockOf (symbolicGlobal "g") != 0)
#guard (ofsOf (symbolicGlobal "g") == 0)
#guard (symbolicGlobal "g" != 0)

-- A load from an unbound global block rejects, as does a store to it:
-- the symbolic address names a block the replay never allocated.
#guard (applyInstr empty (some "v") (.load (.i 32) (.glob "g") 4)).isNone
#guard (applyInstr empty none (.store (.i 32) (.glob "g") (.int 32 1) 4)).isNone
/-- `@g` bound to a fresh 8-byte block at `ptrOf 1 0`. -/
private def boundGlobal : Rt :=
  { empty with mem := (Mem.empty.alloc 8).1, globalAddr := fun _ => ptrOf 1 0 }

-- The same accesses succeed once the block is bound, so the rejection is
-- the unbound block, not the global spelling.
#guard (match applyInstr boundGlobal none
    (.store (.i 32) (.glob "g") (.int 32 7) 4) with
  | some st => match applyInstr st (some "v") (.load (.i 32) (.glob "g") 4) with
      | some st' => st'.get "v" == some (.word 7) | none => false
  | none => false)
-- A `gep` from a bound global block rejects past the end of the block;
-- offset 0 stays inside it.
#guard (match applyInstr boundGlobal (some "q")
    (.gep (.i 32) (.glob "g") [⟨.i 64, .int 64 4⟩]) with
  | none => true | _ => false)
#guard (match applyInstr boundGlobal (some "q")
    (.gep (.i 32) (.glob "g") [⟨.i 64, .int 64 0⟩]) with
  | some st => st.get "q" == some (.word (ptrOf 1 0)) | none => false)
-- `ptrtoint` of a global has no flat address: the block tag is not an
-- offset, so the instruction rejects at every destination width.
#guard (applyInstr empty (some "v") (.ptrtoint 64 (.glob "g"))).isNone
#guard (applyInstr empty (some "v") (.ptrtoint 32 (.glob "g"))).isNone
-- `icmp` on globals compares by packed word: the same global is equal
-- to itself, distinct globals are not, without inventing an address.
#guard (match applyInstr empty (some "c") (.icmp .eq .ptr (.glob "g") (.glob "g")) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq .ptr (.glob "g") (.glob "h")) with
  | some st => st.get "c" == some (.word 0) | none => false)

/-- A function reading argument 1 when only one argument was supplied. -/
private def needSecond : Fn :=
  { name := "need", params := [("a", .i 32), ("b", .i 32)], ret := .i 32,
    blocks := [⟨"entry", [⟨some "x", .binop .add {} 32 (.arg 1) (.int 32 1)⟩],
      .ret (some (.reg "x"))⟩] }

-- The missing second argument rejects the whole run; supplying it
-- returns the increment.
#guard (runEntry needSecond 5 [4] = none)
#guard (runEntry needSecond 5 [4, 9] = some 10)
-- The supplied first argument still reads in the same function.
#guard (runEntry { needSecond with blocks := [
    ⟨"entry", [⟨some "x", .binop .add {} 32 (.arg 0) (.int 32 1)⟩],
      .ret (some (.reg "x"))⟩] } 5 [4] = some 5)
-- A missing argument as a control condition, an address, a comparison
-- operand and a return value rejects at each use, not just in arithmetic.
#guard (finish { empty with args := [1] } .void (.cbr (.arg 1) "a" "b")).isNone
#guard (applyInstr { empty with args := [1] } (some "v")
  (.load (.i 32) (.arg 1) 4)).isNone
#guard (applyInstr { empty with args := [1] } (some "c")
  (.icmp .ult 32 (.arg 1) (.int 32 2))).isNone
#guard (finish { empty with args := [1] } (.i 32) (.ret (some (.arg 1)))).isNone
-- The same `cbr` with the argument present branches on its word.
#guard (match finish { empty with args := [1, 2] } .void (.cbr (.arg 1) "a" "b") with
  | some (.jump "a") => true | _ => false)
