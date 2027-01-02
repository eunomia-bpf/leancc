import Solver.Llvm.Semantics

/-! Negative soundness tests for `Instr.alloca` counts that the other negative
suites do not pin: the count is read at width 64 whatever width the `Val`
carries, so a count that overflows 64 bits wraps instead of allocating a
huge block, a poison or unbound count rejects outright, a `undef` count
takes the zero witness (an empty block the extractor never emits), and a
count from a register bounds the block exactly. Each rejection is paired
with the untampered count, so a change that reads the count unmasked, or
that treats a poison count as zero, breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A count of `2^64 + 2` masks to 2: the second element is addressable
-- and the third is not, so the overflow is dropped by the width, not
-- honoured as a huge allocation.
#guard (match applyInstr empty (some "p")
    (.alloca (.i 32) (some (.int 64 (2 ^ 64 + 2)))) with
  | some st => (applyInstr st (some "q")
      (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩])).isSome &&
      (applyInstr st (some "q")
        (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 2⟩])).isNone
  | none => false)
-- A count of exactly `2^64` masks to 0: the block is empty, so even a
-- one-element load rejects, exactly as a plain zero count does.
#guard (match applyInstr empty (some "p")
    (.alloca (.i 32) (some (.int 64 (2 ^ 64)))) with
  | some st => (applyInstr st (some "v") (.load (.i 32) (.reg "p") 4)).isNone
  | none => false)
#guard (match applyInstr empty (some "p")
    (.alloca (.i 32) (some (.int 64 0))) with
  | some st => (applyInstr st none (.store (.i 32) (.reg "p") (.int 32 1) 4)).isNone
  | none => false)

-- The count's declared width is ignored: an `i32` count of 2 still
-- allocates two elements, read at the 64-bit count width.
#guard (match applyInstr empty (some "p")
    (.alloca (.i 32) (some (.int 32 2))) with
  | some st => (applyInstr st (some "q")
      (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩])).isSome
  | none => false)

-- A poison count rejects the allocation instead of taking the zero
-- witness; the same instruction with a word count binds a pointer.
#guard (applyInstr empty (some "p") (.alloca (.i 32) (some .poison))).isNone
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 1))) with
  | some st => st.get "p" == some (.word (ptrOf 1 0)) | none => false)
-- A `undef` count takes the zero witness: the allocation succeeds but
-- the block is empty, so a load rejects. (The extractor refuses `undef`
-- counts outright; this pins the Lean-side reading of one that slips in.)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some .undef)) with
  | some st => st.get "p" == some (.word (ptrOf 1 0)) &&
      (applyInstr st (some "v") (.load (.i 32) (.reg "p") 4)).isNone
  | none => false)

-- A register count bounds the block: holding 2 admits the second
-- element, holding 1 does not, and a poison register rejects.
#guard (match applyInstr { empty with regs := [("n", .word 2)] } (some "p")
    (.alloca (.i 32) (some (.reg "n"))) with
  | some st => (applyInstr st (some "q")
      (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩])).isSome
  | none => false)
#guard (match applyInstr { empty with regs := [("n", .word 1)] } (some "p")
    (.alloca (.i 32) (some (.reg "n"))) with
  | some st => (applyInstr st (some "q")
      (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩])).isNone
  | none => false)
#guard (applyInstr { empty with regs := [("n", .poison)] } (some "p")
    (.alloca (.i 32) (some (.reg "n")))).isNone
#guard (applyInstr empty (some "p") (.alloca (.i 32) (some (.reg "missing")))).isNone

-- The absent count is one element, not zero: the first element stores
-- and loads back, the second rejects.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 42) 4) with
      | some st' => match applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4) with
          | some st'' => st''.get "v" == some (.word 42) &&
              (applyInstr st' (some "q")
                (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩])).isNone
          | none => false
      | none => false
  | none => false)
