import Solver.Llvm.Semantics

/-! Negative soundness tests for terminators the other negative suites do
not pin: a `cbr` on a poison or unbound condition, a `switch` selector
that is a global or a pointer, a `ret` whose value is masked to the
function's return width, and a whole function whose terminator is
unmodelled. Each rejection is a kernel computation paired with the
untampered terminator, which dispatches or returns normally. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A `cbr` condition is read at width 1 through `evalVal`: poison and
-- unbound conditions have no successor, while a word 2 is non-zero and
-- a word 0 takes the else edge.
#guard (finish { empty with regs := [("c", .poison)] } .void
  (.cbr (.reg "c") "a" "b")).isNone
#guard (finish empty .void (.cbr (.reg "missing") "a" "b")).isNone
#guard (match finish { empty with regs := [("c", .word 2)] } .void
    (.cbr (.reg "c") "a" "b") with
  | some (.jump "a") => true | _ => false)
#guard (match finish { empty with regs := [("c", .word 0)] } .void
    (.cbr (.reg "c") "a" "b") with
  | some (.jump "b") => true | _ => false)

-- A `switch` selector that is a global reads as the global's address
-- word, not as a case value: with no case matching that address the
-- default wins, and a case naming the address word dispatches there.
#guard (match finish empty (.i 32)
    (.switch (.glob "g") "d" [⟨1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)
-- The case values are masked to 64 bits but the selector word is
-- not: a global address is a multiple of 2^64, so no case value can
-- ever mask to it, and even a zero case loses to the default.
#guard (match finish empty (.i 32)
    (.switch (.glob "g") "d" [⟨0, "addr"⟩, ⟨1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)
-- A packed pointer selector is likewise masked to its offset: block 1
-- offset 1 reads as case 1, and block 1 offset 0 as case 0.
#guard (match finish empty (.i 32)
    (.switch (.int 64 (ptrOf 1 1)) "d" [⟨0, "zero"⟩, ⟨1, "one"⟩]) with
  | some (.jump "one") => true | _ => false)
#guard (match finish empty (.i 32)
    (.switch (.int 64 (ptrOf 1 0)) "d" [⟨0, "zero"⟩, ⟨1, "one"⟩]) with
  | some (.jump "zero") => true | _ => false)

-- A `ret` is masked to the declared return width: an `i8` return of
-- the literal 300 reads as 44, and an `i32` return of -1 reads as
-- the unsigned maximum, not as a signed value.
#guard (match finish empty (.i 8) (.ret (some (.int 32 300))) with
  | some (.done (.word 44)) => true | _ => false)
#guard (match finish empty (.i 32) (.ret (some (.int 32 (-1)))) with
  | some (.done (.word 4294967295)) => true | _ => false)
-- Returning a poison or unbound value is never a word: poison stays
-- poison, and an unbound register rejects.
#guard (match finish empty (.i 32) (.ret (some .poison)) with
  | some (.done .poison) => true | _ => false)
#guard (finish empty (.i 32) (.ret (some (.reg "missing")))).isNone
-- Returning `undef` reads as word 0 at the return width, not as a
-- rejection: the word is a witness, and the kind is preserved.
#guard (match finish empty (.i 32) (.ret (some .undef)) with
  | some (.done (.word 0)) => true | _ => false)

-- A whole function whose only terminator is `unreachable` rejects
-- every input: there is no successor to fall through to.
private def dead : Fn :=
  { name := "dead", params := [("x", .i 32)], ret := .i 32, blocks :=
    [⟨"entry", [], .unreachable⟩] }
example : runEntry dead 10 [3] = none := by decide
-- The same shape with a plain return accepts.
private def alive : Fn :=
  { name := "alive", params := [("x", .i 32)], ret := .i 32, blocks :=
    [⟨"entry", [], .ret (some (.arg 0))⟩] }
example : runEntry alive 10 [3] = some 3 := by decide
-- A `callbr` terminator rejects the run even when its fallthrough
-- label exists: the template chooses the destination, and the model
-- must not guess it.
private def viaCallbr : Fn :=
  { name := "viaCallbr", params := [("x", .i 32)], ret := .i 32, blocks :=
    [⟨"entry", [], .callbr ⟨.asm "jmp ${0:l}" true, [], none, false⟩
      "done" ["done"]⟩,
     ⟨"done", [], .ret (some (.arg 0))⟩] }
example : runEntry viaCallbr 10 [3] = none := by decide
-- A `cbr` on a poison register rejects the run instead of taking a
-- default edge.
private def poisonBranch : Fn :=
  { name := "poisonBranch", params := [("x", .i 32)], ret := .i 32, blocks :=
    [⟨"entry", [⟨some "c", .binop .add {} 1 .poison (.int 1 0)⟩], .cbr (.reg "c") "a" "b"⟩,
     ⟨"a", [], .ret (some (.int 32 1))⟩,
     ⟨"b", [], .ret (some (.int 32 2))⟩] }
example : runEntry poisonBranch 10 [3] = none := by decide
-- The same function with a constant condition takes the true edge.
private def trueBranch : Fn :=
  { name := "trueBranch", params := [("x", .i 32)], ret := .i 32, blocks :=
    [⟨"entry", [], .cbr (.int 1 1) "a" "b"⟩,
     ⟨"a", [], .ret (some (.int 32 1))⟩,
     ⟨"b", [], .ret (some (.int 32 2))⟩] }
example : runEntry trueBranch 10 [3] = some 1 := by decide
