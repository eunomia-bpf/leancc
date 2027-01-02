import Solver.Llvm.Effect
import Solver.Llvm.Private
import Solver.Flow.Dispatch

/-! Private array updates whose length, indices and stored values are inputs. -/
open Klean.Llvm

private theorem fresh_wf (size : Nat) : (Mem.empty.alloc size).1.Wf :=
  Mem.alloc_wf Mem.empty_wf size

/-- Writing element `j` of an array of any length keeps element `i`. -/
theorem array_element (n i j x y : Nat) (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    ∃ first second, (Mem.empty.alloc (4 * n)).1.storeLE 1 (4 * i) 4 x = some first ∧
      first.storeLE 1 (4 * j) 4 y = some second ∧
      second.loadLE 1 (4 * i) 4 = some (x % 2 ^ 32) ∧
      second.loadLE 1 (4 * j) 4 = some (y % 2 ^ 32) ∧
      second.hasPoison 1 (4 * i) 4 = false := by
  have size : (Mem.empty.alloc (4 * n)).1.size 1 = 4 * n := by
    rw [Mem.alloc_size]; rfl
  obtain ⟨first, one⟩ := Mem.storeLE_some (m := (Mem.empty.alloc (4 * n)).1) (b := 1) (ofs := 4 * i) (w := 4) (v := x)
    (p := false) (fresh_wf _) (by omega)
  obtain ⟨wf, -, sizes, -⟩ := Mem.storeLE_spec (fresh_wf _) one
  obtain ⟨second, two⟩ := Mem.storeLE_some (b := 1) (ofs := 4 * j) (w := 4) (v := y)
    (p := false) wf (by rw [sizes, size]; omega)
  have apart : Apart 1 (4 * j) 4 1 (4 * i) 4 := by unfold Apart; omega
  refine ⟨first, second, one, two, ?_, Mem.loadLE_storeLE_same wf two, ?_⟩
  · rw [Mem.loadLE_storeLE_apart wf apart two, Mem.loadLE_storeLE_same (fresh_wf _) one]
  · rw [Mem.hasPoison_storeLE_apart wf apart two,
      Mem.hasPoison_storeLE_same (fresh_wf _) (by decide) one]

/-- An access past the end of the array has no successful store. -/
theorem past_end : (Mem.empty.alloc 8).1.storeLE 1 8 4 0 = none := rfl

/-- A new allocation cannot change a live earlier block. -/
theorem allocation_separate (m : Mem) (wf : m.Wf) (b ofs n w : Nat) (live : 0 < m.size b) :
    (m.alloc n).1.loadLE b ofs w = m.loadLE b ofs w :=
  Mem.loadLE_alloc (Nat.ne_of_lt (Mem.lt_next wf live))

/-- A store through `q` between a store and a load through `p` is invisible,
for any two addresses with separate ranges and any stored words. -/
theorem through_pointers {r s t : Rt} {p q x : Nat} (wf : r.mem.Wf)
    (hp : r.get "p" = some (.word p)) (hq : r.get "q" = some (.word q))
    (hx : r.get "x" = some (.word x))
    (apart : Apart (blockOf q) (ofsOf q) 4 (blockOf p) (ofsOf p) 4)
    (one : applyInstr r none (.store (.i 32) (.reg "p") (.reg "x") 4) = some s)
    (two : applyInstr s none (.store (.i 32) (.reg "q") (.reg "y") 4) = some t) :
    applyInstr t (some "v") (.load (.i 32) (.reg "p") 4) =
      some (t.bindResult (some "v") (.word (maskU 32 x))) := by
  have addr : evalVal r 64 (.reg "p") = some p := by simp [evalVal, evalScalar, hp, Scalar.concrete]
  have data : evalScalar r 32 (.reg "x") = some (.word x) := hx
  obtain ⟨_, _, mem, -, rfl⟩ := store_writes addr one
  have addr' : evalVal { r with mem } 64 (.reg "q") = some q := by
    have : ({ r with mem } : Rt).get "q" = some (.word q) := hq
    simp [evalVal, evalScalar, this, Scalar.concrete]
  have first := load_after_store (name' := some "v") (align' := 4) (ptr' := .reg "p") wf
    (by decide : Ty.bits (.i 32) ≤ 8 * typeSize (.i 32)) addr data
    (show evalVal { r with mem } 64 (.reg "p") = some p from addr) one
  rw [load_across_store (applyInstr_wf wf one).1 addr'
    (show evalVal { r with mem } 64 (.reg "p") = some p from addr)
    (show Apart (blockOf q) (ofsOf q) (typeSize (.i 32)) (blockOf p) (ofsOf p) (typeSize (.i 32))
      from apart) two, first]
  obtain ⟨_, _, mem', -, rfl⟩ := store_writes addr' two
  rfl

/-! Memory intrinsics in the effect semantics. Blocks 1 and 2 are private and
block 3 is shared. -/
section Intrinsics
open Klean.Llvm.Effect

private def three : Mem := (((Mem.empty.alloc 4).1.alloc 4).1.alloc 4).1

private def owner : Rt :=
  { mem := three, privateBlocks := [1, 2]
    regs := [("a", .word (ptrOf 1 0)), ("b", .word (ptrOf 2 0)), ("s", .word (ptrOf 3 0))] }

private def fill (dst : String) (n : Int) : Call :=
  ⟨.fn "llvm.memset.p0.i64", [.reg dst, .int 8 7, .int 64 n, .int 1 0], none, false⟩

private def copy (dst src : String) : Call :=
  ⟨.fn "llvm.memcpy.p0.p0.i64", [.reg dst, .reg src, .int 64 4, .int 1 0], none, false⟩

#guard internal owner (.call (fill "a" 4))
#guard internal owner (.call (copy "b" "a"))
-- Any shared range keeps the call external.
#guard !internal owner (.call (fill "s" 4))
#guard !internal owner (.call (copy "s" "a"))
#guard !internal owner (.call (copy "a" "s"))
private def fillVol (dst : String) (n : Int) : Call :=
  ⟨.fn "llvm.memset.p0.i64", [.reg dst, .int 8 7, .int 64 n, .int 1 1], none, false⟩
#guard !internal owner (.call (fillVol "a" 4))

/-- A fill followed by a copy runs locally, with no response from outside. -/
example : (runInternal owner [⟨none, .call (fill "a" 4)⟩, ⟨none, .call (copy "b" "a")⟩]).map
    (fun t => (t.mem.loadLE 2 0 4, t.mem.loadLE 3 0 4)) =
    some (some 0x07070707, three.loadLE 3 0 4) := rfl

private def overlap : Rt :=
  { owner with regs := [("a", .word (ptrOf 1 0)), ("a1", .word (ptrOf 1 1)),
      ("a2", .word (ptrOf 1 2))] }

private def put (dst : String) (v : Int) : Call :=
  ⟨.fn "llvm.memset.p0.i64", [.reg dst, .int 8 v, .int 64 2, .int 1 0], none, false⟩

private def move : Call :=
  ⟨.fn "llvm.memmove.p0.p0.i64", [.reg "a1", .reg "a", .int 64 3, .int 1 0], none, false⟩

/-- An overlapping `memmove` runs locally and copies the bytes held before the
call: `[1,1,2,2]` becomes `[1,1,1,2]`. -/
example : (runInternal overlap [⟨none, .call (put "a" 1)⟩, ⟨none, .call (put "a2" 2)⟩,
    ⟨none, .call move⟩]).map (fun t => t.mem.loadLE 1 0 4) = some (some 0x02010101) := rfl

private def at_ (c : Call) : Frame :=
  ⟨{ name := "f", params := [], ret := .void, blocks := [] },
    ⟨"entry", [⟨none, .call c⟩], .ret none⟩, owner⟩

/-- Past the end of a private block the step faults. -/
example (resolve : Resolve) : next resolve (at_ (fill "a" 5)) = fault "invalid instruction" := rfl

/-- On a shared block the intrinsic stays an external call. -/
example (resolve : Resolve) :
    ∃ reply, next resolve (at_ (fill "s" 4)) = .vis (.call "llvm.memset.p0.i64") reply :=
  ⟨_, rfl⟩

/-- A shared-to-private copy stays external, and its unit reply faults
instead of resuming with the destination unwritten. -/
example (resolve : Resolve) :
    ∃ reply, next resolve (at_ (copy "a" "s")) = .vis (.call "llvm.memcpy.p0.p0.i64") reply
      ∧ reply .unit = .faulted "unsupported memory intrinsic response" := ⟨_, rfl, rfl⟩

section
open Solver.Core Solver.Machine Solver.EndToEnd.Dispatch

/-- The returning machine gives a shared-to-private copy no return, so it cannot
pass the call with the destination unwritten. A normal void callee returns. -/
example {p : Platform} {d : DeviceSpec}
    (c : CpuId) (s t : Hardware.System p d)
    (pc : (s.cpus c).control = .running (at_ (copy "a" "s"))) (l : Label) :
    ¬ CallReturn c s l t := by
  intro h
  cases h with
  | resume u f name a rest rt here body external keeps ordinary =>
    rw [pc] at here
    cases here
    obtain ⟨st, -⟩ := List.cons.inj body
    cases st
    exact absurd ordinary (by decide)

private def callee : Call := ⟨.fn "callee", [], none, false⟩

example {p : Platform} {d : DeviceSpec}
    {b : Hardware.Binding} (c : CpuId)
    (s : Hardware.System p d)
    (pc : (s.cpus c).control = .running (at_ callee)) :
    ∃ u, (answering p d b c).step s .tau u :=
  answering_returns (name := none) (a := callee) (rest := [])
    pc rfl rfl rfl

end

end Intrinsics
