import Solver.Flow.StepBound

open Klean.Llvm Klean.Llvm.Effect Solver.Core Solver.Machine
open Solver.EndToEnd.StepBound

/-- An `asm goto` with two indirect labels. The last one has the longest path. -/
def jumping : Fn :=
  { name := "jumping", params := [], ret := .void, blocks := [
      { label := "entry", body := [],
        term := .callbr { callee := .asm "" true, args := [], ret := none } "out" ["out", "far"] },
      { label := "out", body := [], term := .ret none },
      { label := "far", body := [], term := .br "out" }] }

def ranks : Ranks := [("entry", 2), ("far", 1)]

/-- The branch counts once, and the bound covers the second indirect label. -/
theorem jumping_bound : VerifiedBranching jumping ranks 3 :=
  verifiedBranching (by decide +kernel)

/-- A rank that only covers the first label is rejected. -/
example : check jumping [("entry", 1)] 2 = false := by decide +kernel

/-- The same ranks pass the rank check with an output or a named callee, but
neither branch is modelled, so the branching check rejects both. -/
def withCall (a : Call) : Fn :=
  { jumping with blocks := { label := "entry", body := [], term := .callbr a "out" ["out", "far"] }
      :: jumping.blocks.tail }

def output : Call := { callee := .asm "" true, args := [], ret := some (.i 32) }
def named : Call := { callee := .fn "f", args := [], ret := none }

example : checkBranching jumping ranks 3 = true := by decide +kernel
example : check (withCall output) ranks 3 = true := by decide +kernel
example : checkBranching (withCall output) ranks 3 = false := by decide +kernel
example : check (withCall named) ranks 3 = true := by decide +kernel
example : checkBranching (withCall named) ranks 3 = false := by decide +kernel

/-- The machine can continue at the second indirect label. -/
example {p : Platform} {d : DeviceSpec} {c : CpuId} (s : Hardware.System p d) (rt : Rt)
    (pc : (s.cpus c).control = .running ⟨jumping, jumping.blocks.head (by decide), rt⟩) :
    AsmGoto c s .tau (setControl s c
      (.running ⟨jumping, { label := "far", body := [], term := .br "out" },
        rt.arrive "entry"⟩)) :=
  .resume s s _ _ "" true "out" ["out", "far"] "far" _ rt pc rfl rfl rfl rfl
    (by decide) rfl (fun _ => rfl)

/-- With an output there is no resumption step. -/
example {p : Platform} {d : DeviceSpec} {c : CpuId} {s t : Hardware.System p d} {l : Label}
    {f : Frame} {a : Call} {dest : String} {others : List String} {ty : Ty}
    (pc : (s.cpus c).control = .running f) (term : f.block.term = .callbr a dest others)
    (output : a.ret = some ty) : ¬ AsmGoto c s l t := by
  intro step
  cases step with
  | resume u g a' text effect t' others' dest' blk r pc' empty term' assembly outputFree =>
    cases pc.symm.trans pc'
    cases term.symm.trans term'
    rw [output] at outputFree
    cases outputFree
