import Solver.Flow.StepBound

open Klean.Llvm Solver.EndToEnd.StepBound

/-- One returning call followed by a return. -/
def calling : Fn :=
  { name := "calling", params := [], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := none,
                   body := .call { callee := .fn "external", args := [], ret := none } }],
        term := .ret none }] }

/-- The call and the terminator are each one own step. -/
theorem calling_bound : VerifiedReturning calling [] 2 :=
  verifiedReturning (by decide +kernel)

example : check calling [] 1 = false := by decide +kernel

/-- A call inside a cycle has no rank. -/
def spinning : Fn :=
  { calling with blocks := [
      { label := "entry",
        body := [{ result := none,
                   body := .call { callee := .fn "external", args := [], ret := none } }],
        term := .br "entry" }] }

example : check spinning [] 2 = false := by decide +kernel

/-- The bound of `calling` covers any other statement and result in its shape. -/
theorem calling_shape : ForShape (fun g => VerifiedReturning g [] 2) calling :=
  forShape (r := []) (limit := 2) (fun _ => verifiedReturning) (by decide +kernel)

def stored : Fn :=
  { calling with blocks := [
      { label := "entry",
        body := [{ result := none, body := .store (.i 32) (.int 64 64) (.int 32 1) 0 }],
        term := .ret none }] }

example : VerifiedReturning stored [] 2 := calling_shape stored rfl

/-- A second statement or another successor is a different shape. -/
example : shape { stored with blocks := stored.blocks.map fun b =>
    { b with body := b.body ++ b.body } } ≠ shape calling := by decide +kernel

example : shape spinning ≠ shape calling := by decide +kernel
