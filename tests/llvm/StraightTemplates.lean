import Solver.EndToEnd.StepBound

open Klean.Llvm Solver.Isa Solver.EndToEnd

private def calls (template : String) : Fn :=
  { name := "calls", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := some "v",
                   body := .call { callee := .asm template true, args := [], ret := some (.i 64) } }],
        term := .ret none }] }

theorem update_bounded :
    StepBound.VerifiedTemplates (calls "lock xaddl $0, $1") [("entry", 0)] 2 :=
  StepBound.verifiedTemplates (by decide +kernel)

example : StraightTemplate.straight "decq %gs:$0" = true := by decide +kernel
example : StraightTemplate.straight
    "# __raw_save_flags\\0A\\09pushf ; pop $0" = true := by decide +kernel
example : StraightTemplate.straight "lock; addl $$0,-4(%rsp)" = true := by decide +kernel

/- Transfers, repetition, labels and directives are rejected, on any line. -/
example : StraightTemplate.straight "call preempt_schedule_thunk" = false := by decide +kernel
example : StraightTemplate.straight " ud2 " = false := by decide +kernel
example : StraightTemplate.straight "rep; movsb" = false := by decide +kernel
example : StraightTemplate.straight "movq $1, $0\\0A\\09jmp 1b" = false := by decide +kernel
example : StraightTemplate.straight "incl $0; ret" = false := by decide +kernel
example : StraightTemplate.straight "1: wrmsr\\0A2:" = false := by decide +kernel
example : StraightTemplate.straight "lock jmp 1b" = false := by decide +kernel
example : StraightTemplate.straight ".byte 0xf3,0x90" = false := by decide +kernel

example : StraightTemplate.straight "pause # c\\0ajmp f" = false := by decide +kernel
example : StraightTemplate.straight "pause /* # */ ; jmp f" = false := by decide +kernel
example : StraightTemplate.straight "mov $$'#', %al; jmp f" = false := by decide +kernel
example : StraightTemplate.straight "addl $$1, $0\\0A\\09lock" = false := by decide +kernel
example : StraightTemplate.straight "lock;" = false := by decide +kernel
example : StraightTemplate.straight "lock\\0Aincl $0" = true := by decide +kernel

example : StraightTemplate.straight "pause # c" = true := by decide +kernel
example : StraightTemplate.straight "lock; addl $$0,-4(%rsp)" = true := by decide +kernel
example : StraightTemplate.straight "pause $(# att-only $| ; ud2 $)" = false := by decide +kernel
example : StraightTemplate.straight "pause $(pause$|nop$)" = false := by decide +kernel
example : StraightTemplate.straight "pause $| ud2" = false := by decide +kernel

example : StepBound.straightTemplates (calls "call foo") = false := by decide +kernel

/-! A rankable `asm goto` still fails the straight-template predicate: the
rank check bounds `Dispatch.returning`, but a `callbr` terminator does not
run straight through to a fixed successor. -/
def asmGoto : Fn :=
  { name := "asmGoto", params := [], ret := .void, blocks := [
      { label := "entry", body := [],
        term := .callbr { callee := .asm "" true, args := [], ret := none } "out" ["out", "far"] },
      { label := "out", body := [], term := .ret none },
      { label := "far", body := [], term := .br "out" }] }

example : StepBound.check asmGoto [("entry", 2), ("far", 1)] 3 = true := by decide +kernel
example : StepBound.straightTemplates asmGoto = false := by decide +kernel
example : StepBound.straightTerminator
    (.callbr { callee := .asm "" true, args := [], ret := none } "out" ["out"]) = false := by
  decide +kernel
example : StepBound.straightTerminator (.br "out") = true := by decide +kernel
