import Solver.CallGraph.ObjectFrame

open Klean.Llvm Klean.Llvm.Symbolic Solver.CallGraph.ObjectFrame

private def plan : Reader.Plan := ⟨"p", false, [(2, 16)]⟩
private def body : List Stmt := [
  ⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 2⟩]⟩,
  ⟨some "v", .load (.i 16) (.reg "q") 2⟩,
  ⟨some "z", .zext 16 32 (.reg "v")⟩]

private def fn (code : List Stmt) : Fn :=
  ⟨"read", [("p", .ptr)], .i 32, [⟨"entry", code, .ret (some (.reg "z"))⟩], false⟩

private def call : Klean.Llvm.Call :=
  ⟨.fn "read", [.reg "actual"], some (.i 32), false⟩

example : ReaderPath [] plan (fn body) := reader (by decide +kernel)
example : Invokes [] plan (fn body) (some "out") call :=
  invoke (by decide +kernel) rfl rfl rfl rfl (by decide +kernel)

/- Store a field, then copy its bytes into a separate range. -/
private def start : Rt :=
  { mem := (Mem.empty.alloc 8).1, privateBlocks := [1],
    regs := [("src", .word (ptrOf 1 3)), ("actual", .word (ptrOf 1 1))] }

private def prepared : Option Rt := do
  let r ← applyInstr start none (.store (.i 16) (.reg "src") (.int 16 513) 1)
  let bytes ← r.mem.loadLE 1 3 2
  let mem ← r.mem.storeLE 1 5 2 bytes
  return { r with mem }

private def caller := prepared.getD start
private def prog (n : String) := if n = "read" then some (fn body) else none

/- The actual pointer is interior. The continuation reloads the original
field and retains the separate copy after executing the callee. -/
example : ∃ depth, Call.Body prog (Call.linked prog (fun _ _ => caller) (depth + 1))
    caller [⟨some "out", .call call⟩, ⟨some "after", .load (.i 16) (.reg "src") 1⟩]
    (fun t => t.get "after" = some (.word 513) ∧ t.mem.loadLE 1 5 2 = some 513) := by
  have use : Invokes [] plan (fn body) (some "out") call :=
    invoke (by decide +kernel) rfl rfl rfl rfl (by decide +kernel)
  refine use prog (fun _ _ => caller) caller [ptrOf 1 1] (ptrOf 1 1)
    (by intro n g h; contradiction) rfl rfl rfl ?_ ⟨rfl, by decide +kernel, rfl⟩ _ _ ?_
  · refine ⟨by decide +kernel, ?_⟩
    intro d w field
    simp [plan] at field
    obtain ⟨rfl, rfl⟩ := field
    decide +kernel
  · intro depth x _
    exact ⟨rfl, _, rfl, rfl, rfl⟩

private def slot : Region := ⟨.stack 0, 3, 2⟩
example : Write.apart slot (.field ⟨.stack 0, 5, 2⟩) = true := by decide +kernel
example : Write.apart slot (.field ⟨.stack 0, 4, 2⟩) = false := by decide +kernel
example : Write.apart slot (.field slot) = false := by decide +kernel

/- A different displacement, a shadowed root, a write and a pointer
passed through a scalar import must all fail the checker. -/
example : Reader.check [] { plan with fields := [(1, 16)] } (fn body) = false := by decide +kernel
example : Reader.check [] plan (fn (⟨some "p", .zext 8 64 (.int 8 0)⟩ :: body)) = false := by
  decide +kernel
example : Reader.check [] plan (fn (body ++ [⟨none, .store (.i 16) (.reg "q") .null 1⟩])) =
    false := by decide +kernel
private def sink : Fn := ⟨"sink", [("a", .ptr)], .void, [⟨"entry", [], .ret none⟩], false⟩
example : Reader.check [sink] plan
    (fn (body ++ [⟨none, .call ⟨.fn "sink", [.reg "p"], none, false⟩⟩])) = false := by
  decide +kernel

example : ¬ Reader.Ready plan start.mem (ptrOf 1 1) := by
  intro h
  have load := (h.2 2 16 (by simp [plan])).2.2.1
  contradiction

private def writer : Fn := ⟨"write", [], .void,
  [⟨"entry", [⟨none, .store (.i 8) (.glob "g") .null 1⟩], .ret none⟩], false⟩
example : Reader.check [writer] plan
    (fn (body ++ [⟨none, .call ⟨.fn "write", [], none, false⟩⟩])) = false := by
  decide +kernel

/- An overlapping poisoned byte invalidates the contract even though
the little-endian load can still read all its bytes. -/
private def damaged := (caller.mem.storeLE 1 4 1 0 true).getD caller.mem
example : damaged.loadLE 1 3 2 = some 1 := by decide +kernel
example : ¬ Reader.Ready plan damaged (ptrOf 1 1) := by
  intro h
  have clean := (h.2 2 16 (by simp [plan])).2.2.2
  contradiction

example : comparePtr caller.ptrOrder .eq (ptrOf 1 1) (ptrOf 2 1) = false := by decide +kernel

namespace Mutable
open Reader.Fields (Key Layout Bases Inputs Bound Preserved check)

private def root : Key := ("p", false)
private def src : Reader.Fields.Cell := ⟨⟨root, 2⟩, 16⟩
private def dst : Reader.Fields.Cell := ⟨⟨root, 4⟩, 16⟩
private def layout : Layout :=
  ⟨[root], [src], [dst], [src.toLocation, dst.toLocation]⟩

private def write (n : Int) : Stmt :=
  ⟨none, .store (.i 16) (.reg "out") (.int 16 n) 1⟩

/- The address crosses both branches. The flagged addition needs the
forwarded mask from the last store on each path. -/
private def update (right : List Stmt) : Fn :=
  ⟨"update", [("p", .ptr)], .i 16, [
    ⟨"entry", [
      ⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 2⟩]⟩,
      ⟨some "out", .gep (.i 8) (.reg "q") [⟨.i 64, .int 64 2⟩]⟩,
      ⟨some "a", .load (.i 16) (.reg "q") 1⟩,
      ⟨some "c", .icmp .eq 16 (.reg "a") (.int 16 513)⟩],
      .cbr (.reg "c") "left" "right"⟩,
    ⟨"left", [write 7], .br "join"⟩,
    ⟨"right", right, .br "join"⟩,
    ⟨"join", [
      ⟨some "i", .phi (.i 16) [(.int 16 2, "left"), (.int 16 1, "right")]⟩,
      ⟨some "x", .load (.i 16) (.reg "out") 1⟩,
      ⟨some "sum", .binop .add { nuw := true } 16 (.reg "x") (.reg "i")⟩],
      .ret (some (.reg "sum"))⟩], false⟩

private def good := update [write 3]
private def actual : Klean.Llvm.Call :=
  ⟨.fn "update", [.reg "actual"], some (.i 16), false⟩

example : FieldPath [] layout good := fieldPath (by decide +kernel)
example : ClosedForProperty [] layout good := closeWhole (by decide +kernel)

/- The write list alone cannot establish an output, even when the ordinary
path proof succeeds. Both return forms must check their own path state. -/
private def maybeWrite (other : List Stmt) : Fn :=
  ⟨"maybe", [("p", .ptr), ("cond", .i 1)], .void, [
    ⟨"entry", [⟨some "out", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 4⟩]⟩],
      .cbr (.reg "cond") "left" "right"⟩,
    ⟨"left", [write 1], .ret none⟩,
    ⟨"right", other, .ret none⟩], false⟩

example : check [] layout (maybeWrite []) = true := by decide +kernel
example : checkWhole [] layout (maybeWrite []) = false := by decide +kernel
example : checkWhole [] layout (maybeWrite [write 2]) = true := by decide +kernel
example : checkWhole [] { layout with inputs := [src, dst] } good = false := by decide +kernel
example : checkWhole [] layout (update [write 3, write (-1)]) = false := by decide +kernel
example : checkWhole [] { layout with writes := [dst, ⟨⟨root, 3⟩, 16⟩] } good = false := by
  decide +kernel

example : runEntry good 4 [ptrOf 1 1] caller = some 9 := by decide +kernel

/- Supply the actual object and apply the frame rule to an untouched
field. The output slot need not be initialized. -/
private def bases : Bases := fun _ => ptrOf 1 1
private def seed : Instr := .store (.i 16) (.reg "src") (.int 16 513) 1
private def seeded := (applyInstr start none seed).getD start

private theorem input : Inputs layout bases seeded.mem := by
  refine ⟨(applyInstr_wf (r := start) (t := seeded) (name := none) (i := seed)
    (Mem.alloc_wf Mem.empty_wf 8) rfl).1, ?_, ?_, ?_, ?_⟩
  · simp [layout]
  · intro c hc
    simp [layout] at hc
    subst c
    decide +kernel
  · intro d hd
    simp only [layout, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel
  · intro c hc
    simp [layout] at hc
    subst c
    exact ⟨513, by decide +kernel, by decide +kernel⟩

private theorem untouched {u : Mem} (frame : Preserved layout bases seeded.mem u) :
    u.loadLE 1 3 2 = some 513 ∧ u.hasPoison 1 3 2 = false := by
  have intact := frame.keep 1 3 2 (by
    intro c hc
    simp [layout] at hc
    subst c
    right; right; decide +kernel)
  exact intact

private def link (n : String) := if n = "update" then some good else none

private theorem bound : Bound layout bases good (entryState good [ptrOf 1 1] seeded) := by
  refine ⟨?_, ?_⟩
  · intro n w h
    contradiction
  · intro key hk
    simp [layout] at hk
    subst key
    exact ⟨by decide +kernel, rfl, by decide +kernel, rfl⟩

example : ∃ depth, Call.Body link (Call.linked link (fun _ _ => seeded) (depth + 1))
    seeded [⟨some "v", .call actual⟩] (fun t => t.mem.loadLE 1 3 2 = some 513) ∧
    Call.Wp link (Call.linked link (fun _ _ => seeded) depth) good good.blocks.length
      (entryState good [ptrOf 1 1] seeded) "entry"
      (fun t v => Preserved layout bases seeded.mem t.mem ∧
        ∃ u, Call.receive { seeded with mem := t.mem } (some "v") actual.ret v = some u ∧
          u.mem.loadLE 1 3 2 = some 513) := by
  have use : FieldCall [] layout good (some "v") actual :=
    fieldCall (by decide +kernel) rfl rfl rfl rfl (by decide +kernel)
  obtain ⟨depth, run⟩ := use link (fun _ _ => seeded) seeded [ptrOf 1 1] bases
    (by intro n g h; contradiction) rfl rfl rfl input bound
  obtain ⟨saved, updated⟩ := run [] (fun t => t.mem.loadLE 1 3 2 = some 513)
  exact ⟨depth, saved (fun _ _ => rfl), updated (fun _ _ fr _ => (untouched fr).1)⟩

/- Read the output of the invoked function from its returned memory.
The saved caller has no bytes at this offset. -/
example : seeded.mem.loadLE 1 5 2 = none := by decide +kernel

example : ∃ depth, Call.Wp link (Call.linked link (fun _ _ => seeded) depth)
    good good.blocks.length (entryState good [ptrOf 1 1] seeded) "entry"
    (fun t v => Reader.Fields.Written layout bases seeded.mem t.mem ∧
      ∃ u, Call.receive { seeded with mem := t.mem } (some "v") actual.ret v = some u ∧
        (u.mem.loadLE 1 5 2).isSome = true ∧ u.mem.hasPoison 1 5 2 = false) := by
  have cert : ClosedForProperty [] layout good := closeWhole (by decide +kernel)
  have use : FieldCallWith (Reader.Fields.Written layout) [] layout good (some "v") actual :=
    fieldCallWith cert.1 rfl rfl rfl rfl (by decide +kernel)
  obtain ⟨depth, run⟩ := use link (fun _ _ => seeded) seeded [ptrOf 1 1] bases
    (by intro n g h; contradiction) rfl rfl rfl input bound
  refine ⟨depth, (run [] (fun u =>
    (u.mem.loadLE 1 5 2).isSome = true ∧ u.mem.hasPoison 1 5 2 = false)).2 ?_⟩
  rintro m x ⟨_, c, member, _, _, value, load, clean, _⟩ _
  simp only [layout, List.mem_singleton] at member
  subst c
  exact ⟨Option.isSome_iff_exists.mpr ⟨value, load⟩, clean⟩

example : ¬ Inputs { layout with roots := [root, ("q", false)] } bases caller.mem := by
  intro h
  exact h.distinct root (by simp) ("q", false) (by simp) (by decide +kernel) rfl

example : check [] layout (update []) = false := by decide +kernel
example : check [] layout (update [write 3, write (-1)]) = false := by decide +kernel
example : check [] { layout with inputs := [src, ⟨⟨root, 3⟩, 16⟩] } good = false := by
  decide +kernel
example : check [] { layout with writes := [] } good = false := by decide +kernel
example : check [] { layout with offsets := [dst.toLocation] } good = false := by decide +kernel

/- The high bits of a private address are part of the comparison.
A signed decrement is safe only after bounding the loaded value. -/
private def compareAndAdd (bounded : Bool) (fl : Flags) : Fn :=
  ⟨"compare", [("p", .ptr)], .i 16, [
    ⟨"entry", [⟨some "c", .icmp .eq .ptr (.reg "p") .null⟩],
      .cbr (.reg "c") "zero" "read"⟩,
    ⟨"zero", [], .ret (some (.int 16 0))⟩,
    ⟨"read", [
      ⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 2⟩]⟩,
      ⟨some "x", .load (.i 16) (.reg "q") 1⟩,
      ⟨some "low", .binop .and {} 16 (.reg "x") (.int 16 31)⟩,
      ⟨some "z", .binop .add fl 16 (.reg (if bounded then "low" else "x")) (.int 16 (-1))⟩],
      .ret (some (.reg "z"))⟩], false⟩

example : check [] layout (compareAndAdd true { nsw := true }) = true := by decide +kernel
example : check [] layout (compareAndAdd false { nsw := true }) = false := by decide +kernel
example : check [] layout (compareAndAdd true { nuw := true }) = false := by decide +kernel

end Mutable
