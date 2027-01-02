import Solver.Certificate.InductiveBound

open Klean.Llvm Solver.Certificate

-- One entry visit followed by at most two visits on the back edge.
-- The guard refines q to [1,25] there and to zero on exit.
private def digits (divisor : Int) : Fn :=
  { name := "digits", params := [("input", .i 64)], ret := .i 8, blocks := [
    ⟨"entry", [⟨some "seed", .trunc 64 8 (.reg "input")⟩], .br "loop"⟩,
    ⟨"loop", [
      ⟨some "i", .phi (.i 8) [(.reg "seed", "entry"), (.reg "q", "loop")]⟩,
      ⟨some "q", .binop .udiv {} 8 (.reg "i") (.int 8 divisor)⟩,
      ⟨some "again", .icmp .ne 8 (.reg "q") (.int 8 0)⟩],
      .cbr (.reg "again") "loop" "exit"⟩,
    ⟨"exit", [], .ret (some (.reg "q"))⟩] }

private def rows (dest split : Nat) : InductiveBound.Table := #[
  ⟨⟨"", "entry", [("input", none)]⟩, 15, 1, 0, none⟩,
  ⟨⟨"entry", "loop", [("seed", some ⟨0, 255⟩)]⟩, 13, dest, 3, none⟩,
  ⟨⟨"loop", "loop", [("q", some ⟨1, 25⟩)]⟩, 9, 2, 3, some ("q", [split])⟩,
  ⟨⟨"loop", "exit", [("q", some ⟨0, 0⟩)]⟩, 1, 0, 0, none⟩]

example : LoopBound.Verified (digits 10) 15 :=
  InductiveBound.verified (rows := rows 2 3) (by decide +kernel)

-- Wrong predecessor, missing row, uncovered band, insufficient budget,
-- and a recurrence with no strict drop all fail independently.
example : InductiveBound.check (digits 10) (rows 1 3) 15 = false := by decide +kernel
example : InductiveBound.check (digits 10) (rows 4 3) 15 = false := by decide +kernel
example : InductiveBound.check (digits 10) (rows 2 2) 15 = false := by decide +kernel
example : InductiveBound.check (digits 10) (rows 2 3) 14 = false := by decide +kernel
example : InductiveBound.check (digits 1) (rows 2 3) 15 = false := by decide +kernel

-- Older unordered certificates can offer more than one invariant per edge.
example : Reduced.edge #[⟨"z", "l", []⟩, ⟨"a", "l", [("missing", none)]⟩,
    ⟨"a", "l", []⟩] "a" "l" [] = true := by decide +kernel

open InductiveBound.Linear

-- Pay the first traversal separately. Rows 3 and 5 then carry the
-- concrete rank through the header phi and the guarded latch.
private def counter (op : BinOp) (fl : Flags) (step : Int) (q : IcmpPred)
    (limit : Int) (back : String := "next") (cond : String := "again") : Fn :=
  { name := "counter", params := [], ret := .i 8, blocks := [
    ⟨"entry", [], .br "head"⟩,
    ⟨"head", [⟨some "i", .phi (.i 8) [(.int 8 8, "entry"), (.reg back, "body")]⟩], .br "body"⟩,
    ⟨"body", [
      ⟨some "next", .binop op fl 8 (.reg "i") (.int 8 step)⟩,
      ⟨some "again", .icmp q 8 (.reg "next") (.int 8 limit)⟩],
      .cbr (.reg cond) "head" "exit"⟩,
    ⟨"exit", [], .ret (some (.reg "next"))⟩] }

private def plan (k : Direction) : Plan := #[
  ⟨"", "entry", 1292, 0, "", 0, 0, 0, 1, 0, []⟩,
  ⟨"entry", "head", 1291, 0, "", 0, 0, 0, 2, 0, []⟩,
  ⟨"head", "body", 1289, 0, "", 0, 0, 0, 3, 4, []⟩,
  ⟨"body", "head", 6, 5, "next", 8, k, 0, 5, 0, []⟩,
  ⟨"body", "exit", 1, 0, "", 0, 0, 0, 0, 0, []⟩,
  ⟨"head", "body", 4, 5, "i", 8, k, 0, 3, 4, []⟩]

example : LoopBound.Verified (counter .add {nuw := true} 1 .ult 20) 1292 :=
  verified (a := plan 0) (by decide +kernel)
example : LoopBound.Verified (counter .sub {} 1 .ne 0) 1292 :=
  verified (a := plan 1) (by decide +kernel)
example : LoopBound.Verified (counter .add {} (-4) .ugt 3) 1292 :=
  verified (a := plan 4) (by decide +kernel)

-- The signed variant uses the actual nsw flag and the signed direction.
-- Overflow can fault on a poisoned branch, so this is a step bound only.
example : LoopBound.Verified (counter .add {nsw := true} 1 .slt 20) 1292 :=
  verified (a := plan (.signed true)) (by decide +kernel)
example : LoopBound.Verified (counter .add {nsw := true} (-2) .ne 0) 1292 :=
  verified (a := plan (.signed false)) (by decide +kernel)
example : check (counter .add {} 2 .ne 9) (plan (.signed true)) 1292 = false :=
  by decide +kernel
example : check (counter .add {nsw := true} (-2) .ne 0) (plan (.signed true)) 1292 = false :=
  by decide +kernel

-- Even steps cannot hit an odd target. A missing guard, a stale phi
-- input, a zero increment and a short stride guard each invalidate replay.
example : check (counter .add {} 2 .ne 9) (plan 0) 1292 = false := by decide +kernel
example : check (counter .sub {} 1 .ne 0 "next" "i") (plan 1) 1292 = false := by decide +kernel
example : check (counter .sub {} 1 .ne 0 "i") (plan 1) 1292 = false := by decide +kernel
example : check (counter .add {nuw := true} 0 .ult 20) (plan 0) 1292 = false := by decide +kernel
example : check (counter .sub {} 4 .ugt 2) (plan 4) 1292 = false := by decide +kernel
example : check (counter .sub {} 1 .ne 0) (plan 1) 1291 = false := by decide +kernel

example : LoopBound.Verified (counter .sub {} 4 .sgt 3) 1292 :=
  verified (a := plan 4) (by decide +kernel)
example : check (counter .sub {} 4 .sge 3) (plan 4) 1292 = false := by decide +kernel

-- The inner axis is reset on every outer trip. Repeating either old
-- counter instead would make a reachable cycle with no progress.
private def nested (outer inner : String) (stride : Int := 1) : Fn :=
  { name := "nested", params := [], ret := .void, blocks := [
    ⟨"entry", [], .br "outer"⟩,
    ⟨"outer", [⟨some "i", .phi (.i 8) [(.int 8 0, "entry"), (.reg outer, "latch")]⟩], .br "inner"⟩,
    ⟨"inner", [
      ⟨some "j", .phi (.i 8) [(.int 8 4, "outer"), (.reg inner, "inner")]⟩,
      ⟨some "dec", .binop .sub {} 8 (.reg "j") (.int 8 stride)⟩,
      ⟨some "again", .icmp .ne 8 (.reg "dec") (.int 8 0)⟩],
      .cbr (.reg "again") "inner" "latch"⟩,
    ⟨"latch", [
      ⟨some "inc", .binop .add {nuw := true} 8 (.reg "i") (.int 8 1)⟩,
      ⟨some "more", .icmp .ult 8 (.reg "inc") (.int 8 8)⟩],
      .cbr (.reg "more") "outer" "exit"⟩,
    ⟨"exit", [], .ret none⟩] }

private def pairPlan (scale : Nat) : Plan := #[
  ⟨"", "entry", 267548, 0, "", 0, 0, 0, 1, 0, []⟩,
  ⟨"entry", "outer", 267547, 0, "", 0, 0, 0, 2, 0, []⟩,
  ⟨"outer", "inner", 267545, 0, "", 0, 0, 0, 3, 4, []⟩,
  ⟨"inner", "inner", 266517, 4, "dec", 8, 1, 1, 3, 4, []⟩,
  ⟨"inner", "latch", 266513, 0, "", 0, 0, 0, 5, 6, []⟩,
  ⟨"latch", "outer", 1038, 0, "", 0, 0, 0, 7, 0, [⟨scale, "inc", 8, 0, 0⟩]⟩,
  ⟨"latch", "exit", 1, 0, "", 0, 0, 0, 0, 0, []⟩,
  ⟨"outer", "inner", 1036, 0, "", 0, 0, 0, 8, 9, [⟨scale, "i", 8, 0, 0⟩]⟩,
  ⟨"inner", "inner", 8, 4, "dec", 8, 1, 1, 8, 9, [⟨scale, "i", 8, 0, 0⟩]⟩,
  ⟨"inner", "latch", 4, 0, "", 0, 0, 0, 5, 6, [⟨scale, "i", 8, 0, 0⟩]⟩]

example : LoopBound.Verified (nested "inc" "dec") 267548 :=
  verified (a := pairPlan 1037) (by decide +kernel)
example : check (nested "i" "dec") (pairPlan 1037) 267548 = false := by decide +kernel
example : check (nested "inc" "j") (pairPlan 1037) 267548 = false := by decide +kernel
example : check (nested "inc" "dec" 0) (pairPlan 1037) 267548 = false := by decide +kernel
example : check (nested "inc" "dec") (pairPlan 1036) 267548 = false := by decide +kernel

private def single (ty : Ty) (first second : Stmt) (guard : Instr) : Fn :=
  { name := "single", params := [("p", ty), ("n", .i 64)], ret := .void, blocks := [
    ⟨"entry", [], .br "loop"⟩,
    ⟨"loop", [⟨some "x", .phi ty [(.reg "p", "entry"), (.reg "next", "loop")]⟩,
      first, second, ⟨some "more", guard⟩], .cbr (.reg "more") "loop" "exit"⟩,
    ⟨"exit", [], .ret none⟩] }

private def limit : Nat := 5 * 2^64 + 12
private def one (k : Direction) : Plan := #[
  ⟨"", "entry", limit, 0, "", 0, 0, 0, 1, 0, []⟩,
  ⟨"entry", "loop", limit-1, 0, "", 0, 0, 0, 2, 3, []⟩,
  ⟨"loop", "loop", 6, 5, "next", 64, k, 1, 2, 3, []⟩,
  ⟨"loop", "exit", 1, 0, "", 0, 0, 0, 0, 0, []⟩]

private def walk (stride : Int) (src : String) (stop : Val) :=
  single .ptr ⟨some "next", .gep (.i 8) (.reg "x") [⟨.i 64, .int 64 stride⟩]⟩
    ⟨some "off", .ptrtoint 64 (.reg src)⟩ (.icmp .ult 64 (.reg "off") stop)

example : LoopBound.Verified (walk 1 "x" (.reg "n")) limit :=
  verified (a := one 0) (by decide +kernel)
example : LoopBound.Verified (walk 4 "x" (.int 64 1024)) limit :=
  verified (a := one 0) (by decide +kernel)
-- A different address or a stride that could wrap invalidates the proof.
example : check (walk 1 "p" (.reg "n")) (one 0) limit = false := by decide +kernel
example : check (walk 2 "x" (.int 64 (-1))) (one 0) limit = false := by decide +kernel

-- The address is consumed on each trip. Only the true arm returns
-- the advanced pointer. Choosing the old word on wrap would let it spin.
private def checkedWalk (pred : IcmpPred) (fallback : Val) (addr : String) : Fn :=
  { name := "walk", params := [("p", .ptr)], ret := .void, blocks := [
    ⟨"entry", [], .br "loop"⟩,
    ⟨"loop", [
      ⟨some "x", .phi .ptr [(.reg "p", "entry"), (.reg "next", "loop")]⟩,
      ⟨some "byte", .load (.i 8) (.reg addr) 1⟩,
      ⟨some "q", .gep (.i 8) (.reg "x") [⟨.i 64, .int 64 1⟩]⟩,
      ⟨some "lo", .ptrtoint 64 (.reg "x")⟩,
      ⟨some "hi", .ptrtoint 64 (.reg "q")⟩,
      ⟨some "ok", .icmp pred 64 (.reg "lo") (.reg "hi")⟩,
      ⟨some "next", .select (.reg "ok") .ptr (.reg "q") fallback⟩],
      .cbr (.reg "byte") "loop" "exit"⟩,
    ⟨"exit", [], .ret none⟩] }

private def checkedLimit := 8 * 2^64 + 18
private def checkedPlan : Plan := #[
  ⟨"", "entry", checkedLimit, 0, "", 0, 0, 0, 1, 0, []⟩,
  ⟨"entry", "loop", checkedLimit-1, 0, "", 0, 0, 0, 2, 3, []⟩,
  ⟨"loop", "loop", 9, 8, "next", 64, 0, 3, 2, 3, []⟩,
  ⟨"loop", "exit", 1, 0, "", 0, 0, 0, 0, 0, []⟩]

example : LoopBound.Verified (checkedWalk .ult .poison "x") checkedLimit :=
  verified (a := checkedPlan) (by decide +kernel)
example : check (checkedWalk .ule .poison "x") checkedPlan checkedLimit = false := by decide +kernel
example : check (checkedWalk .ult (.reg "x") "x") checkedPlan checkedLimit = false := by decide +kernel
example : check (checkedWalk .ult .poison "p") checkedPlan checkedLimit = false := by decide +kernel

-- The comparison operands are the two ptrtoint projections, not zero
-- extensions; a zero-extended spelling must invalidate the plan.
private def zextWalk : Fn :=
  { name := "walk", params := [("p", .ptr)], ret := .void, blocks := [
    ⟨"entry", [], .br "loop"⟩,
    ⟨"loop", [
      ⟨some "x", .phi .ptr [(.reg "p", "entry"), (.reg "next", "loop")]⟩,
      ⟨some "byte", .load (.i 8) (.reg "x") 1⟩,
      ⟨some "q", .gep (.i 8) (.reg "x") [⟨.i 64, .int 64 1⟩]⟩,
      ⟨some "lo", .zext 64 64 (.reg "x") false⟩,
      ⟨some "hi", .zext 64 64 (.reg "q") false⟩,
      ⟨some "ok", .icmp .ult 64 (.reg "lo") (.reg "hi")⟩,
      ⟨some "next", .select (.reg "ok") .ptr (.reg "q") .poison⟩],
      .cbr (.reg "byte") "loop" "exit"⟩,
    ⟨"exit", [], .ret none⟩] }
example : check zextWalk checkedPlan checkedLimit = false := by decide +kernel

-- A third axis must retain both enclosing registers across an inner step.
private def deep (middle : String) : Point :=
  ⟨"loop", "loop", 9, 8, "next", 64, 0, 3, 2, 3,
    [⟨4096, "outer", 8, 0, 0⟩, ⟨64, middle, 8, 0, 0⟩]⟩

example : lexPays (deep "mid") (deep "mid") (checkedWalk .ult .poison "x").blocks[1]!.body
    (some (.reg "byte", true)) = true := by decide +kernel
example : lexPays (deep "lo") (deep "lo") (checkedWalk .ult .poison "x").blocks[1]!.body
    (some (.reg "byte", true)) = false := by decide +kernel

private def clearBit (src : String) :=
  single (.i 64) ⟨some "dec", .binop .add {} 64 (.reg "x") (.int 64 (-1))⟩
    ⟨some "next", .binop .and {} 64 (.reg src) (.reg "x")⟩
    (.icmp .ne 64 (.reg "next") (.int 64 0))

example : LoopBound.Verified (clearBit "dec") limit :=
  verified (a := one 1) (by decide +kernel)
example : check (clearBit "x") (one 1) limit = false := by decide +kernel

private def withCall (callee : Callee) (dst : String) :=
  single (.i 64) ⟨some "next", .binop .lshr {} 64 (.reg "x") (.int 64 1)⟩
    ⟨some dst, .call ⟨callee, [], some (.i 64), false⟩⟩
    (.icmp .ne 64 (.reg "next") (.int 64 0))

example : LoopBound.Responding (withCall (.fn "f") "v") limit :=
  responding_sound (a := one 1) (by decide +kernel)
example : check (withCall (.fn "f") "v") (one 1) limit = false := by decide +kernel
example : responding (withCall (.fn "f") "next") (one 1) limit = false := by decide +kernel
example : responding (withCall (.indirect (.reg "f")) "v") (one 1) limit = false := by decide +kernel

-- The end can be an arbitrary displacement from the base, but it must
-- be derived from that base. A two-byte step can miss an odd end.
private def rangeWalk (base : String) (stride : Int) (back : String := "next") : Fn :=
  { name := "rangeWalk", params := [("p", .ptr), ("q", .ptr), ("n", .i 64)],
    ret := .void, blocks := [
      ⟨"entry", [⟨some "end", .gep (.i 8) (.reg base) [⟨.i 64, .reg "n"⟩]⟩], .br "head"⟩,
      ⟨"head", [
        ⟨some "cur", .phi .ptr [(.reg "p", "entry"), (.reg back, "body")]⟩,
        ⟨some "done", .icmp .eq .ptr (.reg "cur") (.reg "end")⟩],
        .cbr (.reg "done") "exit" "body"⟩,
      ⟨"body", [⟨some "next", .gep (.i 8) (.reg "cur") [⟨.i 64, .int 64 stride⟩]⟩],
        .br "head"⟩,
      ⟨"exit", [], .ret none⟩] }

private def walkPlan : Walk.Plan := ⟨"head", "body", "exit", "p", "end", "cur", "next", 0, 0⟩
private def walkLimit := 5 * (2^64 + 1) + 3

example : LoopBound.Verified (rangeWalk "p" 1) walkLimit :=
  Walk.verified (w := walkPlan) (by decide +kernel)
example : Walk.check (rangeWalk "q" 1) walkPlan walkLimit = false := by decide +kernel
example : Walk.check (rangeWalk "p" 2) walkPlan walkLimit = false := by decide +kernel
example : Walk.check (rangeWalk "p" 0) walkPlan walkLimit = false := by decide +kernel
example : Walk.check (rangeWalk "p" 1 "cur") walkPlan walkLimit = false := by decide +kernel
example : Walk.check (rangeWalk "p" 1) walkPlan (walkLimit - 1) = false := by decide +kernel

-- Both arms must pay for the same decrease. The bypass arm instead
-- carries the original word back to the header indefinitely.
private def diamond (right : String) (stride : Int) (fork : Term) : Fn :=
  { name := "diamond", params := [("cond", .i 1)], ret := .void, blocks := [
    ⟨"entry", [], .br "head"⟩,
    ⟨"head", [
      ⟨some "i", .phi (.i 8) ([(.int 8 7, "entry"), (.reg "next", "join")] ++
        if right = "head" then [(.reg "i", "right")] else [])⟩,
      ⟨some "more", .icmp .ne 8 (.reg "i") (.int 8 0)⟩],
      .cbr (.reg "more") "fork" "exit"⟩,
    ⟨"fork", [], fork⟩, ⟨"left", [], .br "join"⟩, ⟨"right", [], .br right⟩,
    ⟨"join", [⟨some "next", .binop .sub {} 8 (.reg "i") (.int 8 stride)⟩], .br "head"⟩,
    ⟨"exit", [], .ret none⟩] }

private def diamondPlan : Plan := #[
  ⟨"", "entry", 2064, 0, "", 0, 0, 0, 1, 0, []⟩,
  ⟨"entry", "head", 2063, 0, "", 0, 0, 0, 2, 3, []⟩,
  ⟨"head", "fork", 2060, 0, "", 0, 0, 0, 4, 5, []⟩,
  ⟨"head", "exit", 1, 0, "", 0, 0, 0, 0, 0, []⟩,
  ⟨"fork", "left", 2059, 0, "", 0, 0, 0, 6, 0, []⟩,
  ⟨"fork", "right", 2059, 0, "", 0, 0, 0, 7, 0, []⟩,
  ⟨"left", "join", 2058, 0, "", 0, 0, 0, 8, 0, []⟩,
  ⟨"right", "join", 2058, 0, "", 0, 0, 0, 8, 0, []⟩,
  ⟨"join", "head", 8, 8, "next", 8, .down 0, 0, 9, 3, []⟩,
  ⟨"head", "fork", 5, 8, "i", 8, 1, 0, 10, 11, []⟩,
  ⟨"fork", "left", 4, 8, "i", 8, 1, 0, 12, 0, []⟩,
  ⟨"fork", "right", 4, 8, "i", 8, 1, 0, 13, 0, []⟩,
  ⟨"left", "join", 3, 8, "i", 8, 1, 0, 8, 0, []⟩,
  ⟨"right", "join", 3, 8, "i", 8, 1, 0, 8, 0, []⟩]

private def forkTerm := Term.cbr (.reg "cond") "left" "right"
example : LoopBound.Verified (diamond "join" 1 forkTerm) 2064 :=
  verified (a := diamondPlan) (by decide +kernel)
example : check (diamond "head" 1 forkTerm) diamondPlan 2064 = false := by decide +kernel
example : check (diamond "join" 2 forkTerm) diamondPlan 2064 = false := by decide +kernel
private def switchPlan := (diamondPlan.set! 2
  ⟨"head", "fork", 2060, 0, "", 0, 0, 0, 5 + 14 * 4, 0, []⟩).set! 9
  ⟨"head", "fork", 5, 8, "i", 8, 1, 0, 11 + 14 * 10, 0, []⟩
example : check (diamond "join" 1 (.switch (.reg "i") "right" [⟨1, "left"⟩]))
    switchPlan 2064 = true := by decide +kernel
example : check (diamond "join" 1 (.switch (.reg "i") "fork" [⟨1, "left"⟩]))
    switchPlan 2064 = false := by decide +kernel

-- A short-circuit branch proves a positive floor only when the
-- continued side forces the comparison through both operations.
private def combined (op : BinOp) : List Stmt := [
  ⟨some "more", .icmp .ne 8 (.reg "i") (.int 8 0)⟩,
  ⟨some "go", .select (.reg "cond") (.i 1) (.reg "more") (.int 1 0)⟩,
  ⟨some "ok", .binop op {} 1 (.reg "cond") (.reg "go")⟩]

example : guarded (diamondPlan[9]'(by decide)) (combined .and) (some (.reg "ok", true)) = true :=
  by decide +kernel
example : guarded (diamondPlan[9]'(by decide)) (combined .or) (some (.reg "ok", true)) = false :=
  by decide +kernel

-- Shared operands are expanded once per prefix. A search that follows
-- every path needs at least 2^64 visits on either rejected block below.
private def shared (key : String) (links : List Stmt) : List Stmt :=
  ⟨some "a", .icmp .ne 8 (.reg key) (.int 8 0)⟩ :: (List.replicate 64 links).flatten

private def both (dst lhs rhs : String) : Stmt := ⟨some dst, .binop .and {} 1 (.reg lhs) (.reg rhs)⟩
private def chain := [both "b" "a" "a", both "a" "b" "b"]
private def diamonds := [both "b" "a" "a", both "c" "a" "a", both "a" "b" "c"]

example : guarded (diamondPlan[9]'(by decide)) (shared "j" chain) (some (.reg "a", true)) = false :=
  by decide +kernel
example : guarded (diamondPlan[9]'(by decide)) (shared "j" diamonds) (some (.reg "a", true)) = false :=
  by decide +kernel
example : guarded (diamondPlan[9]'(by decide)) (shared "i" chain) (some (.reg "a", true)) = true :=
  by decide +kernel
example : guarded (diamondPlan[9]'(by decide)) (shared "i" diamonds) (some (.reg "a", true)) = true :=
  by decide +kernel
-- A later write to the ranked register invalidates the shared comparison.
example : guarded (diamondPlan[9]'(by decide))
    (shared "i" diamonds ++ [⟨some "i", .binop .add {} 8 (.reg "i") (.int 8 1)⟩])
    (some (.reg "a", true)) = false := by decide +kernel

-- A prefix call does not make a cycle external, and it still prevents
-- the stronger whole-function internal classification.
private def prefixCall : Fn :=
  let fn := nested "inc" "dec"
  {fn with blocks := ⟨"entry", [⟨none, .call ⟨.fn "visit", [], none, false⟩⟩],
    .br "outer"⟩ :: fn.blocks.drop 1}

example : Cutpoint.internalBody prefixCall = false := by decide +kernel
example : LoopBound.LocalCycles prefixCall :=
  LoopBound.localCycles_of_check (levels := [("entry", 1)]) (by decide +kernel)
example : LoopBound.checkCycles prefixCall [] = false := by decide +kernel

-- A call on a self-edge cannot be assigned an acyclic level.
example : LoopBound.checkCycles (withCall (.fn "f") "v") [("entry", 2), ("loop", 1)] = false :=
  by decide +kernel
example : LoopBound.LocalCycles (nested "inc" "dec") :=
  LoopBound.localCycles_of_check (levels := []) (by decide +kernel)

-- Increment through the all-ones boundary. Either a moving target or
-- an even stride would invalidate the modular distance argument.
private def toEnd (stride : Int) (dst : String) :=
  single (.i 64) ⟨some "next", .binop .add {} 64 (.reg "x") (.int 64 stride)⟩
    ⟨some dst, .zext 64 64 (.reg "next") false⟩ (.icmp .ne 64 (.reg "next") (.reg "n"))

example : LoopBound.Verified (toEnd 1 "copy") limit :=
  verified (a := one (.distance "n")) (by decide +kernel)
example : check (toEnd 2 "copy") (one (.distance "n")) limit = false := by decide +kernel
example : check (toEnd 1 "n") (one (.distance "n")) limit = false := by decide +kernel
example : check (toEnd 1 "copy") (one (.distance "p")) limit = false := by decide +kernel
example : distanceRank 8 (some (.word 0)) (some (.word 1)) <
    distanceRank 8 (some (.word 255)) (some (.word 1)) := by decide +kernel

example : LoopBound.Verified (counter .udiv {} 10 .ne 0) 1292 :=
  verified (a := plan 1) (by decide +kernel)
example : check (counter .udiv {} 1 .ne 0) (plan 1) 1292 = false := by decide +kernel

private def leaf (term : Term) : Fn :=
  { name := "f", params := [], ret := .i 64, blocks := [⟨"entry", [], term⟩] }

private def leafPlan : Plan := #[⟨"", "entry", 1, 0, "", 0, 0, 0, 0, 0, []⟩]

example : LoopBound.Direct.Verified (withCall (.fn "f") "v")
    (leaf (.ret (some (.int 64 3)))) (limit * 3) :=
  LoopBound.Direct.verified (cost := 1)
    (responding_sound (a := one 1) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (directEntry (a := leafPlan) (by decide +kernel))

-- A caller-only bound says nothing about a spinning or missing callee.
example : tableOK (leaf (.br "entry")) leafPlan 1 = false := by decide +kernel
example : LoopBound.Direct.boundTo (withCall (.fn "other") "v") (leaf (.ret none)) = false :=
  by decide +kernel

-- A transitive receipt needs the caller to receive the callee's exact value.
private def returning (ret : Ty) (call : Ty) : Fn × Fn :=
  ({ name := "observe", params := [], ret := .i 64, blocks := [
      ⟨"entry", [⟨some "v", .call ⟨.fn "f", [], some call, false⟩⟩,
        ⟨some "t", .icmp .eq 64 (.reg "v") (.int 64 3)⟩], .cbr (.reg "t") "yes" "no"⟩,
      ⟨"yes", [], .ret (some (.reg "v"))⟩,
      ⟨"no", [], .ret (some (.int 64 0))⟩] },
   { name := "f", params := [], ret := ret, blocks := [⟨"entry", [], .ret (some (.int 64 3))⟩] })

private def bound (pair : Fn × Fn) : Bool := LoopBound.Direct.boundTo pair.1 pair.2

example : bound (returning (.i 64) (.i 64)) = true := by decide +kernel
example : bound (returning (.i 128) (.i 64)) = false := by decide +kernel
example : bound (returning (.i 128) (.i 128)) = false := by decide +kernel
example : bound (returning (.i 32) (.i 64)) = false := by decide +kernel
example : bound (returning .ptr (.i 64)) = false := by decide +kernel
example : bound (returning .void (.i 64)) = false := by decide +kernel

-- One prefix stops inside the callee. Another pops, takes the branch that
-- reads the returned word, and returns it after three counted steps.
example (rt : Rt) : ∃ f k,
    Effect.enter (returning (.i 64) (.i 64)).1 [] rt = some (.running f) ∧
    Effect.next (fun _ _ _ => none) f = .vis (.call "f") k ∧
    LoopBound.Direct.Prefix (returning (.i 64) (.i 64)).2 (.running f) 1 ∧
    LoopBound.Direct.Prefix (returning (.i 64) (.i 64)).2 (.running f) 6 ∧
    LoopBound.Direct.Steps (k (.word 3)) 3 (.halted (.word 3)) := by
  let leaf := (returning (.i 64) (.i 64)).2
  let caller := (returning (.i 64) (.i 64)).1
  let frame : Effect.Frame :=
    ⟨caller, caller.blocks.head (by decide), Klean.Llvm.entryState caller [] rt⟩
  obtain ⟨k, call, resumed⟩ := LoopBound.Direct.resume_word (leaf := leaf) (f := frame)
    (fun _ _ _ => none) (w := 3) (b := 64) rfl rfl rfl rfl rfl (by decide)
  refine ⟨frame, ?_⟩
  have entry : Effect.enter leaf [] rt = some (.running
    ⟨leaf, ⟨"entry", [], .ret (some (.int 64 3))⟩, Klean.Llvm.entryState leaf [] rt⟩) := rfl
  have ret : LoopBound.Direct.Steps (.running
      ⟨leaf, ⟨"entry", [], .ret (some (.int 64 3))⟩, Klean.Llvm.entryState leaf [] rt⟩)
      1 (.halted (.word 3)) := .step (.ret (fun _ _ _ => none) rfl) (.stop _)
  have branch : LoopBound.Direct.Steps (k (.word 3)) 3 (.halted (.word 3)) := by
    have word : Nat.toUInt64 3 = (3 : UInt64) := rfl
    rw [← word, resumed]
    exact .step (.tau (fun _ _ _ => none) rfl)
      (.step (.tau (fun _ _ _ => none) rfl) (.step (.ret (fun _ _ _ => none) rfl) (.stop _)))
  have after : LoopBound.Direct.Prefix leaf (k (.word 3)) 3 := by
    have word : Nat.toUInt64 3 = (3 : UInt64) := rfl
    rw [← word, resumed]
    exact .step (.tau (fun _ _ _ => none) rfl)
      (.step (.tau (fun _ _ _ => none) rfl) (.step (.ret (fun _ _ _ => none) rfl) (.stop _)))
  exact ⟨k, rfl, call, .push _ call entry (.stop _),
    .pop _ call entry ret (.inr rfl) after, branch⟩

open InductiveBound.Sentinel

private def buffer (bytes : List UInt8) : Mem :=
  ⟨2, [(1, { bytes, init := List.replicate bytes.length true })]⟩

-- A concrete initialized zero, including room for the post-load GEP.
example : terminated (buffer [23, 7, 0, 9]) [1] (ptrOf 1 0) 2 = true := by decide +kernel
example : terminated (buffer [23, 7, 8, 9]) [1] (ptrOf 1 0) 2 = false := by decide +kernel
example : terminated (buffer [23, 7, 0]) [1] (ptrOf 1 0) 2 = false := by decide +kernel
example : terminated (buffer [23, 7, 0, 9]) [] (ptrOf 1 0) 2 = false := by decide +kernel
example : terminated (buffer [23, 7, 0, 9]) [1] (ptrOf 1 0) 3 = false := by decide +kernel

-- No distance witnesses an unterminated span. The last byte cannot
-- even advance, and no earlier iteration sees the required zero.
example (n : Nat) : terminated (buffer [11, 19, 27]) [1] (ptrOf 1 0) n = false := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    cases n with
    | zero => decide +kernel
    | succ n =>
      cases n with
      | zero => decide +kernel
      | succ n => rfl

example : terminated ⟨2, [(1, { bytes := [0,0], init := [true,true], poison := [true,false] })]⟩
    [1] (ptrOf 1 0) 0 = false := by decide +kernel
example : terminated ⟨2, [(1, { bytes := [0,0], init := [false,true] })]⟩
    [1] (ptrOf 1 0) 0 = false := by decide +kernel

-- Reading from a computed address forces it to be concrete, even
-- though the loop branch only tests the unconstrained loaded byte.
private def addressLoop (flags : Flags) (ptr : String) :=
  single (.i 64) ⟨some "next", .binop .add flags 64 (.reg "x") (.int 64 1)⟩
    ⟨some "b", .load (.i 8) (.reg ptr) 0⟩ (.icmp .ne 8 (.reg "b") (.int 8 0))

example : LoopBound.Verified (addressLoop {nuw := true} "next") limit :=
  verified (a := one 0) (by decide +kernel)
example : check (addressLoop {} "next") (one 0) limit = false := by decide +kernel
example : check (addressLoop {nuw := true} "p") (one 0) limit = false := by decide +kernel
