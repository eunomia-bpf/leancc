import Solver.Certificate.LoopBound

/-! Negative soundness tests for `LoopBound.checkCycles`, which the
`InductiveBound` suite only probes through a call in a cycle. The
checker's escape hatch is narrow: an edge to an equal level is allowed
only when the *source* block is an internal body (local terminator,
local calls, no `extram`). A same-level edge out of a block with an
external call, an `extram`, or a `callbr` terminator is a real cycle
with no progress witness, and a descending level is a cycle by the
level order itself. Each rejection is paired with the untampered
acyclic or internal same-level form. -/

open Klean.Llvm Solver.Certificate

/-- One block that branches to itself, optionally with a body. -/
private def selfEdge (body : List Stmt) : Fn :=
  { name := "self", params := [], ret := .void, blocks := [⟨"entry", body, .br "entry"⟩] }

/-- An internal same-level self-edge is the checker's one allowed
cycle: an empty block is an internal body, so level 0 on both ends
checks. -/
example : LoopBound.checkCycles (selfEdge []) [("entry", 0)] = true := by decide +kernel
-- A scalar-intrinsic body stays internal, so the same level checks.
example : LoopBound.checkCycles
    (selfEdge [⟨some "v", .call ⟨.fn "llvm.abs.i32", [(.arg 0)], some (.i 32), false⟩⟩])
    [("entry", 0)] = true := by decide +kernel

-- An external call on the same-level edge is not an internal body:
-- the cycle can leave for a callee and never pay back.
example : LoopBound.checkCycles
    (selfEdge [⟨some "v", .call ⟨.fn "ext", [(.arg 0)], some (.i 32), false⟩⟩])
    [("entry", 0)] = false := by decide +kernel
-- An `extram` (fence, atomic) likewise makes the block non-internal.
example : LoopBound.checkCycles
    (selfEdge [⟨some "v", .extram "fence" 0 .undef .undef⟩]) [("entry", 0)] = false :=
  by decide +kernel
-- The same external call is fine on a strictly descending edge: the
-- level drops, so no internal-body exemption is needed.
example : LoopBound.checkCycles
    { name := "dropCall", params := [], ret := .void, blocks := [
      ⟨"entry", [⟨some "v", .call ⟨.fn "ext", [(.arg 0)], some (.i 32), false⟩⟩],
        .br "exit"⟩,
      ⟨"exit", [], .ret none⟩] }
    [("entry", 1), ("exit", 0)] = true := by decide +kernel
-- At equal levels the same descending-shaped block rejects again.
example : LoopBound.checkCycles
    { name := "dropCall", params := [], ret := .void, blocks := [
      ⟨"entry", [⟨some "v", .call ⟨.fn "ext", [(.arg 0)], some (.i 32), false⟩⟩],
        .br "exit"⟩,
      ⟨"exit", [], .ret none⟩] }
    [("entry", 0), ("exit", 0)] = false := by decide +kernel

-- A `callbr` terminator is not a local terminator, so a same-level
-- `callbr` self-edge rejects even with an empty body.
example : LoopBound.checkCycles
    { name := "cb", params := [], ret := .void, blocks := [
      ⟨"entry", [], .callbr ⟨.fn "ext", [], none, false⟩ "entry" []⟩] }
    [("entry", 0)] = false := by decide +kernel

/-- A two-block cycle: `entry` branches to `loop` and back. -/
private def twoCycle : Fn :=
  { name := "two", params := [], ret := .void, blocks := [
      ⟨"entry", [], .br "loop"⟩, ⟨"loop", [], .br "entry"⟩] }

-- Strictly descending levels around the cycle are impossible: one edge
-- must go up, and the up edge rejects regardless of the body.
example : LoopBound.checkCycles twoCycle [("entry", 1), ("loop", 0)] = false :=
  by decide +kernel
example : LoopBound.checkCycles twoCycle [("entry", 0), ("loop", 1)] = false :=
  by decide +kernel
-- Equal levels check only because both blocks are internal bodies;
-- replacing one block's body with an external call breaks the edge
-- out of that block.
example : LoopBound.checkCycles twoCycle [("entry", 0), ("loop", 0)] = true :=
  by decide +kernel
example : LoopBound.checkCycles
    { twoCycle with blocks := [⟨"entry", [], .br "loop"⟩,
      ⟨"loop", [⟨some "v", .call ⟨.fn "ext", [], some (.i 32), false⟩⟩], .br "entry"⟩] }
    [("entry", 0), ("loop", 0)] = false := by decide +kernel

-- An unlisted block defaults to level 0: `entry` at level 1 descending
-- into an unlisted `exit` checks, but an unlisted source at level 0
-- branching to a listed block at level 1 rejects on the up edge.
private def drop : Fn :=
  { name := "drop", params := [], ret := .void, blocks := [
      ⟨"entry", [], .br "exit"⟩, ⟨"exit", [], .ret none⟩] }
example : LoopBound.checkCycles drop [("entry", 1)] = true := by decide +kernel
example : LoopBound.checkCycles drop [("exit", 1)] = false := by decide +kernel
-- The empty level table puts every block at 0, so the acyclic `drop`
-- checks (equal levels, internal bodies) while `twoCycle` does too.
example : LoopBound.checkCycles drop [] = true := by decide +kernel
example : LoopBound.checkCycles twoCycle [] = true := by decide +kernel
