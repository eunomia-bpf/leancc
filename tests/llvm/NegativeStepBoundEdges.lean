import Solver.Flow.StepBound

/-! Negative soundness tests for `StepBound.check`'s *edges*, which the
other suites do not pin: rank shifts and the entry limit are covered by
`test_negative_step_bound_ranks.py`, and the returning mode by
`StepBoundReturning.lean`, but an edge is a comparison between the
*successor's* cost and the *source's* credit, so a tampered body length
or a swapped rank pairing rejects even when every individual rank still
looks plausible. Each rejection is paired with the untampered chain. -/

open Klean.Llvm Solver.EndToEnd.StepBound

/-- A two-block chain: entry computes one word and branches to `next`,
which returns it. Cost of a block is `body.length + 1 + credit`. -/
private def chain (entryBody nextBody : List Stmt) : Fn :=
  { name := "chain", params := [("x", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", entryBody, .br "next"⟩,
      ⟨"next", nextBody, .ret (some (.reg "y"))⟩] }

private def one : Stmt := ⟨some "y", .binop .add {} 32 (.arg 0) (.int 32 1)⟩
private def two : Stmt := ⟨some "z", .binop .mul {} 32 (.reg "y") (.int 32 2)⟩

/-- Honest ranks: `next` costs 1 + 1 + 0 = 2, so `entry` needs credit 2
and costs 1 + 1 + 2 = 4, which is the limit. -/
private def honest : Fn := chain [one] [one]
example : check honest [("entry", 2)] 4 = true := by decide +kernel

-- Raising the successor's credit alone breaks the entry edge: `next`
-- now costs 3, above `entry`'s credit 2, even though the limit still
-- matches entry's own cost.
example : check honest [("entry", 2), ("next", 1)] 4 = false := by decide +kernel
-- A rank for a block the function does not have is inert in `lookup`,
-- but inventing one for `next` at 0 still leaves the edge intact only
-- if the credit is truly 0; the untampered form above pins that.
example : check honest [("entry", 2), ("ghost", 1)] 4 = true := by decide +kernel

-- Swapping the two credits makes `entry` cheap and `next` expensive:
-- the entry edge fails before the limit is ever consulted.
example : check (chain [one] [one]) [("entry", 0), ("next", 2)] 4 = false :=
  by decide +kernel

-- Growing the successor's body by one statement raises its cost by one
-- without touching any rank: the same ranks now reject. Shrinking the
-- entry body lowers its cost below the limit and rejects instead.
example : check (chain [one] [one, two]) [("entry", 2)] 4 = false :=
  by decide +kernel
example : check (chain [] [one]) [("entry", 2)] 4 = false := by decide +kernel

-- An edge to a missing block cannot be priced, so the chain rejects
-- even with the honest ranks and limit.
example : check { honest with blocks := [⟨"entry", [one], .br "missing"⟩,
    ⟨"next", [one], .ret (some (.reg "y"))⟩] } [("entry", 2)] 4 = false :=
  by decide +kernel

-- A self-branching block never drops its credit: no finite rank makes
-- `cost ≤ credit` on its own edge, so the spinning block rejects at
-- every rank, unlike the acyclic `calling` case in StepBoundReturning.
private def spin : Fn :=
  { name := "spin", params := [], ret := .void, blocks := [⟨"entry", [], .br "entry"⟩] }
example : check spin [("entry", 1)] 2 = false := by decide +kernel
example : check spin [] 1 = false := by decide +kernel

-- A diamond: both arms must fit under the entry credit, so pricing
-- only the shorter arm still rejects.
private def diamond : Fn :=
  { name := "diamond", params := [("x", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [⟨some "c", .icmp .ult 32 (.arg 0) (.int 32 1)⟩],
        .cbr (.reg "c") "long" "short"⟩,
      ⟨"long", [one, two], .ret (some (.reg "z"))⟩,
      ⟨"short", [], .ret (some (.arg 0))⟩] }
-- `long` costs 2 + 1 = 3 and `short` costs 0 + 1 = 1; entry credit 3
-- covers both and entry costs 1 + 1 + 3 = 5.
example : check diamond [("entry", 3)] 5 = true := by decide +kernel
-- Credit 1 covers the short arm only.
example : check diamond [("entry", 1)] 3 = false := by decide +kernel
-- Giving the long arm its own credit raises its cost above entry's.
example : check diamond [("entry", 3), ("long", 1)] 5 = false := by decide +kernel
