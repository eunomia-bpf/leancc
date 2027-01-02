import Solver.Resource

/-! Negative soundness tests for `set` followed by an action: once the
counter is fixed to a constant, a subsequent acquisition or release
moves that constant, and the successor arrival must name the moved
constant (not the written one, not a relative height). A peak that
cannot hold the moved constant rejects even with the arrival right.
Each rejection is paired with the untampered arrival. -/

open Solver.Resource

private def goodLock : Fn := ⟨⟨0, 1, [0], []⟩, [⟨[.acq 1, .rel 1], [], true, [0], [], []⟩]⟩

/-- Fix the counter to 1, then acquire one. The successor arrival is a
`fixed` pair and must name the moved constant 2. -/
private def setThenAcq (peak : Nat) (arr : Height × Option Height) : Fn :=
  ⟨⟨0, peak, [], [2]⟩, [⟨[.set 1, .acq 1], [1], false, [0], [], []⟩,
    ⟨[], [], true, [], [], [arr]⟩]⟩

-- The untampered arrival is accepted.
example : check (.fork 1 (.leaf 0 (setThenAcq 2 ((.abs 2), none))) (.leaf 1 goodLock))
    = true := by decide
-- Naming the written constant instead of the moved one is rejected:
-- the acquisition moved the counter before the successor was reached.
example : check (.fork 1 (.leaf 0 (setThenAcq 2 ((.abs 1), none))) (.leaf 1 goodLock))
    = false := by decide
-- A relative arrival where `set` fixed a constant is rejected: the
-- kind of height is part of the arrival, not just its value.
example : check (.fork 1 (.leaf 0 (setThenAcq 2 ((.rel 2), none))) (.leaf 1 goodLock))
    = false := by decide
-- A peak of 1 cannot hold the moved constant 2, so the untampered
-- arrival is still rejected.
example : check (.fork 1 (.leaf 0 (setThenAcq 1 ((.abs 2), none))) (.leaf 1 goodLock))
    = false := by decide
-- Naming the moved constant in a successor that must return it is
-- accepted only with the right `consts`; claiming the written one
-- as the outcome is rejected.
example : check (.fork 1 (.leaf 0 (setThenAcq 2 ((.abs 2), none))) (.leaf 1 goodLock))
    = true := by decide
example : check (.fork 1 (.leaf 0 ⟨⟨0, 2, [], [1]⟩, [⟨[.set 1, .acq 1], [1], false, [0], [], []⟩,
    ⟨[], [], true, [], [], [((.abs 2), none)]⟩]⟩) (.leaf 1 goodLock)) = false := by decide

/-- Fix the counter to 1, then release one. The successor arrival must
name the moved constant 0. -/
private def setThenRel (arr : Height × Option Height) : Fn :=
  ⟨⟨0, 1, [], [0]⟩, [⟨[.set 1, .rel 1], [1], false, [0], [], []⟩,
    ⟨[], [], true, [], [], [arr]⟩]⟩

-- The untampered arrival is accepted.
example : check (.fork 1 (.leaf 0 (setThenRel ((.abs 0), none))) (.leaf 1 goodLock))
    = true := by decide
-- Naming the written constant instead of the moved one is rejected.
example : check (.fork 1 (.leaf 0 (setThenRel ((.abs 1), none))) (.leaf 1 goodLock))
    = false := by decide
-- A relative arrival where `set` fixed a constant is rejected.
example : check (.fork 1 (.leaf 0 (setThenRel ((.rel 0), none))) (.leaf 1 goodLock))
    = false := by decide
-- Releasing more than the written constant is rejected even with the
-- arrival written as the result of the over-release.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 1, [], [0]⟩, [⟨[.set 1, .rel 2], [1], false, [0], [], []⟩,
    ⟨[], [], true, [], [], [((.abs 0), none)]⟩]⟩) (.leaf 1 goodLock)) = false := by decide
