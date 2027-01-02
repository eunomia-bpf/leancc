import Solver.Resource

/-! Negative soundness tests for `fixed` (constant) arrivals and for the
`Height.fits` / `Height.admits` boundaries the other resource suites do
not pin: a constant arrival is checked against `req + peak`, not the
peak alone, a callee's requirement and peak are checked against the
present height, and a successor naming the wrong constant, the wrong
kind of height, or a peak that cannot hold the written constant is
rejected even though the entry block itself is untampered. Each
rejection is paired with the untampered case. -/

open Solver.Resource

private def goodLock : Fn := ⟨⟨0, 1, [0], []⟩, [⟨[.acq 1, .rel 1], [], true, [0], [], []⟩]⟩

-- `fits`: a relative height is bounded by the peak alone, a constant
-- height by `req + peak`. One past either bound is rejected.
example : Height.fits ⟨1, 2, [], []⟩ (.rel 2) = true := by decide
example : Height.fits ⟨1, 2, [], []⟩ (.rel 3) = false := by decide
example : Height.fits ⟨1, 2, [], []⟩ (.abs 3) = true := by decide
example : Height.fits ⟨1, 2, [], []⟩ (.abs 4) = false := by decide
-- `admits`: the callee requirement and peak are checked against the
-- present height, jointly. A height one short of the requirement, or
-- one whose headroom leaves no room for the callee peak, is rejected.
example : Height.admits ⟨0, 3, [], []⟩ ⟨1, 2, [], []⟩ (.rel 1) = true := by decide
example : Height.admits ⟨0, 3, [], []⟩ ⟨1, 2, [], []⟩ (.rel 0) = false := by decide
example : Height.admits ⟨0, 3, [], []⟩ ⟨1, 2, [], []⟩ (.rel 2) = false := by decide
example : Height.admits ⟨0, 3, [], []⟩ ⟨1, 2, [], []⟩ (.abs 1) = true := by decide
example : Height.admits ⟨0, 3, [], []⟩ ⟨1, 2, [], []⟩ (.abs 0) = false := by decide
example : Height.admits ⟨0, 3, [], []⟩ ⟨1, 2, [], []⟩ (.abs 2) = false := by decide

/-- Fix the counter to 1 in the entry block, then `need` from the
constant arrival in the successor. The successor arrival is a `fixed`
pair, so it must name the written constant exactly. -/
private def setSuccFixed (peak : Nat) (arr : Height × Option Height) : Fn :=
  ⟨⟨0, peak, [], [1]⟩, [⟨[.set 1], [1], false, [0], [], []⟩,
    ⟨[.need], [], true, [], [], [arr]⟩]⟩

-- The untampered successor arrival is accepted.
example : check (.fork 1 (.leaf 0 (setSuccFixed 1 ((.abs 1), none))) (.leaf 1 goodLock))
    = true := by decide
-- Claiming the arrival was the entry constant 0 is rejected: the `set`
-- wrote 1 before the successor was reached.
example : check (.fork 1 (.leaf 0 (setSuccFixed 1 ((.abs 0), none))) (.leaf 1 goodLock))
    = false := by decide
-- Claiming the arrival was one past the written constant is rejected
-- even though `need` would still be satisfied at that height.
example : check (.fork 1 (.leaf 0 (setSuccFixed 1 ((.abs 2), none))) (.leaf 1 goodLock))
    = false := by decide
-- A relative arrival where the `set` fixed a constant is rejected:
-- the kind of height is part of the arrival, not just its value.
example : check (.fork 1 (.leaf 0 (setSuccFixed 1 ((.rel 1), none))) (.leaf 1 goodLock))
    = false := by decide
-- A peak of 0 cannot hold the written constant 1, so the untampered
-- arrival is still rejected.
example : check (.fork 1 (.leaf 0 (setSuccFixed 0 ((.abs 1), none))) (.leaf 1 goodLock))
    = false := by decide
