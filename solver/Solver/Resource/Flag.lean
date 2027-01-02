/-!
# Counter flag bits

A bound counter word splits into flag bits, declared by a pack's
`[flag_masks]`, and the remaining counter bits. An `and` or `or` confined to
the flag bits changes only flag bits, so the counter projection `x &&& ~f`
is unchanged. These lemmas discharge the side condition the counter proposer
(`solver/flow/resource_tx.py`, `update`) uses to report such an update as no
counter change: for `and`, every counter bit of the constant operand is set;
for `or`, no counter bit of the constant operand is set. The lemmas are
generic over the word width and the flag mask.
-/

namespace Solver.Resource

/-- An `and` whose constant operand sets every counter bit leaves the counter
projection unchanged. -/
theorem andMask_preserves {n : Nat} {x c f : BitVec n}
    (h : ∀ i (hi : i < n), f[i]'hi = false → c[i]'hi = true) :
    (x &&& c) &&& BitVec.not f = x &&& BitVec.not f := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hnot : (BitVec.not f)[i]'hi = !f[i]'hi := BitVec.getElem_not hi
  simp only [BitVec.getElem_and, hnot]
  by_cases hm : f[i]'hi = true
  · rw [hm]; simp
  · have hm2 : f[i]'hi = false := by cases h' : f[i]'hi <;> simp_all
    rw [hm2, h i hi hm2]; simp

/-- An `or` whose constant operand sets no counter bit leaves the counter
projection unchanged. -/
theorem orMask_preserves {n : Nat} {x v f : BitVec n}
    (h : ∀ i (hi : i < n), f[i]'hi = false → v[i]'hi = false) :
    (x ||| v) &&& BitVec.not f = x &&& BitVec.not f := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hnot : (BitVec.not f)[i]'hi = !f[i]'hi := BitVec.getElem_not hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, hnot]
  by_cases hm : f[i]'hi = true
  · rw [hm]; simp
  · have hm2 : f[i]'hi = false := by cases h' : f[i]'hi <;> simp_all
    rw [hm2, h i hi hm2]; simp

/-- The counter projection and the flag projection reassemble the word. -/
theorem counterProjection_or {n : Nat} (x f : BitVec n) :
    (x &&& BitVec.not f) ||| (x &&& f) = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hnot : (BitVec.not f)[i]'hi = !f[i]'hi := BitVec.getElem_not hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, hnot]
  by_cases hm : f[i]'hi = true
  · rw [hm]; simp
  · have hm2 : f[i]'hi = false := by cases h' : f[i]'hi <;> simp_all
    rw [hm2]; simp

/-- The counter projection carries no flag bit, so flag bits of a written
literal are dropped by projecting, not rejected. -/
theorem counterProjection_and_flag {n : Nat} (x f : BitVec n) :
    (x &&& BitVec.not f) &&& f = 0 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hnot : (BitVec.not f)[i]'hi = !f[i]'hi := BitVec.getElem_not hi
  simp only [BitVec.getElem_and, hnot]
  by_cases hm : f[i]'hi = true
  · rw [hm]; simp
  · have hm2 : f[i]'hi = false := by cases h' : f[i]'hi <;> simp_all
    rw [hm2]; simp

/-- The same `and` side condition, in the integer bitmask form a pack
declares: every counter bit of the constant operand is set. -/
theorem andMask_preserves_testBit {x c f : Nat}
    (h : ∀ i, f.testBit i = false → c.testBit i = true) (i : Nat)
    (hi : f.testBit i = false) : (x &&& c).testBit i = x.testBit i := by
  rw [Nat.testBit_and, h i hi]
  simp

/-- The same `or` side condition, in the integer bitmask form a pack
declares: no counter bit of the constant operand is set. -/
theorem orMask_preserves_testBit {x v f : Nat}
    (h : ∀ i, f.testBit i = false → v.testBit i = false) (i : Nat)
    (hi : f.testBit i = false) : (x ||| v).testBit i = x.testBit i := by
  rw [Nat.testBit_or, h i hi]
  simp

/-- A unit acquisition cannot carry into a high flag field if there
is room in the low counter field. The flag width is unrestricted. -/
theorem acquire_high {x y bits : Nat} (up : y = x + 1)
    (room : x % 2 ^ bits + 1 < 2 ^ bits) : y / 2 ^ bits = x / 2 ^ bits := by
  have pos : 0 < 2 ^ bits := Nat.pow_pos (by decide)
  have split := Nat.mod_add_div x (2 ^ bits)
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]
    omega
  · rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
    omega

/-- A whole-word add, modulo the `n`-bit width, is the same add on a `k`-bit
low counter field while the result stays in that field. This is the side
condition of the acquire and release actions of the counter proposer
(`solver/flow/resource_tx.py`, `counter_field`). -/
theorem counterField_add {n k : Nat} (width : k ≤ n) (word delta : Int)
    (low : 0 ≤ word % 2 ^ k + delta) (high : word % 2 ^ k + delta < 2 ^ k) :
    (word + delta) % 2 ^ n % 2 ^ k = word % 2 ^ k + delta := by
  have divides : (2 : Int) ^ k ∣ 2 ^ n := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le width
    exact ⟨2 ^ d, Int.pow_add 2 k d⟩
  rw [Int.emod_emod_of_dvd _ divides, ← Int.emod_add_emod, Int.emod_eq_of_lt low high]

end Solver.Resource
