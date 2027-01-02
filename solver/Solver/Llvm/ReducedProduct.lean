import Solver.CallGraph.SccSummary
import Solver.Llvm.Address
import Solver.Flow.SSA
import Solver.Flow.Dispatch
import Solver.Flow.DefinedStores
import Solver.Llvm.Lifetime

/-! Sparse forward replay for defined selectors and stores on the emitted SSA machine.
A missing edge is bottom. A missing register can be absent or poison.
Arguments are arbitrary words, even when their declared widths are narrow. -/
namespace Klean.Llvm.Reduced
open Solver.Core Solver.Machine Solver.EndToEnd Effect

structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq

def Span.has (s : Span) (x : Word) : Prop := s.lo ≤ x ∧ x ≤ s.hi

def Span.meet (a b : Span) : Span := ⟨max a.lo b.lo, min a.hi b.hi⟩

/-- A mask specifies required and possible one bits. Signed ranges are
interpreted at their own width. Addresses use the evaluator's packed base
and byte displacement, without assuming allocation or access rights. -/
inductive Constraint where
  | bits (must may : Word)
  | signed (width : Nat) (lo hi : Int)
  | addr (base : Nat) (offset : Span)

def Constraint.has (x : Word) : Constraint → Prop
  | .bits must may => x &&& must = must ∧ x &&& may = x
  | .signed w l h => x < 2^w ∧ l ≤ signedOf w x ∧ signedOf w x ≤ h
  | .addr b o => blockOf x = b ∧ o.has (ofsOf x)

def Constraint.bounds : Constraint → Span
  | .bits must may => ⟨must, may⟩
  | .signed w l h =>
    let modulus := (2^w : Nat)
    if l ≥ 0 then ⟨l.toNat, h.toNat⟩
    else if h < 0 then ⟨(modulus + l).toNat, (modulus + h).toNat⟩
    else ⟨0, modulus - 1⟩
  | .addr b o => ⟨ptrOf b o.lo, ptrOf b o.hi⟩

theorem Constraint.bounds_sound {x : Word} {c : Constraint} (h : c.has x) :
    c.bounds.has x := by
  cases c with
  | bits a b =>
    exact ⟨h.1 ▸ (Nat.and_le_left (n := x) (m := a)),
      h.2 ▸ (Nat.and_le_right (n := x) (m := b))⟩
  | addr b o =>
    simp only [has, blockOf, ofsOf, Span.has] at h
    simp only [bounds, ptrOf, Span.has, ← h.1, Nat.mul_comm _ (2^64)]
    have := Nat.mod_add_div x (2^64)
    simp only [Word] at *; omega
  | signed w l u =>
    simp only [has, signedOf, show (2^w : Int) = ↑(2^w : Nat) by simp] at h
    simp only [bounds, Span.has]
    split at h <;> split <;> try split
    all_goals simp only [Word] at * <;> omega

structure Product where
  unsigned : Span
  constraints : List Constraint

def Product.has (a : Product) (x : Word) :=
  a.unsigned.has x ∧ ∀ c ∈ a.constraints, c.has x

/-- Exchange facts without dropping the original masks or provenance. -/
def reduce (a : Product) : Product :=
  { a with unsigned := a.constraints.foldl (fun s c => s.meet c.bounds) a.unsigned }

theorem reduce_exact (a : Product) (x : Word) : (reduce a).has x ↔ a.has x := by
  have intersect (cs : List Constraint) (s : Span) (ok : ∀ c ∈ cs, c.has x) :
      (cs.foldl (fun s c => s.meet c.bounds) s).has x ↔ s.has x := by
    induction cs generalizing s with
    | nil => rfl
    | cons c cs ih =>
      rw [List.foldl_cons, ih _ (fun k hk => ok k (by simp [hk]))]
      have h := Constraint.bounds_sound (ok c (by simp))
      simp only [Span.has, Span.meet] at *
      simp only [Nat.max_le, Nat.le_min, h.1, h.2, and_true]
  exact ⟨fun h => ⟨(intersect _ _ h.2).mp h.1, h.2⟩,
    fun h => ⟨(intersect _ _ h.2).mpr h.1, h.2⟩⟩

/-- Top among defined words has no finite upper bound. -/
abbrev Bound := Option Span
abbrev Value := Option Bound
abbrev Env := List (String × Bound)

def fit (x : Word) : Bound → Prop
  | none => True
  | some s => s.has x

def satisfies (actual : Option Scalar) : Value → Prop
  | none => True
  | some b => ∃ x, actual = some (.word x) ∧ fit x b

def lookup (e : Env) (n : String) : Value :=
  ((e.find? fun p => p.1 == n).map Prod.snd)

def Holds (r : Rt) (e : Env) := ∀ n, satisfies (r.get n) (lookup e n)

def exactWord (x : Word) : Value := some (some ⟨x, x⟩)

def read (e : Env) (w : Nat) : Val → Value
  | .reg n => lookup e n
  | .int _ i => exactWord (mask w i)
  | .null => some (some (reduce ⟨⟨0, 2^64-1⟩, [.addr 0 ⟨0,0⟩]⟩).unsigned)
  | .glob _ => some none
  | _ => none

variable {r t : Rt} {e : Env} {v : Val} {w x y : Nat}

theorem read_sound (h : Holds r e) (w : Nat) (v : Val) :
    satisfies (evalScalar r w v) (read e w v) := by
  cases v <;> first | exact h _ | trivial | exact ⟨_, rfl, trivial⟩ | exact ⟨_, rfl, Nat.le_refl _, Nat.le_refl _⟩

def clip (w : Nat) (b : Bound) : Span :=
  match b with
  | some s => if s.hi < 2^w then s else ⟨0, 2^w-1⟩
  | none => ⟨0, 2^w-1⟩

theorem clip_sound {b : Bound} (h : fit x b) (m : Nat) :
    (clip m b).has (maskU m x) := by
  have := Nat.mod_lt x (Nat.pow_pos (n := m) (by decide : 0 < 2))
  unfold maskU
  cases b with
  | none => simp only [clip, Span.has]; exact ⟨Nat.zero_le _, Nat.le_sub_one_of_lt this⟩
  | some s =>
    simp only [fit, Span.has] at h
    simp only [clip]
    split
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.2 (by assumption))]
      exact h
    · simp only [Span.has]; exact ⟨Nat.zero_le _, Nat.le_sub_one_of_lt this⟩

/-- A single sign half gives an ordered signed interval. -/
def signedSpan (m : Nat) (s : Span) : Int × Int :=
  if s.hi < 2^(m-1) then (s.lo, s.hi)
  else if 2^(m-1) ≤ s.lo then (signedOf m s.lo, signedOf m s.hi)
  else (-(2^m : Int), (2^m : Int))

theorem signedSpan_sound {s : Span} (h : s.has x) (lt : x < 2^w) :
    (signedSpan w s).1 ≤ signedOf w x ∧ signedOf w x ≤ (signedSpan w s).2 := by
  simp only [Span.has, Word] at h
  simp only [signedSpan, signedOf, Word, show (2^w : Int) = ↑(2^w : Nat) by simp]
  repeat' first | split | omega

private theorem signedOf_toNat (z : BitVec w) : signedOf w z.toNat = z.toInt := by
  simp [signedOf, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, ← Nat.not_lt]

/-- Restrict a sign-crossing span to the actual signed limits before
multiplication, so multiplying an arbitrary word by one remains defined. -/
private def factor (w : Nat) (a : Span) : Int × Int :=
  let p := signedSpan w a
  (max (-(2^(w-1) : Int)) p.1, min (2^(w-1) - 1) p.2)

private theorem factor_sound {a : Span} (h : a.has (maskU w x)) :
    (factor w a).1 ≤ (BitVec.ofNat w x).toInt ∧ (BitVec.ofNat w x).toInt ≤ (factor w a).2 := by
  have hs := signedSpan_sound h (Nat.mod_lt _ (Nat.two_pow_pos w))
  simp only [maskU, ← BitVec.toNat_ofNat, signedOf_toNat] at hs
  exact ⟨Int.max_le.mpr ⟨BitVec.le_toInt _, hs.1⟩, Int.le_min.mpr ⟨BitVec.toInt_le, hs.2⟩⟩

/-- Each factor is monotone or antitone when the other is fixed.
The four corners therefore suffice, including for mixed signs. -/
private def productHull (p q : Int × Int) : Int × Int :=
  (min (min (p.1 * q.1) (p.1 * q.2)) (min (p.2 * q.1) (p.2 * q.2)),
   max (max (p.1 * q.1) (p.1 * q.2)) (max (p.2 * q.1) (p.2 * q.2)))

private theorem productHull_sound {p q : Int × Int} {u v : Int}
    (ax : p.1 ≤ u ∧ u ≤ p.2) (ay : q.1 ≤ v ∧ v ≤ q.2) :
    (productHull p q).1 ≤ u * v ∧ u * v ≤ (productHull p q).2 := by
  have edge (k : Int) :
      min (k * q.1) (k * q.2) ≤ k * v ∧
      k * v ≤ max (k * q.1) (k * q.2) := by
    rcases Int.le_total 0 k with h | h
    · exact ⟨Int.le_trans (Int.min_le_left ..) (Int.mul_le_mul_of_nonneg_left ay.1 h),
        Int.le_trans (Int.mul_le_mul_of_nonneg_left ay.2 h) (Int.le_max_right ..)⟩
    · exact ⟨Int.le_trans (Int.min_le_right ..) (Int.mul_le_mul_of_nonpos_left h ay.2),
        Int.le_trans (Int.mul_le_mul_of_nonpos_left h ay.1) (Int.le_max_left ..)⟩
  have lo := edge p.1
  have hi := edge p.2
  rcases Int.le_total 0 v with h | h
  · exact ⟨Int.le_trans (Int.min_le_left ..) (Int.le_trans lo.1 (Int.mul_le_mul_of_nonneg_right ax.1 h)),
      Int.le_trans (Int.mul_le_mul_of_nonneg_right ax.2 h) (Int.le_trans hi.2 (Int.le_max_right ..))⟩
  · exact ⟨Int.le_trans (Int.min_le_right ..) (Int.le_trans hi.1 (Int.mul_le_mul_of_nonpos_right ax.2 h)),
      Int.le_trans (Int.mul_le_mul_of_nonpos_right ax.1 h) (Int.le_trans lo.2 (Int.le_max_left ..))⟩

def Span.signedProduct (a b : Span) (w : Nat) : Int × Int :=
  productHull (factor w a) (factor w b)

theorem Span.signedProduct_sound {a b : Span} (hx : a.has (maskU w x)) (hy : b.has (maskU w y)) :
    (a.signedProduct b w).1 ≤ (BitVec.ofNat w x).toInt * (BitVec.ofNat w y).toInt ∧
    (BitVec.ofNat w x).toInt * (BitVec.ofNat w y).toInt ≤ (a.signedProduct b w).2 := by
  exact productHull_sound (factor_sound hx) (factor_sound hy)

/-- Keep the scale positive even for the largest legal count, where
interpreting the scale as a signed word would negate it. -/
def Span.signedShift (a b : Span) (w : Nat) : Int × Int :=
  productHull (factor w a) (2^b.lo, 2^b.hi)

theorem Span.signedShift_sound {a b : Span} (hx : a.has (maskU w x)) (hy : b.has y) :
    (a.signedShift b w).1 ≤ (BitVec.ofNat w x).toInt * 2^y ∧
    (BitVec.ofNat w x).toInt * 2^y ≤ (a.signedShift b w).2 := by
  apply productHull_sound (factor_sound hx) (q := ((2 : Int)^b.lo, 2^b.hi))
  have mono {i j : Nat} (h : i ≤ j) : (2 : Int)^i ≤ 2^j := by
    simpa using (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) h))
  exact ⟨mono hy.1, mono hy.2⟩

private def fitsSigned (w : Nat) (p : Int × Int) : Bool :=
  decide (-(2^(w-1) : Int) ≤ p.1 ∧ p.2 < 2^(w-1))

/-- A zero count discards nothing. For positive counts a contiguous
interval can contain only aligned values if it is a singleton. -/
def Span.exactShift (a : Span) (count : Nat) : Bool :=
  decide (count = 0 ∨ (a.lo = a.hi ∧ a.lo % 2^count = 0))

theorem Span.exactShift_sound {a b : Span} (hx : a.has x) (hy : b.has y)
    (ok : a.exactShift b.hi = true) : x % 2^y = 0 := by
  rcases of_decide_eq_true ok with zero | ⟨same, aligned⟩
  · have : y = 0 := Nat.eq_zero_of_le_zero (zero ▸ hy.2)
    simp [this, Nat.mod_one]
  · have eq : x = a.lo := Nat.le_antisymm (same ▸ hx.2) hx.1
    rw [eq]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hy.2)
      (Nat.dvd_of_mod_eq_zero aligned))

def shiftOK (op : BinOp) (fl : Flags) (m : Nat) (a b : Span) : Bool :=
  decide (b.hi < m) && match op with
    | .shl => !fl.nsw && !fl.nuw
    | .lshr | .ashr => !fl.exact || a.exactShift b.hi
    | _ => false

/-- Check divisibility over the entire product of two integer intervals.
Zero and unit cases allow one varying operand. Checking just the endpoints
of a wider interval would miss inexact divisions in its interior. -/
def exactDivOK (p q : Int × Int) : Bool :=
  decide ((p.1 = 0 ∧ p.2 = 0) ∨
    (q.1 = q.2 ∧ (q.1 = 1 ∨ q.1 = -1 ∨ (p.1 = p.2 ∧ p.1.tmod q.1 = 0))))

theorem exactDivOK_sound {p q : Int × Int} {u v : Int}
    (hu : p.1 ≤ u ∧ u ≤ p.2) (hv : q.1 ≤ v ∧ v ≤ q.2)
    (ok : exactDivOK p q = true) : u.tmod v = 0 := by
  unfold exactDivOK at ok
  rcases of_decide_eq_true ok with zero | ⟨singleton, unit | neg | pair⟩
  · simp [show u = 0 by omega]
  · simp [show v = 1 by omega]
  · simp [show v = -1 by omega]
  · rw [show u = p.1 by omega, show v = q.1 by omega]
    exact pair.2

/-- Endpoint tests are performed on the masked operands. A signed quotient
or remainder must also exclude the minimum divided by minus one. -/
def rangeOK (op : BinOp) (fl : Flags) (m : Nat) (a b : Span) : Bool :=
  let p := signedSpan m a
  let q := signedSpan m b
  let sign : Nat := 2^(m-1)
  match op with
  | .udiv | .urem => decide (0 < b.lo) &&
    (op == .urem || !fl.exact || exactDivOK (a.lo, a.hi) (b.lo, b.hi))
  | .sdiv | .srem =>
    (op == .srem || !fl.exact || exactDivOK p q) && decide ((0 < q.1 ∨ q.2 < 0) ∧
      (q.2 < -1 ∨ -1 < q.1 ∨ -(sign : Int) < p.1))
  | .sub => (!fl.nuw || decide (b.hi ≤ a.lo)) && (!fl.nsw ||
    decide (-(sign : Int) ≤ p.1 - q.2 ∧ p.2 - q.1 < sign))
  | .add => (!fl.nuw || decide (a.hi + b.hi < 2^m)) && (!fl.nsw ||
    decide (-(sign : Int) ≤ p.1 + q.1 ∧ p.2 + q.2 < sign))
  | .mul => (!fl.nuw || decide (a.hi * b.hi < 2^m)) &&
    (!fl.nsw || fitsSigned m (a.signedProduct b m))
  | .shl => decide (b.lo ≤ b.hi ∧ b.hi < m) &&
    (!fl.nuw || decide (a.hi * 2^b.hi < 2^m)) && (!fl.nsw || fitsSigned m (a.signedShift b m))
  | _ => false

theorem range_sound {op : BinOp} {fl : Flags} {a b : Span}
    (hx : a.has (maskU w x)) (hy : b.has (maskU w y))
    (ok : rangeOK op fl w a b = true) : evalBinop op fl w x y ≠ none := by
  have sx := signedSpan_sound hx (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have sy := signedSpan_sound hy (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  simp only [Span.has, maskU, Word] at hx hy sx sy
  cases op <;> simp [rangeOK] at ok
  case udiv =>
    have nz : y % 2^w ≠ 0 := by omega
    rcases ok.2 with (bad | plain) | div
    · contradiction
    · simp [evalBinop, nz, plain]
    · have rem := exactDivOK_sound (u := ↑(x % 2^w)) (v := ↑(y % 2^w))
        (by simpa only [Int.ofNat_le] using hx) (by simpa only [Int.ofNat_le] using hy) div
      rw [← Int.ofNat_tmod] at rem
      simp [evalBinop, nz, Int.ofNat_inj.mp rem]
  case urem =>
    have nz : y % 2^w ≠ 0 := by omega
    simp [evalBinop, nz]
  case sdiv =>
    have nz : signedOf w (y % 2^w) ≠ 0 := by omega
    have no : ¬(signedOf w (x % 2^w) = -(2^(w-1) : Int) ∧
        signedOf w (y % 2^w) = -1) := by omega
    rcases ok.1 with (bad | plain) | div
    · contradiction
    · simp [evalBinop, nz, no, plain]
    · simp [evalBinop, nz, no, exactDivOK_sound sx sy div]
  case srem =>
    have nz : signedOf w (y % 2^w) ≠ 0 := by omega
    have no : ¬(signedOf w (x % 2^w) = -(2^(w-1) : Int) ∧
        signedOf w (y % 2^w) = -1) := by omega
    simp [evalBinop, nz, no]
  case add | sub =>
    cases sw : fl.nsw <;> cases uw : fl.nuw <;> simp [sw, uw, evalBinop] at ok ⊢ <;> omega
  case mul =>
    have upper := Nat.mul_le_mul hx.2 hy.2
    have prod := Span.signedProduct_sound (w := w) (x := x) (y := y) (a := a) (b := b) hx hy
    simp only [← signedOf_toNat, BitVec.toNat_ofNat] at prod
    cases sw : fl.nsw <;> cases uw : fl.nuw <;>
      simp [sw, uw, evalBinop, fitsSigned] at ok ⊢ <;> omega
  case shl =>
    have upper := Nat.mul_le_mul hx.2 (Nat.pow_le_pow_right (by decide : 0 < 2) hy.2)
    have bounds := Span.signedShift_sound (w := w) (x := x) (a := a) (b := b) (y := y % 2^w) hx hy
    simp only [← signedOf_toNat, BitVec.toNat_ofNat] at bounds
    cases sw : fl.nsw <;> cases uw : fl.nuw <;>
      simp [sw, uw, evalBinop, fitsSigned] at ok ⊢ <;> omega

/-- Masked operands can carry at most once. If the carry changes within
the sum interval, the range contains both zero and the largest word. -/
def Span.sum (a b : Span) (w : Nat) : Bound :=
  if a.hi + b.hi < 2^w then some ⟨a.lo + b.lo, a.hi + b.hi⟩
  else if 2^w ≤ a.lo + b.lo then some ⟨a.lo + b.lo - 2^w, a.hi + b.hi - 2^w⟩
  else none

theorem Span.sum_sound {a b : Span} (hx : a.has x) (hy : b.has y)
    (ltx : x < 2^w) (lty : y < 2^w) : fit (maskU w (x + y)) (a.sum b w) := by
  have lower := Nat.add_le_add hx.1 hy.1
  have upper := Nat.add_le_add hx.2 hy.2
  unfold sum maskU
  split
  · rename_i small
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt upper small)]
    exact ⟨lower, upper⟩
  split
  · rename_i carry
    rw [Nat.mod_eq_sub_mod (Nat.le_trans carry lower),
      Nat.mod_eq_of_lt (show x + y - 2^w < 2^w by omega)]
    exact ⟨Nat.sub_le_sub_right lower _, Nat.sub_le_sub_right upper _⟩
  · trivial

/-- The modular difference is monotone in the left operand and antitone
in the right while the borrow stays constant. A change of borrow spans
both zero and the maximum unsigned word. -/
def Span.difference (a b : Span) (w : Nat) : Bound :=
  if b.hi ≤ a.lo then some ⟨a.lo - b.hi, a.hi - b.lo⟩
  else if a.hi < b.lo then some ⟨a.lo + 2^w - b.hi, a.hi + 2^w - b.lo⟩
  else none

private theorem Span.difference_sound {a b : Span} (hx : a.has x) (hy : b.has y)
    (lt : x < 2^w) : fit (maskU w (x + 2^w - y)) (a.difference b w) := by
  simp only [Span.has, Word] at hx hy
  unfold difference maskU
  split
  · rw [show x + 2^w - y = x - y + 2^w by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show x - y < 2^w by omega)]
    simp only [fit, Span.has, Word]; omega
  split
  · rw [Nat.mod_eq_of_lt (show x + 2^w - y < 2^w by omega)]
    simp only [fit, Span.has, Word]; omega
  · trivial

/-- The highest differing bit and everything below it may vary, even
when both endpoints happen to have a zero at some lower position. -/
def Span.vary (s : Span) : Nat :=
  if s.lo = s.hi then 0 else 2 ^ ((s.lo ^^^ s.hi).log2 + 1) - 1

def Span.mayOnes (s : Span) : Nat := s.lo ||| s.vary

private def clearBits (n mask : Nat) := n ^^^ (n &&& mask)

def Span.mustOnes (s : Span) : Nat := clearBits s.lo s.vary

private theorem Span.sharedPrefix {s : Span} (hx : s.has x) :
    x >>> ((s.lo ^^^ s.hi).log2 + 1) = s.lo >>> ((s.lo ^^^ s.hi).log2 + 1) := by
  let k := (s.lo ^^^ s.hi).log2 + 1
  have ends : s.hi >>> k = s.lo >>> k := by
    have h := Nat.shiftRight_eq_zero (s.lo ^^^ s.hi) k Nat.lt_log2_self
    rw [Nat.shiftRight_xor_distrib] at h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using
      congrArg (fun z => s.lo >>> k ^^^ z) h
  change x >>> k = s.lo >>> k
  simp only [Nat.shiftRight_eq_div_pow] at ends ⊢
  exact Nat.le_antisymm (Nat.le_trans (Nat.div_le_div_right hx.2) (Nat.le_of_eq ends))
    (Nat.div_le_div_right hx.1)

private theorem Span.fixedBit {s : Span} (hx : s.has x) (i : Nat)
    (fixed : s.vary.testBit i = false) : x.testBit i = s.lo.testBit i := by
  by_cases eq : s.lo = s.hi
  · rw [Nat.le_antisymm (Nat.le_trans hx.2 (Nat.le_of_eq eq.symm)) hx.1]
  let k := (s.lo ^^^ s.hi).log2 + 1
  have high : k ≤ i := by simpa [vary, eq, k] using fixed
  have shared : x >>> k = s.lo >>> k := sharedPrefix hx
  have bit := congrArg (fun n : Nat => n.testBit (i - k)) shared
  simpa only [Nat.testBit_shiftRight, Nat.add_sub_of_le high] using bit

theorem Span.mayOnes_sound {s : Span} (hx : s.has x) : x &&& s.mayOnes = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases h : s.vary.testBit i with
  | true => simp [mayOnes, h]
  | false => simp [mayOnes, h, fixedBit hx i h]

/-- Keep numeric bounds as well as the result masks. For example, a
non-power-of-two upper bound can be tighter than the possible-one mask. -/
def Span.bitAnd (a b : Span) : Span :=
  ⟨a.mustOnes &&& b.mustOnes, min (min a.hi b.hi) (a.mayOnes &&& b.mayOnes)⟩

def Span.bitOr (a b : Span) : Span :=
  ⟨max (max a.lo b.lo) (a.mustOnes ||| b.mustOnes), a.mayOnes ||| b.mayOnes⟩

def Span.bitXor (a b : Span) : Span :=
  let base := a.lo ^^^ b.lo
  let varying := a.vary ||| b.vary
  ⟨clearBits base varying, base ||| varying⟩

private theorem Span.mustOnes_sound {s : Span} (hx : s.has x) : x &&& s.mustOnes = s.mustOnes := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases h : s.vary.testBit i with
  | true => simp [mustOnes, clearBits, h]
  | false => simp [mustOnes, clearBits, h, fixedBit hx i h]

private theorem Span.bitAnd_sound {a b : Span} (hx : a.has x) (hy : b.has y) :
    (a.bitAnd b).has (x &&& y) := by
  have masks : (Constraint.bits (a.mustOnes &&& b.mustOnes) (a.mayOnes &&& b.mayOnes)).has
      (x &&& y) := by
    have regroup (u v : Nat) : (x &&& y) &&& (u &&& v) = (x &&& u) &&& (y &&& v) := by
      ac_rfl
    constructor
    · rw [regroup, mustOnes_sound hx, mustOnes_sound hy]
    · rw [regroup, mayOnes_sound hx, mayOnes_sound hy]
  have h := Constraint.bounds_sound masks
  exact ⟨h.1, Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left hx.2,
    Nat.le_trans Nat.and_le_right hy.2⟩, h.2⟩⟩

private theorem Span.bitOr_sound {a b : Span} (hx : a.has x) (hy : b.has y) :
    (a.bitOr b).has (x ||| y) := by
  have masks : (Constraint.bits (a.mustOnes ||| b.mustOnes) (a.mayOnes ||| b.mayOnes)).has
      (x ||| y) := by
    have combine {u v r t : Nat} (hu : u &&& r = u) (hv : v &&& t = v) :
        (u ||| v) &&& (r ||| t) = (u ||| v) := by
      apply Nat.eq_of_testBit_eq
      intro i
      have h₁ := congrArg (fun n : Nat => n.testBit i) hu
      have h₂ := congrArg (fun n : Nat => n.testBit i) hv
      simp only [Nat.testBit_and, Nat.testBit_or] at h₁ h₂ ⊢
      grind
    constructor
    · rw [Nat.and_comm]
      exact combine ((Nat.and_comm _ _).trans (mustOnes_sound hx))
        ((Nat.and_comm _ _).trans (mustOnes_sound hy))
    · exact combine (mayOnes_sound hx) (mayOnes_sound hy)
  have h := Constraint.bounds_sound masks
  exact ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans hx.1 Nat.left_le_or,
    Nat.le_trans hy.1 Nat.right_le_or⟩, h.1⟩, h.2⟩

private theorem Span.bitXor_sound {a b : Span} (hx : a.has x) (hy : b.has y) :
    (a.bitXor b).has (x ^^^ y) := by
  apply Constraint.bounds_sound (c := .bits (a.bitXor b).lo (a.bitXor b).hi)
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
  all_goals
    cases ha : a.vary.testBit i <;> cases hb : b.vary.testBit i <;>
      simp [bitXor, clearBits, ha, hb]
    simp [fixedBit hx i ha, fixedBit hy i hb]

theorem Span.disjoint {a b : Span} (hx : a.has x) (hy : b.has y)
    (h : a.mayOnes &&& b.mayOnes = 0) : x &&& y = 0 := by
  rw [← mayOnes_sound hx, ← mayOnes_sound hy, Nat.and_comm y, Nat.and_assoc,
    ← Nat.and_assoc a.mayOnes, h]
  simp

/-- Unsigned division is monotone in the dividend and antitone in a
positive divisor. The safety check applies after both operands are masked. -/
def Span.quotient (a b : Span) : Span := ⟨a.lo / b.hi, a.hi / b.lo⟩

theorem Span.quotient_sound {a b : Span} (hx : a.has x) (hy : b.has y)
    (pos : 0 < b.lo) : (a.quotient b).has (x / y) :=
  ⟨Nat.div_le_div hx.1 hy.2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le pos hy.1)),
   Nat.div_le_div hx.2 hy.1 (Nat.ne_of_gt pos)⟩

/-- A sign and an unsigned magnitude interval, when the sign is uniform. -/
private def magnitude (p : Int × Int) : Option (Bool × Span) :=
  if 0 ≤ p.1 then some (false, ⟨p.1.toNat, p.2.toNat⟩)
  else if p.2 < 0 then some (true, ⟨p.2.natAbs, p.1.natAbs⟩)
  else none

private theorem magnitude_sound {p : Int × Int} {v : Int} {neg : Bool} {s : Span}
    (hv : p.1 ≤ v ∧ v ≤ p.2) (h : magnitude p = some (neg, s)) :
    s.has v.natAbs ∧ v = (if neg then -(v.natAbs : Int) else v.natAbs) := by
  unfold magnitude at h
  split at h
  · cases h
    simp only [Span.has, Word, Bool.false_eq_true, ↓reduceIte]
    omega
  · split at h
    · cases h
      simp only [Span.has, Word, ↓reduceIte]
      omega
    · contradiction

/-- With a fixed quotient, the remainder increases with the dividend and
decreases with the divisor. Quotient zero includes the identity case. -/
def Span.remainder (a b : Span) : Span :=
  let q := a.quotient b
  if q.lo = q.hi then ⟨a.lo - q.lo * b.hi, a.hi - q.lo * b.lo⟩
  else ⟨0, min a.hi (b.hi - 1)⟩

theorem Span.fixedQuotient_remainder {a b : Span} {q : Nat}
    (hx : a.has x) (hy : b.has y) (eq : x / y = q) :
    (Span.mk (a.lo - q * b.hi) (a.hi - q * b.lo)).has (x % y) := by
  rw [Nat.mod_eq_sub_div_mul, eq]
  exact ⟨Nat.le_trans (Nat.sub_le_sub_right hx.1 _)
           (Nat.sub_le_sub_left (Nat.mul_le_mul_left q hy.2) _),
         Nat.le_trans (Nat.sub_le_sub_right hx.2 _)
           (Nat.sub_le_sub_left (Nat.mul_le_mul_left q hy.1) _)⟩

theorem Span.remainder_sound {a b : Span} (hx : a.has x) (hy : b.has y)
    (pos : 0 < b.lo) : (a.remainder b).has (x % y) := by
  simp only [remainder]
  split
  · rename_i same
    have hq := quotient_sound hx hy pos
    apply fixedQuotient_remainder hx hy
    exact Nat.le_antisymm (Nat.le_trans hq.2 (Nat.le_of_eq same.symm)) hq.1
  · have lt := Nat.mod_lt x (Nat.lt_of_lt_of_le pos hy.1)
    exact ⟨Nat.zero_le _, Nat.le_min.mpr ⟨Nat.le_trans (Nat.mod_le x y) hx.2,
      Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le lt hy.2)⟩⟩

/-- Both operations truncate toward zero. A remainder takes the dividend's
sign alone. A negative result that could also be zero crosses the gap in
the unsigned encoding, so it only contributes definedness. -/
private def Span.signedDivRem (a b : Span) (w : Nat) (rem : Bool) : Bound := do
  let (na, u) ← magnitude (signedSpan w a)
  let (nb, v) ← magnitude (signedSpan w b)
  let q := if rem then u.remainder v else u.quotient v
  let nonneg := if rem then !na else na == nb
  if v.lo = 0 ∨ v.hi = 0 ∨ 2^w ≤ q.hi then none
  else if nonneg ∨ q.hi = 0 then some q
  else if q.lo = 0 then none
  else some ⟨2^w - q.hi, 2^w - q.lo⟩

private theorem Span.signedDivRem_sound {a b : Span} (hx : a.has x) (hy : b.has y)
    (lx : x < 2^w) (ly : y < 2^w) (rem : Bool) :
    fit (mask w (if rem then (signedOf w x).tmod (signedOf w y)
                 else (signedOf w x).tdiv (signedOf w y))) (a.signedDivRem b w rem) := by
  unfold signedDivRem
  cases ha : magnitude (signedSpan w a) with
  | none => trivial
  | some pa =>
    obtain ⟨na, u⟩ := pa
    cases hb : magnitude (signedSpan w b) with
    | none => trivial
    | some pb =>
      obtain ⟨nb, v⟩ := pb
      obtain ⟨hu, ex⟩ := magnitude_sound (signedSpan_sound hx lx) ha
      obtain ⟨hv, ey⟩ := magnitude_sound (signedSpan_sound hy ly) hb
      let n := if rem then (signedOf w x).natAbs % (signedOf w y).natAbs
               else (signedOf w x).natAbs / (signedOf w y).natAbs
      let nonneg := if rem then !na else na == nb
      have eq : (if rem then (signedOf w x).tmod (signedOf w y)
                 else (signedOf w x).tdiv (signedOf w y)) =
          (if nonneg then (n : Int) else -(n : Int)) := by
        conv => lhs; rw [ex, ey]
        cases rem <;> cases na <;> cases nb <;> simp [n, nonneg, ← Int.ofNat_tmod]
      let q := if rem then u.remainder v else u.quotient v
      simp only [Option.bind_eq_bind, Option.bind]
      by_cases bad : v.lo = 0 ∨ v.hi = 0 ∨ 2^w ≤ q.hi
      · rw [ite_eq_left bad]
        trivial
      rw [ite_eq_right bad]
      have pos : 0 < v.lo := by omega
      have hq : q.has n := by
        cases rem
        · exact quotient_sound hu hv pos
        · exact remainder_sound hu hv pos
      have lt : n < 2^w := Nat.lt_of_le_of_lt hq.2 (by omega)
      by_cases positive : nonneg ∨ q.hi = 0
      · have e : (if nonneg then (n : Int) else -(n : Int)) = n := by
          split
          · rfl
          · rename_i ne
            have zero := Nat.eq_zero_of_le_zero (Nat.le_trans hq.2
              (Nat.le_of_eq (positive.resolve_left ne)))
            simp [zero]
        rw [ite_eq_left positive, eq, e, Address.mask_of_lt lt]
        exact hq
      rw [ite_eq_right positive]
      by_cases zero : q.lo = 0
      · rw [ite_eq_left zero]
        trivial
      have hn := hq.1
      rw [ite_eq_right zero, eq, ite_eq_right (show ¬nonneg from fun he => positive (.inl he)), mask,
          show (2^w : Int) = ↑(2^w : Nat) by simp, Int.emod_eq_add_self_emod,
          Int.emod_eq_of_lt (by omega) (by omega)]
      change (Span.mk (2^w - q.hi) (2^w - q.lo)).has _
      simp only [has, Word] at hq ⊢
      omega

def Span.signedQuotient (a b : Span) (w : Nat) : Bound := a.signedDivRem b w false

theorem Span.signedQuotient_sound {a b : Span} (hx : a.has x) (hy : b.has y)
    (lx : x < 2^w) (ly : y < 2^w) :
    fit (mask w ((signedOf w x).tdiv (signedOf w y))) (a.signedQuotient b w) :=
  signedDivRem_sound hx hy lx ly false

def Span.signedRemainder (a b : Span) (w : Nat) : Bound := a.signedDivRem b w true

theorem Span.signedRemainder_sound {a b : Span} (hx : a.has x) (hy : b.has y)
    (lx : x < 2^w) (ly : y < 2^w) :
    fit (mask w ((signedOf w x).tmod (signedOf w y))) (a.signedRemainder b w) :=
  signedDivRem_sound hx hy lx ly true

/-- Masking subtracts the same multiple of the modulus throughout a span
when both endpoints have the same quotient. -/
theorem Span.maskWithin_sound {s : Span} (h : s.has x) (same : s.lo / 2^w = s.hi / 2^w) :
    (maskU w s.lo ≤ maskU w x ∧ maskU w x ≤ maskU w s.hi) ∧
    x + maskU w s.lo = s.lo + maskU w x := by
  have q : x / 2^w = s.lo / 2^w :=
    Nat.le_antisymm (Nat.le_trans (Nat.div_le_div_right h.2) (Nat.le_of_eq same.symm))
      (Nat.div_le_div_right h.1)
  have lo := Nat.mod_add_div s.lo (2^w)
  have hi := Nat.mod_add_div s.hi (2^w)
  have mid := Nat.mod_add_div x (2^w)
  rw [q] at mid
  rw [← same] at hi
  simp only [maskU, Span.has, Word] at *
  omega

/-- Bound an already defined product, including one that wraps a fixed
number of times. Overflow flags are checked on the original operands. -/
def Span.productWithin (a b : Span) (w : Nat) : Bound :=
  let lo := a.lo * b.lo
  let hi := a.hi * b.hi
  if lo / 2^w = hi / 2^w then some ⟨maskU w lo, maskU w hi⟩ else none

theorem Span.productWithin_sound {a b : Span} (hx : a.has x) (hy : b.has y) (w : Nat) :
    fit (maskU w (x * y)) (a.productWithin b w) := by
  have h : (Span.mk (a.lo * b.lo) (a.hi * b.hi)).has (x * y) :=
    ⟨Nat.mul_le_mul hx.1 hy.1, Nat.mul_le_mul hx.2 hy.2⟩
  simp only [productWithin]
  split
  · rename_i same
    exact (maskWithin_sound h same).1
  · trivial

/-- If the product crosses a modulus boundary, signed multiplication
may still give a useful interval. -/
def Span.productBound (a b : Span) (w : Nat) : Bound :=
  match a.productWithin b w with
  | some s => some s
  | none =>
    let p := a.signedProduct b w
    if fitsSigned w p then some (Constraint.signed w p.1 p.2).bounds else none

theorem Span.productBound_sound {a b : Span} (hx : a.has (maskU w x)) (hy : b.has (maskU w y)) :
    fit (maskU w (maskU w x * maskU w y)) (a.productBound b w) := by
  unfold productBound
  cases hu : a.productWithin b w with
  | some s => simpa only [hu] using productWithin_sound hx hy w
  | none =>
    simp only
    split
    · rename_i ok
      have prod := signedProduct_sound hx hy
      have safe : ¬(BitVec.ofNat w x).smulOverflow (BitVec.ofNat w y) := by
        simp [BitVec.smulOverflow, fitsSigned] at ok ⊢
        omega
      apply Constraint.bounds_sound (c := .signed w (a.signedProduct b w).1 (a.signedProduct b w).2)
      let z := BitVec.ofNat w x * BitVec.ofNat w y
      change z.toNat < 2^w ∧ _ ≤ signedOf w z.toNat ∧ signedOf w z.toNat ≤ _
      rw [signedOf_toNat, show z.toInt = _ from BitVec.toInt_mul_of_not_smulOverflow safe]
      exact ⟨z.isLt, prod⟩
    · trivial

/-- Scale by positive powers of two, retaining the signed fallback
when the unsigned products cross a modulus boundary. -/
def Span.shiftBound (a b : Span) (w : Nat) : Bound :=
  if b.lo ≤ b.hi ∧ b.hi < w then
    match a.productWithin ⟨2^b.lo, 2^b.hi⟩ w with
    | some s => some s
    | none =>
      let p := a.signedShift b w
      if fitsSigned w p then some (Constraint.signed w p.1 p.2).bounds else none
  else none

theorem Span.shiftBound_sound {a b : Span} (hx : a.has (maskU w x)) (hy : b.has y) :
    fit (maskU w (maskU w x * 2^y)) (a.shiftBound b w) := by
  unfold shiftBound
  split
  · rename_i counts
    cases hu : a.productWithin ⟨2^b.lo, 2^b.hi⟩ w with
    | some s =>
      simp only
      rw [← hu]
      exact productWithin_sound (b := ⟨2^b.lo, 2^b.hi⟩) (y := 2^y) hx
        ⟨Nat.pow_le_pow_right (by decide : 0 < 2) hy.1,
         Nat.pow_le_pow_right (by decide : 0 < 2) hy.2⟩ w
    | none =>
      simp only
      split
      · rename_i ok
        have bounds := signedShift_sound hx hy
        let v := (BitVec.ofNat w x).toInt * 2^y
        have eq : (BitVec.ofInt w v).toNat = maskU w (maskU w x * 2^y) := by
          have scale : (2 : Int)^y = ↑((2 : Nat)^y) := by simp
          unfold v
          rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, scale,
            BitVec.ofInt_natCast, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mul_mod_mod]
          rfl
        rw [← eq]
        apply Constraint.bounds_sound (c := .signed w (a.signedShift b w).1 (a.signedShift b w).2)
        refine ⟨(BitVec.ofInt w v).isLt, ?_⟩
        simp [fitsSigned] at ok
        rw [signedOf_toNat, BitVec.toInt_ofInt_eq_self (by omega)
          (Int.le_trans ok.1 bounds.1) (Int.lt_of_le_of_lt bounds.2 ok.2)]
        exact bounds
      · trivial
  · trivial

/-- The unsigned endpoints can have different signs. For a negative
word, shift its complement as an unsigned number and complement back.
This reverses the choice of count for each negative endpoint. -/
def Span.ashr (a counts : Span) (w : Nat) : Span :=
  let top := 2^w - 1
  let sign := 2^(w-1)
  ⟨if a.lo < sign then a.lo / 2^counts.hi else top - (top - a.lo) / 2^counts.lo,
   if a.hi < sign then a.hi / 2^counts.lo else top - (top - a.hi) / 2^counts.hi⟩

private theorem mask_fdiv_neg {d : Nat} (lt : x < 2^w) (pos : 0 < d) :
    mask w (Int.fdiv ((x : Int) - 2^w) d) = 2^w - 1 - (2^w - 1 - x) / d := by
  let n := 2^w - 1 - x
  have p : 0 < (2^w : Nat) := Nat.pow_pos (by decide)
  have small : n / d < 2^w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by unfold n; omega)
  have eq : (x : Int) - 2^w = Int.negSucc n := by
    rw [Int.negSucc_eq, show (2^w : Int) = ↑(2^w : Nat) by simp]
    unfold n
    omega
  have dp := Int.ofNat_lt.mpr pos
  rw [eq, Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt dp), Int.negSucc_ediv _ dp]
  change mask w (-((↑n : Int) / ↑d + 1)) = _
  rw [Int.ofNat_ediv_ofNat, ← Int.negSucc_eq, mask,
      show (2^w : Int) = ↑(2^w : Nat) by simp, Int.negSucc_emod _ (Int.ofNat_lt.mpr p),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr small)]
  change _ = 2^w - 1 - n / d
  omega

private theorem Span.ashr_sound {a b : Span} (hx : a.has x) (hy : b.has y) (lt : x < 2^w) :
    (a.ashr b w).has (mask w (Int.fdiv (signedOf w x) (2^y))) := by
  have pow : (Span.mk (2^b.lo) (2^b.hi)).has (2^y) :=
    ⟨Nat.pow_le_pow_right (by decide) hy.1, Nat.pow_le_pow_right (by decide) hy.2⟩
  have pos : 0 < 2^b.lo := Nat.pow_pos (by decide)
  rw [signedOf, show (2^y : Int) = ↑(2^y : Nat) by simp]
  split
  · have small := Nat.lt_of_le_of_lt (Nat.div_le_self x (2^y)) lt
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), Int.ofNat_ediv_ofNat,
        Address.mask_of_lt small]
    have h := quotient_sound hx pow pos
    have down := Nat.div_le_self x (2^y)
    have := Nat.div_le_self (2^w - 1 - a.hi) (2^b.hi)
    simp only [has, quotient, ashr, Word] at *
    split <;> split <;> omega
  · rw [mask_fdiv_neg lt (Nat.pow_pos (by decide))]
    have inv : (Span.mk (2^w - 1 - a.hi) (2^w - 1 - a.lo)).has (2^w - 1 - x) :=
      ⟨Nat.sub_le_sub_left hx.2 _, Nat.sub_le_sub_left hx.1 _⟩
    have h := quotient_sound inv pow pos
    have down := Nat.div_le_self (2^w - 1 - x) (2^y)
    have := Nat.div_le_self a.lo (2^b.hi)
    simp only [has, quotient, ashr, Word] at *
    split <;> split <;> omega

/-- Refine an already defined result. Guard shift counts before computing
powers, and reverse the count endpoints for unsigned right shifts. -/
def scaleBound (op : BinOp) (w : Nat) (a b : Span) : Bound :=
  match op with
  | .sdiv => a.signedQuotient b w
  | .srem => a.signedRemainder b w
  | .mul => a.productBound b w
  | .shl => a.shiftBound b w
  | .ashr => if b.lo ≤ b.hi ∧ b.hi < w then some (a.ashr b w) else none
  | .lshr => if b.lo ≤ b.hi ∧ b.hi < w then some ⟨a.lo / 2^b.hi, a.hi / 2^b.lo⟩ else none
  | _ => none

theorem scaleBound_sound {op : BinOp} {fl : Flags} {a b : Span} {z : Word}
    (hx : a.has (maskU w x)) (hy : b.has (maskU w y))
    (run : evalBinop op fl w x y = some z) : fit z (scaleBound op w a b) := by
  cases op <;> try trivial
  all_goals
    simp [evalBinop, ← and_assoc] at run
    obtain ⟨_, rfl⟩ := run
  case sdiv =>
    exact Span.signedQuotient_sound hx hy
      (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  case srem =>
    rw [Int.mul_comm, ← Int.tmod_def]
    exact Span.signedRemainder_sound hx hy
      (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  case mul => exact Span.productBound_sound hx hy
  case shl => exact Span.shiftBound_sound hx hy
  case ashr =>
    simp only [scaleBound]
    split
    · exact Span.ashr_sound hx hy (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    · trivial
  case lshr =>
    simp only [scaleBound]
    split
    · exact ⟨Nat.div_le_div hx.1 (Nat.pow_le_pow_right (by decide : 0 < 2) hy.2)
                (Nat.ne_of_gt (Nat.pow_pos (by decide))),
             Nat.div_le_div hx.2 (Nat.pow_le_pow_right (by decide : 0 < 2) hy.1)
                (Nat.ne_of_gt (Nat.pow_pos (by decide)))⟩
    · trivial

def binary (op : BinOp) (fl : Flags) (m : Nat) (a b : Span) : Value :=
  if op == .and then some (some (a.bitAnd b))
  else if op == .xor then some (some (a.bitXor b))
  else if op == .sub && rangeOK .sub fl m a b then
    some (a.difference b m)
  else if op == .or && decide (a.mayOnes &&& b.mayOnes = 0 ∧ a.hi + b.hi < 2^m) then
    some (some ⟨a.lo + b.lo, a.hi + b.hi⟩)
  else if op == .or && !fl.disjoint then some (some (a.bitOr b))
  else if opSafeWide op fl m || shiftOK op fl m a b || rangeOK op fl m a b then
    match op with
    | .add => some (a.sum b m)
    | .udiv => some (some (a.quotient b))
    | .urem => some (some (a.remainder b))
    | _ => some (scaleBound op m a b)
  else none

private theorem shift_sound {op : BinOp} {fl : Flags} {a b : Span}
    (hx : a.has (maskU w x)) (hy : b.has (maskU w y)) (ok : shiftOK op fl w a b = true) :
    evalBinop op fl w x y ≠ none := by
  have lt : y % 2^w < w :=
    Nat.lt_of_le_of_lt hy.2 (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)
  cases op <;> simp [shiftOK] at ok
  case shl => simp [evalBinop, Nat.not_le_of_lt lt, ok]
  all_goals
    rcases ok.2 with plain | aligned
    · simp [evalBinop, Nat.not_le_of_lt lt, plain]
    · have zero := Span.exactShift_sound hx hy aligned
      simp [maskU] at zero
      simp [evalBinop, Nat.not_le_of_lt lt, zero]

theorem binary_sound (op : BinOp) (fl : Flags) (w x y : Nat) {a b : Span}
    (hx : a.has (maskU w x)) (hy : b.has (maskU w y)) :
    satisfies (evalBinary op fl w (.word x) (.word y)) (binary op fl w a b) := by
  unfold binary
  split
  · rename_i ok
    have eq : op = .and := by cases op <;> first | rfl | contradiction
    subst op
    exact ⟨_, by simp [evalBinary, deferred, evalBinop, maskU], Span.bitAnd_sound hx hy⟩
  split
  · rename_i ok
    have eq : op = .xor := by cases op <;> first | rfl | contradiction
    subst op
    exact ⟨_, by simp [evalBinary, deferred, evalBinop, maskU], Span.bitXor_sound hx hy⟩
  split
  · rename_i ok
    have eq : op = .sub := by
      have h := (Bool.and_eq_true_iff.mp ok).1
      cases op <;> first | rfl | contradiction
    subst op
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp
      (range_sound hx hy (Bool.and_eq_true_iff.mp ok).2)
    refine ⟨z, by simp [evalBinary, deferred, hz], ?_⟩
    simp only [evalBinop, BitVec.toNat_ofNat] at hz
    split at hz <;> try contradiction
    split at hz <;> try contradiction
    rw [← Option.some.inj hz]
    exact Span.difference_sound hx hy (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  split
  · rename_i ok
    have eq : op = .or := by
      have h := (Bool.and_eq_true_iff.mp ok).1
      cases op <;> first | rfl | contradiction
    subst op
    have chk := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    have disj := Span.disjoint hx hy chk.1
    have lt := Nat.lt_of_le_of_lt (Nat.add_le_add hx.2 hy.2) chk.2
    have sum := BitVec.add_eq_or_of_and_eq_zero (BitVec.ofNat w x) (BitVec.ofNat w y)
      (BitVec.eq_of_toNat_eq (by simpa [maskU] using disj))
    refine ⟨maskU w x + maskU w y, ?_, Nat.add_le_add hx.1 hy.1, Nat.add_le_add hx.2 hy.2⟩
    unfold maskU at disj lt ⊢
    simp [evalBinary, deferred, evalBinop, disj, ← sum, Nat.mod_eq_of_lt lt]
  split
  · rename_i ok
    have eq : op = .or := by
      have h := (Bool.and_eq_true_iff.mp ok).1
      cases op <;> first | rfl | contradiction
    subst op
    have plain : fl.disjoint = false := by simpa using (Bool.and_eq_true_iff.mp ok).2
    exact ⟨_, by simp [evalBinary, deferred, evalBinop, plain, maskU], Span.bitOr_sound hx hy⟩
  split
  · rename_i ok
    have good : evalBinop op fl w x y ≠ none := by
      rcases Bool.or_eq_true_iff.mp ok with old | range
      · rcases Bool.or_eq_true_iff.mp old with wide | shift
        · exact evalBinop_ne_none_of_opSafeWide _ _ _ _ _ wide
        · exact shift_sound hx hy shift
      · exact range_sound hx hy range
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp good
    have result : evalBinary op fl w (.word x) (.word y) = some (.word z) := by
      cases op <;> simp [evalBinary, deferred, hz]
    have scaled := scaleBound_sound hx hy hz
    cases op <;> try exact ⟨z, result, scaled⟩
    case add =>
      simp [evalBinop, ← and_assoc] at hz
      obtain ⟨_, rfl⟩ := hz
      exact ⟨_, result, Span.sum_sound hx hy (Nat.mod_lt _ (Nat.two_pow_pos w))
        (Nat.mod_lt _ (Nat.two_pow_pos w))⟩
    all_goals
      simp [opSafeWide, shiftOK, rangeOK] at ok
      simp [evalBinop] at hz
      rcases hz with ⟨_, rfl⟩
    case udiv => exact ⟨_, result, Span.quotient_sound hx hy ok.1⟩
    case urem => exact ⟨_, result, Span.remainder_sound hx hy ok.1⟩
  · trivial

def put (e : Env) (n : String) (v : Value) : Env :=
  let rest := e.filter (·.1 != n)
  match v with
  | none => rest
  | some b => (n, b) :: rest

theorem lookup_put (e : Env) (m n : String) (v : Value) :
    lookup (put e n v) m = if m = n then v else lookup e m := by
  by_cases eq : m = n
  · subst m
    cases v <;> simp [put, lookup, List.find?_filter]
  · have same : (fun a : String × Bound => decide ((a.1 != n) = true ∧ (a.1 == m) = true)) =
        (fun a => a.1 == m) := by
      funext a
      by_cases h : a.1 = m <;> simp [h, eq]
    cases v <;> simp only [put, lookup, List.find?_filter, List.find?_cons, same, beq_eq_false_iff_ne.mpr (Ne.symm eq), ite_eq_right eq] <;> rfl

theorem other {n m : String} (v : Scalar) (ne : m ≠ n) :
    (r.set n v).get m = r.get m := by
  have eq : (fun a : String × Scalar => decide ((a.1 != n) = true ∧ (a.1 == m) = true)) =
      (fun a => a.1 == m) := by
    funext a
    by_cases h : a.1 = m <;> simp [h, ne]
  simp only [Rt.set, Rt.get, List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm ne), List.find?_filter, eq]

/-- At block entry, consecutive phis share the predecessor snapshot. After
a checked operation, consecutive projections share its aggregate result. -/
inductive Source where
  | phi (pred : String) (regs : Env)
  | pair (name : String) (bits : Nat)

structure State where
  regs : Env
  source : Option Source

def projection (w : Nat) : Nat → Value
  | 0 => some (some (clip w none))
  | 1 => some (some ⟨0, 1⟩)
  | _ => none

def Snapshot (r : Rt) : Option Source → Prop
  | none => True
  | some (.phi p src) => r.pred = p ∧ Holds r.phiSource src
  | some (.pair n w) => ∀ i, satisfies (r.project (.reg n) i) (projection w i)

def projectValue : Option Source → Val → Nat → Value
  | some (.pair n w), .reg m, i => if n = m then projection w i else none
  | _, _, _ => none

theorem projectValue_sound {src : Option Source} (h : Snapshot r src) (v : Val) (idx : Nat) :
    satisfies (r.project v idx) (projectValue src v idx) := by
  unfold projectValue
  split
  · split
    · subst_vars
      exact h idx
    · trivial
  · trivial

def Valid (r : Rt) (a : State) := Holds r a.regs ∧ Snapshot r a.source

def width (w : Nat) := if w == 0 then 32 else w

/-- Preserve the common allocation identity across arbitrary GEP paths.
Offset wrapping may require the entire displacement interval. -/
def address : Bound → Bound
  | none => none
  | some s =>
    let b := blockOf s.lo
    if b == blockOf s.hi then
      let offsets : Span := ⟨0, 2^64-1⟩
      some (reduce ⟨⟨0, ptrOf b offsets.hi⟩, [.addr b offsets]⟩).unsigned
    else none

theorem address_sound {b : Bound} (h : fit x b) (base : blockOf y = blockOf x) :
    fit y (address b) := by
  cases b with
  | none => trivial
  | some s =>
    simp only [address]
    split <;> try trivial
    rename_i same
    have eq : blockOf y = blockOf s.lo := by
      rw [base]
      exact Nat.le_antisymm (Nat.le_trans (Nat.div_le_div_right h.2)
        (Nat.le_of_eq (beq_iff_eq.mp same).symm)) (Nat.div_le_div_right h.1)
    have ht : (Constraint.addr (blockOf s.lo) ⟨0, 2^64-1⟩).has y :=
      ⟨eq, Nat.zero_le _, Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))⟩
    apply ((reduce_exact _ _).mpr ?_).1
    exact ⟨⟨Nat.zero_le _, (Constraint.bounds_sound ht).2⟩, by simp [ht]⟩

/-- With a common quotient, truncation subtracts the same multiple of the
destination modulus throughout the interval. For signed preservation check
one endpoint and that neither interval changes sign. -/
def truncateValue (fw tw : Nat) (fl : Flags) (s : Span) : Value :=
  if s.lo / 2^tw = s.hi / 2^tw then
    let t : Span := ⟨maskU tw s.lo, maskU tw s.hi⟩
    let signedOK := signedOf fw s.lo = signedOf tw t.lo ∧
      ((s.hi < 2^(fw-1) ∧ t.hi < 2^(tw-1)) ∨ (2^(fw-1) ≤ s.lo ∧ 2^(tw-1) ≤ t.lo))
    if (fl.nuw = true → s.hi < 2^tw) ∧ (fl.nsw = true → signedOK) then some (some t)
    else none
  else if fl.nuw || fl.nsw then none
  else some (some (clip tw none))

theorem truncateValue_sound {s : Span} {fw tw : Nat} (fl : Flags)
    (h : s.has (maskU fw x)) :
    satisfies (some (evalTrunc fw tw fl (.word x))) (truncateValue fw tw fl s) := by
  let u := maskU fw x
  have defined (uw : fl.nuw = true → u < 2^tw)
      (sw : fl.nsw = true → signedOf fw u = signedOf tw (maskU tw u)) :
      evalTrunc fw tw fl (.word x) = .word (maskU tw u) := by
    have eq := (trunc_defined_iff fw tw fl x).mpr ⟨uw, sw⟩
    cases he : evalTrunc fw tw fl (.word x) <;> simp [he, Scalar.concrete] at eq
    exact congrArg Scalar.word eq
  change s.has u at h
  unfold truncateValue
  split
  · rename_i same
    dsimp only
    split
    · rename_i ok
      obtain ⟨bounds, offset⟩ := Span.maskWithin_sound h same
      refine ⟨maskU tw u, congrArg some (defined
        (fun on => Nat.lt_of_le_of_lt h.2 (ok.1 on)) ?_), bounds⟩
      intro on
      obtain ⟨eq, halves⟩ := ok.2 on
      simp only [signedOf, Span.has, Word] at eq halves h bounds ⊢
      split at eq <;> split at eq <;> split <;> split <;>
        simp only [maskU] at * <;> omega
    · trivial
  split
  · trivial
  · rename_i off
    simp at off
    refine ⟨maskU tw u, congrArg some (defined (by simp [off]) (by simp [off])), ?_⟩
    exact clip_sound (x := u) (b := none) trivial tw

/-- Transfer a nonnegative signed interval through sign extension. Wider
runtime words are deliberately left unbounded, since sext reads them raw. -/
def signExtend (fw tw : Nat) : Bound → Bound
  | none => none
  | some s =>
    if s.hi < 2^(fw-1) ∧ s.hi < 2^(tw-1) then
      some (reduce ⟨⟨0, 2^tw-1⟩, [.signed tw s.lo s.hi]⟩).unsigned
    else none

theorem signExtend_sound {b : Bound} (h : fit x b) (fw tw : Nat) :
    fit (mask tw (signedOf fw x)) (signExtend fw tw b) := by
  cases b with
  | none => trivial
  | some s =>
    simp only [signExtend]
    split <;> try trivial
    rename_i ok
    have src := Nat.lt_of_le_of_lt h.2 ok.1
    have dst := Nat.lt_of_le_of_lt h.2 ok.2
    have lt : x < 2^tw := Nat.lt_of_lt_of_le dst (Nat.pow_le_pow_right (by decide) (by omega))
    rw [signedOf, ite_eq_left src, Address.mask_of_lt lt]
    apply ((reduce_exact _ _).mpr ?_).1
    refine ⟨⟨Nat.zero_le _, Nat.le_sub_one_of_lt lt⟩, ?_⟩
    simp [Constraint.has, lt, signedOf, dst, h.1, h.2]

abbrev totalScalar := ScalarOp.preservesWords

private def leadingZeros (w x : Nat) : Nat :=
  if x = 0 then w else w - 1 - x.log2

private theorem leadingZeros_anti (w : Nat) (h : x ≤ y) :
    leadingZeros w y ≤ leadingZeros w x := by
  by_cases hx : x = 0
  · subst x
    simp only [leadingZeros, ↓reduceIte]
    split <;> omega
  have hy : y ≠ 0 := by omega
  have le := (Nat.le_log2 hy).mpr (Nat.le_trans (Nat.log2_self_le hx) h)
  simp only [leadingZeros, hx, hy, ↓reduceIte]
  omega

/-- Leading zeros decrease as the masked input increases. Zero contributes
the full width only when the call defines its result there. -/
def Span.leadingZeros (s : Span) (w : Nat) : Span :=
  ⟨Reduced.leadingZeros w s.hi, Reduced.leadingZeros w s.lo⟩

theorem Span.leadingZeros_sound {s : Span} {flag : Int} {v : Scalar}
    (hx : s.has (maskU w x)) (ok : flag = 0 ∨ flag = 1 ∧ 0 < s.lo)
    (run : BitCount.leading.eval w [.word x, .word (mask w flag)] = some v) :
    ∃ n, v = .word n ∧ (s.leadingZeros w).has n := by
  refine ⟨Reduced.leadingZeros w (maskU w x), ?_,
    leadingZeros_anti w hx.2, leadingZeros_anti w hx.1⟩
  by_cases hz : maskU w x = 0
  · have hf : flag = 0 := ok.resolve_right fun h =>
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le h.2 hx.1)) hz
    simp [BitCount.eval, guard, hz, hf, mask] at run
    simp [Reduced.leadingZeros, hz, ← run]
  · simp [BitCount.eval, guard, failure, hz, Option.bind_eq_some_iff] at run
    simp [Reduced.leadingZeros, hz, ← run.2]

/-- For a fixed count, each output bit selects one bit of the concatenation.
Consequently the same shift transports both required and possible ones. -/
private theorem funnel_and (left : Bool) (a b c d : Nat) (n : BitVec w) :
    (funnel left (.ofNat w a) (.ofNat w b) n).toNat &&&
      (funnel left (.ofNat w c) (.ofNat w d) n).toNat =
    (funnel left (.ofNat w (a &&& c)) (.ofNat w (b &&& d)) n).toNat := by
  rw [← BitVec.toNat_and, BitVec.ofNat_and, BitVec.ofNat_and]
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, funnel_bit _ _ _ _ i hi, funnel_bit _ _ _ _ i hi,
    funnel_bit _ _ _ _ i hi, ← BitVec.and_append, BitVec.getLsbD_and]

private def Span.funnelAt (left : Bool) (a b : Span) (n : BitVec w) : Span :=
  -- Zero selects a whole operand. Keep even a non-aligned interval intact.
  if n.toNat % w = 0 then (if left then a else b)
  else
    let shift := fun x y => (funnel left (.ofNat w x) (.ofNat w y) n).toNat
    ⟨shift a.mustOnes b.mustOnes, shift a.mayOnes b.mayOnes⟩

private theorem Span.funnelAt_sound {a b : Span} (left : Bool) (n : BitVec w)
    (hx : a.has (maskU w x)) (hy : b.has (maskU w y)) :
    (funnelAt left a b n).has (funnel left (.ofNat w x) (.ofNat w y) n).toNat := by
  unfold funnelAt
  split
  · rename_i zero
    simp only [funnel, zero, Nat.sub_zero, BitVec.ushiftRight_eq_zero (Nat.le_refl w),
      BitVec.shiftLeft_eq_zero (Nat.le_refl w)]
    cases left <;> simp <;> assumption
  have masked (v : Nat) : BitVec.ofNat w (maskU w v) = BitVec.ofNat w v := by
    change BitVec.ofNat w (BitVec.ofNat w v).toNat = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← masked x, ← masked y]
  apply Constraint.bounds_sound (c := .bits _ _)
  constructor
  · rw [funnel_and, mustOnes_sound hx, mustOnes_sound hy]
  · rw [funnel_and, mayOnes_sound hx, mayOnes_sound hy]

private def Span.hullThrough (f : Nat → Span) : Nat → Span
  | 0 => f 0
  | i + 1 =>
    let prev := hullThrough f i
    let next := f (i + 1)
    ⟨min prev.lo next.lo, max prev.hi next.hi⟩

private theorem Span.hullThrough_sound {f : Nat → Span} {i k : Nat}
    (le : i ≤ k) (hx : (f i).has x) : (hullThrough f k).has x := by
  induction k with
  | zero => simpa [hullThrough, Nat.eq_zero_of_le_zero le] using hx
  | succ k ih =>
    rw [hullThrough]
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · subst i
      exact ⟨Nat.le_trans (Nat.min_le_right ..) hx.1, Nat.le_trans hx.2 (Nat.le_max_right ..)⟩
    · have prev := ih (Nat.le_of_lt_succ lt)
      exact ⟨Nat.le_trans (Nat.min_le_left ..) prev.1, Nat.le_trans prev.2 (Nat.le_max_left ..)⟩

/-- The first width consecutive counts cover every residue. Reducing the
offset from the lower bound keeps the representative inside the span. -/
theorem Span.funnelOffset {count : Span} {n : BitVec w} (h : count.has n.toNat) :
    ∃ i ≤ min (count.hi - count.lo) (w - 1),
      (BitVec.ofNat w (count.lo + i)).toNat % w = n.toNat % w := by
  let i := (n.toNat - count.lo) % w
  have le : i ≤ n.toNat - count.lo := Nat.mod_le ..
  have lt := n.isLt
  obtain ⟨lo, hi⟩ := h
  refine ⟨i, Nat.le_min.mpr ⟨Nat.le_trans le (Nat.sub_le_sub_right hi _), ?_⟩, ?_⟩
  · by_cases hw : w = 0
    · subst w
      simp only [Nat.pow_zero] at lt
      omega
    exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show count.lo + i < 2^w by omega)]
    unfold i
    rw [Nat.add_mod_mod, Nat.add_sub_of_le lo]

def Span.funnelBounds (left : Bool) (w : Nat) (a b count : Span) : Bound :=
  some (hullThrough (fun i => funnelAt left a b (.ofNat w (count.lo + i)))
    (min (count.hi - count.lo) (w - 1)))

theorem Span.funnelBounds_sound {a b c : Bound} {z : Nat} (left : Bool) (w : Nat)
    (hx : fit x a) (hy : fit y b) (hz : fit z c) :
    fit (funnel left (.ofNat w x) (.ofNat w y) (.ofNat w z)).toNat
      (funnelBounds left w (clip w a) (clip w b) (clip w c)) := by
  obtain ⟨i, le, eq⟩ := funnelOffset (n := BitVec.ofNat w z) (clip_sound hz w)
  apply hullThrough_sound le
  have h := funnelAt_sound left (BitVec.ofNat w ((clip w c).lo + i)) (clip_sound hx w)
    (clip_sound hy w)
  simpa only [funnel, eq] using h

/-- Unsigned minimum and maximum are monotone in both masked operands. -/
def Span.limit (high : Bool) (a b : Span) : Span :=
  if high then ⟨max a.lo b.lo, max a.hi b.hi⟩ else ⟨min a.lo b.lo, min a.hi b.hi⟩

theorem Span.limit_sound {a b : Bound} (high : Bool) (w : Nat)
    (hx : fit x a) (hy : fit y b) :
    (Span.limit high (clip w a) (clip w b)).has
      (extremum false high (BitVec.ofNat w x) (.ofNat w y)).toNat := by
  have ax := clip_sound hx w
  have ay := clip_sound hy w
  simp only [Span.has, maskU, Word, ← BitVec.toNat_ofNat] at ax ay
  cases high <;> simp only [Span.limit, Span.has, Word, extremum_toNat,
    Bool.false_eq_true, ↓reduceIte] <;> split <;> omega

/-- Take extrema in signed order and intersect with the representable range.
Even a sign-crossing input can yield a one-sided result. Convert back to
word order only after the intersection. -/
def Span.signedLimit (high : Bool) (w : Nat) (a b : Span) : Span :=
  let p := signedSpan w a
  let q := signedSpan w b
  let edge := fun x y : Int => if high then max x y else min x y
  let sign := (2^(w-1) : Int)
  (Constraint.signed w (max (-sign) (edge p.1 q.1)) (min (sign - 1) (edge p.2 q.2))).bounds

private theorem signedInput {a : Bound} (w : Nat) (hx : fit x a) :
    (signedSpan w (clip w a)).1 ≤ (BitVec.ofNat w x).toInt ∧
    (BitVec.ofNat w x).toInt ≤ (signedSpan w (clip w a)).2 := by
  have h := signedSpan_sound (clip_sound hx w) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  simpa only [maskU, ← BitVec.toNat_ofNat, signedOf_toNat] using h

theorem Span.signedLimit_sound {a b : Bound} (high : Bool) (w : Nat)
    (hx : fit x a) (hy : fit y b) :
    (Span.signedLimit high w (clip w a) (clip w b)).has
      (extremum true high (BitVec.ofNat w x) (.ofNat w y)).toNat := by
  have ax := signedInput w hx
  have ay := signedInput w hy
  unfold Span.signedLimit
  apply Constraint.bounds_sound
  simp only [Constraint.has, signedOf_toNat]
  refine ⟨BitVec.isLt _, Int.max_le.mpr ⟨BitVec.le_toInt _, ?_⟩,
    Int.le_min.mpr ⟨BitVec.toInt_le, ?_⟩⟩
  all_goals
    have eq := extremum_value true high (BitVec.ofNat w x) (.ofNat w y)
    cases high <;> simp only [Bool.false_eq_true, ↓reduceIte] at eq ⊢ <;> omega

/-- Unsigned addition clamps both endpoints to the largest word. For
subtraction the second interval reverses and Nat subtraction clamps at zero. -/
def Span.unsignedSat (minus : Bool) (w : Nat) (a b : Span) : Span :=
  if minus then ⟨a.lo - b.hi, a.hi - b.lo⟩
  else ⟨min (2^w - 1) (a.lo + b.lo), min (2^w - 1) (a.hi + b.hi)⟩

theorem Span.unsignedSat_sound {a b : Bound} (minus : Bool) (w : Nat)
    (hx : fit x a) (hy : fit y b) :
    (Span.unsignedSat minus w (clip w a) (clip w b)).has
      (saturate false minus (BitVec.ofNat w x) (.ofNat w y)).toNat := by
  have ax := clip_sound hx w
  have ay := clip_sound hy w
  simp only [Span.has, maskU, Word, ← BitVec.toNat_ofNat] at ax ay
  have eq := saturate_unsigned minus (BitVec.ofNat w x) (.ofNat w y)
  have lt := (BitVec.ofNat w x).isLt
  rw [show (2^w : Int) = ↑(2^w : Nat) by simp] at eq
  cases minus <;> simp only [Span.unsignedSat, Span.has, Word, Bool.false_eq_true,
    ↓reduceIte] at eq ⊢ <;> omega

/-- Intersect sign-crossing inputs with the signed type before adding
or subtracting. Both endpoints can saturate at the same extreme. -/
def Span.signedSat (minus : Bool) (w : Nat) (a b : Span) : Span :=
  if w = 0 then ⟨0, 0⟩ else
  let sign := (2^(w-1) : Int)
  let clamp := fun z => max (-sign) (min (sign - 1) z)
  let p := signedSpan w a
  let q := signedSpan w b
  let lo := max (-sign) p.1
  let hi := min (sign - 1) p.2
  let lo' := max (-sign) q.1
  let hi' := min (sign - 1) q.2
  (Constraint.signed w (clamp (if minus then lo - hi' else lo + lo'))
    (clamp (if minus then hi - lo' else hi + hi'))).bounds

theorem Span.signedSat_sound {a b : Bound} (minus : Bool) (w : Nat)
    (hx : fit x a) (hy : fit y b) :
    (Span.signedSat minus w (clip w a) (clip w b)).has
      (saturate true minus (BitVec.ofNat w x) (.ofNat w y)).toNat := by
  unfold Span.signedSat
  split
  · subst w
    exact ⟨Nat.zero_le _, Nat.le_sub_one_of_lt (BitVec.isLt _)⟩
  · have input {c : Bound} {n : Nat} (h : fit n c) :=
      And.intro (Int.max_le.mpr ⟨BitVec.le_toInt _, (signedInput w h).1⟩)
        (Int.le_min.mpr ⟨BitVec.toInt_le, (signedInput w h).2⟩)
    have ax := input hx
    have ay := input hy
    have mono {i j k l : Int} (h : i ≤ j) : max k (min l i) ≤ max k (min l j) := by
      omega
    apply Constraint.bounds_sound
    simp only [Constraint.has, signedOf_toNat, saturate_signed (show 0 < w by omega)]
    refine ⟨BitVec.isLt _, mono ?_, mono ?_⟩
    all_goals cases minus <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Under bit inclusion, equal populations force equal low words. -/
theorem population_mono (h : ∀ i ∈ List.range w, x.testBit i → y.testBit i) :
    (List.range w).countP x.testBit ≤ (List.range w).countP y.testBit ∧
    ((List.range w).countP x.testBit = (List.range w).countP y.testBit →
      maskU w x = maskU w y) := by
  refine ⟨List.countP_mono_left h, ?_⟩
  intro counts
  have sub : ((List.range w).filter x.testBit).Sublist ((List.range w).filter y.testBit) := by
    refine List.sublist_filter_iff.mpr ⟨_, List.filter_sublist (p := x.testBit), ?_⟩
    symm
    apply List.filter_eq_self.mpr
    intro i hi
    exact h i (List.mem_filter.mp hi).1 (List.mem_filter.mp hi).2
  simp only [List.countP_eq_length_filter] at counts
  have eq := sub.eq_of_length counts
  apply Nat.eq_of_testBit_eq
  intro i
  have mem := congrArg (fun l : List Nat => i ∈ l) eq
  apply Bool.eq_iff_iff.mpr
  simpa [maskU] using Iff.of_eq mem

/-- Excluding either mask from the numeric interval excludes its count too.
Numeric endpoint counts alone can miss extrema in the interior. -/
def Span.population (s : Span) (w : Nat) : Span :=
  let must := s.mustOnes
  let may := s.mayOnes
  ⟨(List.range w).countP must.testBit + (if maskU w must < s.lo then 1 else 0),
   (List.range w).countP may.testBit - (if s.hi < maskU w may then 1 else 0)⟩

theorem Span.population_sound {b : Bound} (w : Nat) (hx : fit x b) :
    ((clip w b).population w).has ((List.range w).countP x.testBit) := by
  have masked := clip_sound hx w
  have lower := population_mono (w := w) (x := (clip w b).mustOnes) (y := x) (by
    intro i hi bit
    have eq := congrArg (fun n : Nat => n.testBit i) (mustOnes_sound masked)
    simpa [maskU, List.mem_range.mp hi, bit] using eq)
  have upper := population_mono (w := w) (x := x) (y := (clip w b).mayOnes) (by
    intro i hi bit
    have eq := congrArg (fun n : Nat => n.testBit i) (mayOnes_sound masked)
    simpa [maskU, List.mem_range.mp hi, bit] using eq)
  simp only [Span.has, population]
  constructor
  · split
    · rename_i excluded
      exact Nat.lt_of_le_of_ne lower.1 fun eq =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le excluded masked.1) (lower.2 eq)
    · exact lower.1
  · split
    · rename_i excluded
      apply Nat.le_sub_one_of_lt
      exact Nat.lt_of_le_of_ne upper.1 fun eq =>
        Nat.ne_of_lt (Nat.lt_of_le_of_lt masked.2 excluded) (upper.2 eq)
    · exact upper.1

/-- Group reversal permutes bit positions, so reverse the required and
possible ones separately. Numeric endpoints need not give the extrema. -/
def Span.reversed (s : Span) (k n : Nat) : Span :=
  ⟨reverseGroups k s.mustOnes n, reverseGroups k s.mayOnes n⟩

theorem Span.reversed_sound {s : Span} {k n : Nat} (hk : 0 < k) (hw : k * n ≤ w)
    (hx : s.has (maskU w x)) :
    (s.reversed k n).has (reverseGroups k x n) := by
  apply Constraint.bounds_sound (c := .bits (reverseGroups k s.mustOnes n)
    (reverseGroups k s.mayOnes n))
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro b
  all_goals
    have hi := Nat.mod_lt b hk
    rw [← Nat.div_add_mod b k, Nat.testBit_and, reverseGroups_bit _ _ _ _ _ hi,
      reverseGroups_bit _ _ _ _ _ hi]
    by_cases h : b / k < n
    · have pred : n - 1 < n := Nat.sub_lt (Nat.zero_lt_of_lt h) (by decide)
      have lt := Nat.mul_le_mul_left k (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt
        (Nat.sub_le _ (b / k)) pred))
      rw [Nat.mul_succ] at lt
      have inside : k * (n - 1 - b / k) + b % k < w := by omega
      let bit := fun y : Nat => y.testBit (k * (n - 1 - b / k) + b % k)
      first
      | simpa [bit, maskU, inside, h] using congrArg bit (mustOnes_sound hx)
      | simpa [bit, maskU, inside, h] using congrArg bit (mayOnes_sound hx)
    · simp [h]

private def trailingCount (w x : Nat) : Nat :=
  ((List.range w).find? x.testBit).getD w

private theorem lowBits_zero {k : Nat} (h : k ≤ trailingCount w x) :
    x % 2^k = 0 := by
  have low : ∀ i, i < k → x.testBit i = false := by
    intro i hi
    unfold trailingCount at h
    cases found : (List.range w).find? x.testBit with
    | none =>
      rw [found] at h
      simpa using ((List.find?_range_eq_none.mp found) i (Nat.lt_of_lt_of_le hi h))
    | some j =>
      rw [found] at h
      simpa using ((List.find?_range_eq_some.mp found).2.2 i (Nat.lt_of_lt_of_le hi h))
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · simp [hi, low i hi]
  · simp [hi]

/-- A non-singleton interval contains an odd value. Above its highest
differing bit, every value shares a prefix. Only the lower endpoint can
have zeros in the entire varying suffix. -/
def Span.trailingZeros (s : Span) (w : Nat) : Span :=
  let n := trailingCount w s.lo
  if s.lo = s.hi then ⟨n, n⟩ else ⟨0, max n (s.lo ^^^ s.hi).log2⟩

private theorem Span.trailingCount_mem {s : Span} (hx : s.has x) :
    (s.trailingZeros w).has (trailingCount w x) := by
  unfold trailingZeros
  dsimp only
  split
  · rename_i eq
    have ex := Nat.le_antisymm (Nat.le_trans hx.2 (Nat.le_of_eq eq.symm)) hx.1
    rw [ex]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨Nat.zero_le _, ?_⟩
  let k := (s.lo ^^^ s.hi).log2 + 1
  by_cases h : k ≤ trailingCount w x
  · have shared : x >>> k = s.lo >>> k := sharedPrefix hx
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at shared
    have eq := Nat.mod_add_div x (2^k)
    rw [lowBits_zero h, Nat.zero_add, shared] at eq
    have ex := Nat.le_antisymm (eq ▸ Nat.mul_div_le s.lo (2^k) : x ≤ s.lo) hx.1
    rw [ex]
    exact Nat.le_max_left ..
  · exact Nat.le_trans (Nat.le_of_lt_succ (Nat.lt_of_not_ge h)) (Nat.le_max_right ..)

theorem Span.trailingZeros_sound {s : Span} {flag : Int} {v : Scalar}
    (hx : s.has (maskU w x)) (ok : flag = 0 ∨ flag = 1 ∧ 0 < s.lo)
    (run : BitCount.trailing.eval w [.word x, .word (mask w flag)] = some v) :
    ∃ n, v = .word n ∧ (s.trailingZeros w).has n := by
  refine ⟨trailingCount w (maskU w x), ?_, trailingCount_mem hx⟩
  by_cases hz : maskU w x = 0
  · have hf : flag = 0 := ok.resolve_right fun h =>
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le h.2 hx.1)) hz
    simp [BitCount.eval, guard, hz, hf, mask] at run
    have empty : (List.range w).find? (Nat.testBit 0) = none := by simp [List.find?_eq_none]
    simp [trailingCount, hz, ← run, empty]
  · simp [BitCount.eval, guard, failure, hz, Option.bind_eq_some_iff] at run
    exact run.2.symm

def scalarTransfer (e : Env) (w : Nat) (op : ScalarOp) (args : List Val) : Value :=
  match op, args with
  | .reverse kind, [u] => do
    let a ← read e w u
    let s := clip w a
    return some (match kind with
      | .bits => s.reversed 1 w
      | .bytes => s.reversed 8 (w / 8))
  | .reverse _, _ => none
  | .count kind, [u, .int _ flag] => do
    let a ← read e w u
    let s := clip w a
    guard (flag = 0 ∨ flag = 1 ∧ 0 < s.lo)
    match kind with
    | .leading => return some (s.leadingZeros w)
    | .trailing => return some (s.trailingZeros w)
    | .population => none
  | .funnelShift left, [u, v, n] => do
    let a ← read e w u
    let b ← read e w v
    let c ← read e w n
    return Span.funnelBounds left w (clip w a) (clip w b) (clip w c)
  | .funnelShift _, _ => none
  | .limit signed high, [u, v] => do
    let a ← read e w u
    let b ← read e w v
    return some (if signed then Span.signedLimit high w (clip w a) (clip w b)
                 else Span.limit high (clip w a) (clip w b))
  | .limit .., _ => none
  | .saturate signed minus, [u, v] => do
    let a ← read e w u
    let b ← read e w v
    return some (if signed then Span.signedSat minus w (clip w a) (clip w b)
                 else Span.unsignedSat minus w (clip w a) (clip w b))
  | .saturate .., _ => none
  | .count .population, [u] => do
    let a ← read e w u
    return some ((clip w a).population w)
  | .count _, _ => none
  | _, _ => do
    guard (totalScalar op && args.all fun v => (read e w v).isSome)
    some none

def scalarValue (e : Env) (c : Call) : Value := do
  let (op, w) ← scalarCall c
  scalarTransfer e w op c.args

/-- Join alternatives as full words. In particular, a pointer in a register
can carry a block above the low 64 bits. -/
def joinValues : Value → Value → Value
  | some (some a), some (some b) => some (some ⟨min a.lo b.lo, max a.hi b.hi⟩)
  | some _, some _ => some none
  | _, _ => none

private theorem joinValues_sound {x y : Option Scalar} {a b : Value}
    (hx : satisfies x a) (hy : satisfies y b) :
    satisfies x (joinValues a b) ∧ satisfies y (joinValues a b) := by
  match a, b with
  | none, _ | some none, none | some (some _), none => exact ⟨trivial, trivial⟩
  | some a, some b =>
    obtain ⟨u, rfl, hu⟩ := hx
    obtain ⟨v, rfl, hv⟩ := hy
    cases a <;> cases b <;> try exact ⟨⟨u, rfl, trivial⟩, ⟨v, rfl, trivial⟩⟩
    exact ⟨⟨u, rfl, Nat.le_trans (Nat.min_le_left ..) hu.1,
                    Nat.le_trans hu.2 (Nat.le_max_left ..)⟩,
           ⟨v, rfl, Nat.le_trans (Nat.min_le_right ..) hv.1,
                    Nat.le_trans hv.2 (Nat.le_max_right ..)⟩⟩

/-- A proven choice only requires its selected operand to be defined.
An unknown *defined* condition must cover both alternatives. -/
def selectValue (cond : Bound) (a b : Value) : Value :=
  match cond with
  | some s => if s.hi = 0 then b else if 0 < s.lo then a else joinValues a b
  | none => joinValues a b

theorem selectValue_sound {cond : Bound} {z : Word} {x y : Option Scalar} {a b : Value}
    (hc : fit z cond) (hx : satisfies x a) (hy : satisfies y b) :
    satisfies (if z != 0 then x else y) (selectValue cond a b) := by
  have both : satisfies (if z != 0 then x else y) (joinValues a b) := by
    split
    · exact (joinValues_sound hx hy).1
    · exact (joinValues_sound hx hy).2
  cases cond with
  | none => exact both
  | some s =>
    simp only [fit, Span.has, Word] at hc
    simp only [selectValue]
    by_cases zero : s.hi = 0
    · simpa [zero, show z = 0 from Nat.eq_zero_of_le_zero (zero ▸ hc.2)] using hy
    by_cases pos : 0 < s.lo
    · simpa [zero, pos, show z ≠ 0 from Nat.ne_of_gt (Nat.lt_of_lt_of_le pos hc.1)] using hx
    simpa [zero, pos] using both

private def flagSpan (yes no : Bool) : Span :=
  if yes then ⟨1, 1⟩ else if no then ⟨0, 0⟩ else ⟨0, 1⟩

/-- Compare masked integer intervals. Packed pointers have different
equality and ordering rules, so retain both outcomes for them. -/
def compareSpan (pred : IcmpPred) (ty : IcmpType) (left right : Bound) : Span :=
  match ty with
  | .ptr => ⟨0, 1⟩
  | .int w =>
    let m := width w
    let a := clip m left
    let b := clip m right
    let same := a.lo == a.hi && a.lo == b.lo && b.lo == b.hi
    let apart := a.hi < b.lo || b.hi < a.lo
    let u := signedSpan m a
    let v := signedSpan m b
    match pred with
    | .eq => flagSpan same apart
    | .ne => flagSpan apart same
    | .ult => flagSpan (a.hi < b.lo) (b.hi ≤ a.lo)
    | .ule => flagSpan (a.hi ≤ b.lo) (b.hi < a.lo)
    | .ugt => flagSpan (b.hi < a.lo) (a.hi ≤ b.lo)
    | .uge => flagSpan (b.hi ≤ a.lo) (a.hi < b.lo)
    | .slt => flagSpan (u.2 < v.1) (v.2 ≤ u.1)
    | .sle => flagSpan (u.2 ≤ v.1) (v.2 < u.1)
    | .sgt => flagSpan (v.2 < u.1) (u.2 ≤ v.1)
    | .sge => flagSpan (v.2 ≤ u.1) (u.2 < v.1)

private theorem flagSpan_sound {yes no value : Bool}
    (pos : yes = true → value = true) (neg : no = true → value = false) :
    (flagSpan yes no).has (if value then 1 else 0) := by
  cases yes <;> cases no <;> cases value <;> simp_all [flagSpan, Span.has]

theorem compareSpan_sound (order : IcmpPred → Word → Word → Bool)
    (pred : IcmpPred) (ty : IcmpType) {left right : Bound}
    (hx : fit x left) (hy : fit y right) :
    (compareSpan pred ty left right).has (if compareWords order pred ty x y then 1 else 0) := by
  cases ty with
  | ptr => simp only [compareSpan, Span.has]; split <;> decide
  | int w =>
    have ax := clip_sound hx (width w)
    have ay := clip_sound hy (width w)
    have lt (z : Word) : maskU (width w) z < 2^(width w) :=
      Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
    have sx := signedSpan_sound ax (lt x)
    have sy := signedSpan_sound ay (lt y)
    simp only [Span.has, Word] at ax ay
    cases pred <;> simp only [compareSpan, compareWords, compareInt, ← width.eq_def] <;>
      apply flagSpan_sound <;> simp [Word] <;> omega

def inferValue (a : State) : Instr → Value
  | .call c => scalarValue a.regs c
  | .extractvalue v idx => projectValue a.source v idx
  | .phi ty inc => do
    let .phi p src ← a.source | none
    let (v, _) ← inc.find? (·.2 == p)
    read src ty.bits v
  | .binop op fl w x y => do
    let m := width w
    let u ← read a.regs m x
    let v ← read a.regs m y
    binary op fl m (clip m u) (clip m v)
  | .icmp pred ty x y => do
    let m : Nat := if ty == 0 then 32 else ty
    let u ← read a.regs m x
    let v ← read a.regs m y
    some (some (compareSpan pred ty u v))
  | .select c ty x y => do
    let cond ← read a.regs 1 c
    selectValue (some (clip 1 cond)) (read a.regs ty.bits x) (read a.regs ty.bits y)
  | .zext fw tw v nneg => do
    let b ← read a.regs fw v
    let s := clip fw b
    guard (!nneg || s.hi < 2^(fw-1))
    some (some (clip tw (some s)))
  | .trunc fw tw v fl => do
    let b ← read a.regs fw v
    truncateValue fw tw fl (clip fw b)
  | .sext fw tw v => (read a.regs fw v).map (signExtend fw tw)
  | .freeze ty v => some ((read a.regs ty.bits v).getD none)
  | .ptrtoint tw v => do
    let b ← read a.regs 64 v
    some (some (clip tw (some (clip 64 b))))
  | .alloca .. => some none
  | .gep _ base steps =>
    if (read a.regs 64 base).isSome &&
        steps.all (fun s => (read a.regs s.ty.bits s.value).isSome)
    then (read a.regs 64 base).map address else none
  | _ => none

def nextSource (a : State) (name : Option String) : Instr → Option Source
  | .phi .. => match a.source with
    | some (.phi p src) => some (.phi p src)
    | _ => none
  | .checked _ _ w u v =>
    if 0 < w && (read a.regs w u).isSome && (read a.regs w v).isSome then
      name.map (fun n => .pair n w)
    else none
  | .extractvalue .. => match a.source with
    | some (.pair n w) => some (.pair n w)
    | _ => none
  | _ => none

def advance (a : State) (st : Stmt) : State :=
  let regs := match st.result with
    | none => a.regs
    | some n => put a.regs n (inferValue a st.body)
  ⟨regs, nextSource a st.result st.body⟩

variable {a : State} {n : String} {i : Instr}

private theorem operand {b : Bound} (h : Holds r e) (eq : read e w v = some b) :
    ∃ x, evalScalar r w v = some (.word x) ∧ fit x b := by
  have k := read_sound h w v
  rw [eq] at k
  exact k

/-- When both inputs are known words, both fields of a successful checked
instruction are defined even when the operation overflows. -/
theorem checked_sound {op : OverflowOp} {signed : Bool} {u v : Val} {name : Option String}
    (h : Holds r a.regs) (run : applyInstr r name (.checked op signed w u v) = some t) :
    Snapshot t (nextSource a name (.checked op signed w u v)) := by
  simp only [nextSource, Bool.and_eq_true, decide_eq_true_eq]
  split
  · rename_i ok
    obtain ⟨⟨hw, ha⟩, hb⟩ := ok
    obtain ⟨_, hu⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨_, hv⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨x, hx, _⟩ := operand h hu
    obtain ⟨y, hy, _⟩ := operand h hv
    cases name with
    | none => trivial
    | some n =>
      simp [applyInstr, guard, hw, hx, hy] at run
      subst t
      have pair := Rt.project_setPair r n (op.eval signed w (.word x) (.word y))
      intro i
      match i with
      | 0 =>
        rw [pair.1]
        exact ⟨_, rfl, Nat.zero_le _, Nat.le_sub_one_of_lt (BitVec.isLt _)⟩
      | 1 =>
        rw [pair.2]
        cases flag : op.overflow signed (BitVec.ofNat w x) (BitVec.ofNat w y) <;>
          simp [projection, satisfies, OverflowOp.eval, flag, fit, Span.has]
      | _ + 2 => trivial
  · trivial

private theorem indices {ss : List GepStep} {xs : List Scalar} (h : Holds r e)
    (ok : ss.all (fun s => (read e s.ty.bits s.value).isSome) = true)
    (run : ss.mapM (fun s => evalScalar r s.ty.bits s.value) = some xs) :
    xs.contains .poison = false := by
  induction ss generalizing xs with
  | nil => simp at run; subst xs; rfl
  | cons s ss ih =>
    rw [List.all_cons] at ok
    obtain ⟨ok, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_, eq⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨x, hx, _⟩ := operand h eq
    simp [List.mapM_cons, hx, Option.bind_eq_some_iff] at run
    obtain ⟨ys, hy, rfl⟩ := run
    simpa [List.contains_cons, show (Scalar.poison == Scalar.word x) = false from rfl, show (Scalar.word x == Scalar.poison) = false from rfl] using ih rest hy

private theorem scalarArgs (h : Holds r e) (vs : List Val)
    (ok : vs.all (fun v => (read e w v).isSome) = true) :
    ∃ xs : List Word, vs.mapM (evalScalar r w) = some (xs.map Scalar.word) := by
  induction vs with
  | nil => exact ⟨[], rfl⟩
  | cons v vs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Option.isSome_iff_exists] at ok
    obtain ⟨⟨_, eq⟩, rest⟩ := ok
    obtain ⟨x, hx, _⟩ := operand h eq
    obtain ⟨xs, hs⟩ := ih rest
    exact ⟨x :: xs, by simp [List.mapM_cons, hx, hs]⟩

theorem scalarTransfer_sound {op : ScalarOp} {args : List Val} {xs : List Scalar}
    {v : Scalar} {b : Bound} (h : Holds r e) (fact : scalarTransfer e w op args = some b)
    (inputs : args.mapM (evalScalar r w) = some xs) (run : op.eval w xs = some v) :
    ∃ x, v = .word x ∧ fit x b := by
  unfold scalarTransfer at fact
  split at fact
  · rename_i kind _
    simp [Option.bind_eq_some_iff] at fact
    obtain ⟨_, hu, rfl⟩ := fact
    obtain ⟨_, eu, fu⟩ := operand h hu
    simp [List.mapM_cons, eu] at inputs
    subst xs
    cases kind <;> cases run
    · exact ⟨_, rfl, Span.reversed_sound (by decide) (by simp) (clip_sound fu w)⟩
    · exact ⟨_, rfl, Span.reversed_sound (by decide) (Nat.mul_div_le w 8) (clip_sound fu w)⟩
  · contradiction
  · rename_i kind _ bits flag
    simp [guard, failure, Option.bind_eq_some_iff] at fact
    obtain ⟨a, hu, ok, result⟩ := fact
    obtain ⟨_, eu, fu⟩ := operand h hu
    have ef : evalScalar r w (.int bits flag) = some (.word (mask w flag)) := rfl
    simp [List.mapM_cons, eu, ef] at inputs
    subst xs
    have valid : flag = 0 ∨ flag = 1 ∧ 0 < (clip w a).lo := by
      by_cases hf : flag = 0
      · exact .inl hf
      · exact .inr ⟨(ok hf).1, Nat.pos_of_ne_zero (ok hf).2⟩
    cases kind <;> cases result
    · exact Span.leadingZeros_sound (clip_sound fu w) valid run
    · exact Span.trailingZeros_sound (clip_sound fu w) valid run
  · simp [Option.bind_eq_some_iff] at fact
    obtain ⟨_, hu, _, hv, _, hn, rfl⟩ := fact
    obtain ⟨_, eu, fu⟩ := operand h hu
    obtain ⟨_, ev, fv⟩ := operand h hv
    obtain ⟨_, en, fn⟩ := operand h hn
    simp [List.mapM_cons, eu, ev, en] at inputs
    subst xs
    cases run
    exact ⟨_, rfl, Span.funnelBounds_sound _ _ fu fv fn⟩
  · contradiction
  · rename_i signed high _ _
    simp [Option.bind_eq_some_iff] at fact
    obtain ⟨_, hu, _, hv, rfl⟩ := fact
    obtain ⟨_, eu, fu⟩ := operand h hu
    obtain ⟨_, ev, fv⟩ := operand h hv
    simp [List.mapM_cons, eu, ev] at inputs
    subst xs
    cases run
    cases signed
    · exact ⟨_, rfl, Span.limit_sound _ _ fu fv⟩
    · exact ⟨_, rfl, Span.signedLimit_sound _ _ fu fv⟩
  · contradiction
  · rename_i signed minus _ _
    simp [Option.bind_eq_some_iff] at fact
    obtain ⟨_, hu, _, hv, rfl⟩ := fact
    obtain ⟨_, eu, fu⟩ := operand h hu
    obtain ⟨_, ev, fv⟩ := operand h hv
    simp [List.mapM_cons, eu, ev] at inputs
    subst xs
    cases run
    cases signed
    · exact ⟨_, rfl, Span.unsignedSat_sound _ _ fu fv⟩
    · exact ⟨_, rfl, Span.signedSat_sound _ _ fu fv⟩
  · contradiction
  · simp [Option.bind_eq_some_iff] at fact
    obtain ⟨_, hu, rfl⟩ := fact
    obtain ⟨_, eu, fu⟩ := operand h hu
    simp [List.mapM_cons, eu] at inputs
    subst xs
    cases run
    exact ⟨_, rfl, Span.population_sound _ fu⟩
  · contradiction
  · simp [guard, failure, Option.bind_eq_some_iff] at fact
    obtain ⟨⟨known, reads⟩, rfl⟩ := fact
    obtain ⟨ys, hy⟩ := scalarArgs (w := w) h args (by simpa [Option.isSome_iff_ne_none] using reads)
    rw [hy] at inputs
    cases inputs
    obtain ⟨x, rfl⟩ := ScalarOp.word_of_eval known run
    exact ⟨x, rfl, trivial⟩

private theorem result (h : Valid r a) (run : applyInstr r (some n) i = some t) :
    satisfies (t.get n) (inferValue a i) := by
  cases fact : inferValue a i with
  | none => trivial
  | some b =>
    have bind (z : Word) (hz : fit z b) : satisfies
        ((r.bindResult (some n) (.word z)).get n) (some b) :=
      ⟨z, by simp [Rt.bindResult, Rt.set, Rt.get], hz⟩
    cases i <;> simp only [inferValue, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, reduceCtorEq] at fact
    case call c =>
      simp [scalarValue, Option.bind_eq_some_iff] at fact
      obtain ⟨op, w, parsed, transfer⟩ := fact
      simp [applyInstr, parsed, Option.bind_eq_some_iff] at run
      obtain ⟨xs, hx, v, hv, rfl⟩ := run
      obtain ⟨x, rfl, fitx⟩ := scalarTransfer_sound h.1 transfer hx hv
      exact bind x fitx
    case extractvalue v idx =>
      have hs := projectValue_sound h.2 v idx
      rw [fact] at hs
      obtain ⟨x, eq, hx⟩ := hs
      simp [applyInstr, eq] at run
      subst t
      exact bind x hx
    case phi ty inc =>
      obtain ⟨s, hp, rest⟩ := fact
      cases s <;> simp [Option.bind_eq_some_iff] at rest
      obtain ⟨v, ⟨l, hv⟩, eq⟩ := rest
      have hs := h.2
      rw [hp] at hs
      obtain ⟨z, hz, fitz⟩ := operand hs.2 eq
      simp [applyInstr, hs.1, hv, hz] at run
      subst t
      exact bind z fitz
    case binop op fl w x y =>
      obtain ⟨u, hu, v, hv, eq⟩ := fact
      obtain ⟨xx, hx, fx⟩ := operand h.1 hu
      obtain ⟨yy, hy, fy⟩ := operand h.1 hv
      have ok := binary_sound op fl (width w) xx yy (clip_sound fx _) (clip_sound fy _)
      rw [eq] at ok
      obtain ⟨z, hz, fitz⟩ := ok
      unfold width at hx hy hz
      simp only [applyInstr, hx, hy, hz, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at run
      subst t
      exact bind z fitz
    case icmp pred ty x y =>
      obtain ⟨_, hu, _, hv, rfl⟩ := fact
      obtain ⟨xx, hx, fx⟩ := operand h.1 hu
      obtain ⟨yy, hy, fy⟩ := operand h.1 hv
      simp only [applyInstr, hx, hy, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.some.injEq] at run
      subst t
      exact bind _ (compareSpan_sound r.ptrOrder pred ty fx fy)
    case select c ty x y =>
      obtain ⟨_, hc, eq⟩ := fact
      obtain ⟨z, he, hz⟩ := operand h.1 hc
      have ok := selectValue_sound (cond := some (clip 1 _)) (clip_sound hz 1)
        (read_sound h.1 ty.bits x) (read_sound h.1 ty.bits y)
      rw [eq] at ok
      obtain ⟨u, chosen, hu⟩ := ok
      suffices t = r.bindResult (some n) (.word u) by rw [this]; exact bind u hu
      split at chosen
      · rename_i nonzero
        simp at nonzero
        match hy : evalScalar r ty.bits y with
        | none | some .poison | some (.word _) =>
          simpa [applyInstr, he, chosen, hy, nonzero] using run.symm
      · rename_i zero
        simp at zero
        match hx : evalScalar r ty.bits x with
        | none | some .poison | some (.word _) =>
          simpa [applyInstr, he, chosen, hx, zero] using run.symm
    case sext =>
      simp only [Option.map_eq_some_iff] at fact
      obtain ⟨_, hu, rfl⟩ := fact
      obtain ⟨_, hx, fx⟩ := operand h.1 hu
      simp [applyInstr, hx, Scalar.map] at run
      subst t
      exact bind _ (signExtend_sound fx _ _)
    case trunc fw tw v fl =>
      obtain ⟨u, hu, eq⟩ := fact
      obtain ⟨x, hx, fx⟩ := operand h.1 hu
      have ok := truncateValue_sound (tw := tw) fl (clip_sound fx fw)
      rw [eq] at ok
      obtain ⟨z, hz, fitz⟩ := ok
      simp [applyInstr, hx, Option.some.inj hz] at run
      subst t
      exact bind z fitz
    case zext fw tw v nneg =>
      simp [guard, failure] at fact
      obtain ⟨u, hu, ok, rfl⟩ := fact
      obtain ⟨x, hx, fx⟩ := operand h.1 hu
      have positive : nneg = true → maskU fw x < 2^(fw-1) :=
        fun on => Nat.lt_of_le_of_lt (clip_sound fx _).2 (ok on)
      cases on : nneg <;> simp [applyInstr, hx, evalZext, on, Scalar.map, positive] at run
      all_goals subst t; exact bind _ (clip_sound (b := some _) (clip_sound fx _) _)
    case ptrtoint tw v =>
      obtain ⟨u, hu, rfl⟩ := fact
      obtain ⟨x, hx, fx⟩ := operand h.1 hu
      simp [applyInstr, hx, evalPtrtoint, Option.bind_eq_some_iff] at run
      obtain ⟨y, ⟨flat, rfl⟩, rfl⟩ := run
      have same : maskU 64 x = x := Nat.mod_eq_of_lt flat
      have fits := clip_sound (b := some _) (same ▸ clip_sound fx 64) tw
      exact bind _ fits
    case freeze ty v =>
      subst b
      by_cases eq : (v == Val.undef) = true
      · have uv : v = .undef := by cases v <;> first | rfl | contradiction
        subst v
        simp [applyInstr, eq] at run
        subst t
        exact bind _ trivial
      · simp [applyInstr, eq, Option.bind_eq_some_iff] at run
        obtain ⟨x, hx, rfl⟩ := run
        apply bind
        cases known : read a.regs ty.bits v with
        | none => trivial
        | some b =>
          obtain ⟨u, hu, fitu⟩ := operand h.1 known
          rw [hx] at hu
          cases hu
          exact fitu
    case alloca ty count bits =>
      subst b
      cases count <;> simp [applyInstr, Option.bind_eq_some_iff] at run
      · obtain ⟨_, _, rfl⟩ := run; exact bind _ trivial
      · obtain ⟨_, _, _, _, rfl⟩ := run; exact bind _ trivial
    case gep elem base steps =>
      split at fact <;> try contradiction
      rename_i ok
      obtain ⟨u, eq, rfl⟩ := Option.map_eq_some_iff.mp fact
      obtain ⟨x, hx, fx⟩ := operand h.1 eq
      simp only [applyInstr, hx, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff] at run
      obtain ⟨xs, hxs, run⟩ := run
      have good := indices h.1 (Bool.and_eq_true_iff.mp ok).2 hxs
      simp [good, Scalar.concrete] at run
      cases he : gepOf r.mem elem x r steps <;> rw [he] at run <;> cases run
      exact bind _ (address_sound fx (Address.provenance he))

private theorem keep {name : Option String} {m : String}
    (ok : ∀ c, i ≠ .call c) (run : applyInstr r name i = some t)
    (ne : name ≠ some m) : t.get m = r.get m := by
  have bind (v : Scalar) : (r.bindResult name v).get m = r.get m := by
    cases name with
    | none => rfl
    | some n => exact other v (fun e => ne (congrArg some e.symm))
  cases i
  case call c => exact False.elim (ok c rfl)
  case insertvalue src insert idx =>
    simp only [applyInstr, Option.bind_eq_bind] at run
    obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.mp run
    cases found : r.insertPair src x idx name with
    | some u =>
      rw [found] at ht
      obtain ⟨rfl⟩ := Option.some.inj ht
      simp only [Rt.get]
      rw [Rt.insertPair_regs found]
    | none =>
      rw [found] at ht
      obtain ⟨rfl⟩ := Option.some.inj ht
      cases hname : name with
      | none => rfl
      | some n =>
        have hne : m ≠ n := fun e => ne (hname.trans (congrArg some e.symm))
        show (r.set n _).get m = r.get m
        exact other _ hne
  all_goals
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at run
    repeat' first
      | (subst t; first | rfl | exact bind _)
      | obtain ⟨_, _, run⟩ := run
      | split at run
      | simp only [Option.some.injEq, Option.bind_eq_some_iff] at run
    all_goals exact bind _

variable {st : Stmt}

theorem update (h : Valid r a)
    (same : ∀ m, st.result ≠ some m → t.get m = r.get m)
    (write : ∀ n, st.result = some n → satisfies (t.get n) (inferValue a st.body)) :
    Holds t (advance a st).regs := by
  intro m
  cases eq : st.result with
  | none =>
    rw [same m (by simp [eq])]
    simpa only [advance, eq] using h.1 m
  | some n =>
    simp only [advance, eq, lookup_put]
    split
    · subst m; exact write n eq
    · rw [same m (by simp_all only [ne_eq, Option.some.injEq]; grind)]
      exact h.1 m

/-- Scalar instructions, including internal calls, preserve other registers. -/
theorem frame (localStep : internal r st.body = true)
    (run : applyInstr r st.result st.body = some t)
    (m : String) (ne : st.result ≠ some m) : t.get m = r.get m := by
  by_cases known : ∀ c, st.body ≠ .call c
  · exact keep known run ne
  · obtain ⟨c, eq⟩ := Classical.not_forall.mp known
    have eq := Classical.not_not.mp eq
    rw [eq] at run localStep
    cases parse : scalarCall c with
    | some p =>
      simp [applyInstr, parse, Option.bind_eq_some_iff] at run
      obtain ⟨_, _, _, _, rfl⟩ := run
      cases name : st.result with
      | none => rfl
      | some n => exact other _ (by grind)
    | none =>
      cases found : lifetimeMarker c with
      | some ptr =>
        obtain ⟨_, -, rfl⟩ := applyInstr_lifetime found parse run
        rfl
      | none =>
        cases bytes : memCall c with
        | none => simp [internal, privateMem, localCall, parse, found, bytes] at localStep
        | some _ =>
          obtain ⟨_, _, _, rfl⟩ := applyInstr_mem bytes parse run
          rfl

theorem advance_sound (h : Valid r a)
    (localStep : internal r st.body = true)
    (run : applyInstr r st.result st.body = some t) : Valid t (advance a st) := by
  refine ⟨update h (frame localStep run) ?_, ?_⟩
  · intro m hm
    rw [hm] at run
    exact result h run
  · cases eq : st.body <;> simp only [advance, eq, nextSource, Snapshot] <;> try trivial
    case checked =>
      rw [eq] at run
      exact checked_sound h.1 run
    case phi =>
      rw [eq] at run
      have hp := phi_preserves_source run
      have hs := h.2
      cases src : a.source with
      | none => trivial
      | some s =>
        cases s <;> try trivial
        rw [src] at hs
        have pred := congrArg Rt.pred hp
        exact ⟨pred.trans hs.1, hp.symm ▸ hs.2⟩
    case extractvalue v idx =>
      rw [eq] at run
      -- The result is a checked field or an arbitrary value. Both keep the pairs.
      have kept : t.pairs = r.pairs := by
        simp only [applyInstr] at run
        cases found : r.project v idx <;>
          simp only [found, Option.pure_def, Option.some.injEq] at run <;>
          subst run <;> cases st.result <;> rfl
      have hs := h.2
      cases src : a.source with
      | none => trivial
      | some s =>
        cases s <;> try trivial
        rw [src] at hs
        simpa only [Snapshot, Rt.project, kept] using hs

/-- A comparison is available only through the immediately following
terminator. A later write (even to a different name) forgets it. -/
structure Test where
  flag : String
  reg : String
  yes : Span
  no : Span

def Test.bound (g : Test) (taken : Bool) := if taken then g.yes else g.no

/-- Removing a value only tightens an interval at a non-singleton endpoint.
An impossible branch keeps its input bound. -/
def Span.equalGuard (s : Span) (k : Nat) (equal : Bool) : Span :=
  if equal then
    if s.lo ≤ k ∧ k ≤ s.hi then ⟨k, k⟩ else s
  else if s.lo < s.hi then
    if k = s.lo then ⟨s.lo + 1, s.hi⟩
    else if k = s.hi then ⟨s.lo, s.hi - 1⟩ else s
  else s

theorem Span.equalGuard_sound {s : Span} (hx : s.has x) (k : Nat) :
    (s.equalGuard k (x == k)).has x := by
  unfold Span.equalGuard
  simp only [beq_iff_eq]
  repeat' split
  all_goals simp only [Span.has, Word] at * <;> omega

/-- In one sign half, signed order agrees with unsigned order. Work with
a half-open interval so an empty side at zero stays empty. -/
private def guardPiece (lo stop : Nat) (cut : Int) (below : Bool) : Bound :=
  let l := if below then lo else max lo cut.toNat
  let r := if below then min stop cut.toNat else stop
  if l < r then some ⟨l, r - 1⟩ else none

private theorem guardPiece_sound {lo stop : Nat} {cut : Int} {below : Bool}
    (hl : lo ≤ x) (hr : x < stop) (side : below = decide ((x : Int) < cut)) :
    ∃ a, guardPiece lo stop cut below = some a ∧ a.has x := by
  cases below <;> simp [guardPiece] at * <;> refine ⟨_, ⟨?_, rfl⟩, ?_⟩
  all_goals first | omega | simp only [Span.has, Word]; omega

/-- Intersect each sign half before taking the unsigned hull. An impossible
edge keeps its old span because register bounds cannot encode bottom. -/
def Span.signedGuard (s : Span) (m : Nat) (cut : Int) (below : Bool) : Span :=
  let sign := 2^(m-1)
  let pos := guardPiece s.lo (min sign (s.hi + 1)) cut below
  let neg := guardPiece (max s.lo sign) (s.hi + 1) (cut + 2^m) below
  match pos, neg with
  | some a, some b => ⟨min a.lo b.lo, max a.hi b.hi⟩
  | some a, none | none, some a => a
  | none, none => s

theorem Span.signedGuard_sound {s : Span} {m : Nat} {cut : Int} {below : Bool}
    (hx : s.has x) (side : below = decide (signedOf m x < cut)) :
    (s.signedGuard m cut below).has x := by
  unfold Span.signedGuard
  simp only [Span.has, signedOf, Word] at hx side
  split at side
  · obtain ⟨a, ha, ax⟩ := guardPiece_sound hx.1
      (show x < min (2^(m-1)) (s.hi + 1) by omega) side
    simp only [ha]
    split <;> simp only [Span.has, Word, Option.some.injEq] at * <;> grind
  · have h : below = decide ((x : Int) < cut + 2^m) := by
      rw [side, decide_eq_decide]
      omega
    obtain ⟨b, hb, bx⟩ := guardPiece_sound
      (show max s.lo (2^(m-1)) ≤ x by omega) (show x < s.hi + 1 by omega) h
    simp only [hb]
    split <;> simp only [Span.has, Word, Option.some.injEq] at * <;> grind

/-- Partition at the first value of the upper interval. Compute the cut
in unbounded arithmetic so the successor of the largest literal cannot wrap.
Unsigned inequalities clamp infeasible edges to an original endpoint. -/
private def guardSpan (s : Span) (m : Nat) (pred : IcmpPred) (rev : Bool) (k : Nat) (taken : Bool) : Span :=
  let side (cut : Nat) (below : Bool) : Span :=
    if below then ⟨s.lo, max s.lo (min s.hi (cut - 1))⟩
    else ⟨min s.hi (max s.lo cut), s.hi⟩
  match pred, rev with
  | .eq, _ => s.equalGuard k taken
  | .ne, _ => s.equalGuard k (!taken)
  | .ult, false | .ugt, true => side k taken
  | .ule, false | .uge, true => side (k + 1) taken
  | .ugt, false | .ult, true => side (k + 1) (!taken)
  | .uge, false | .ule, true => side k (!taken)
  | .slt, false | .sgt, true => s.signedGuard m (signedOf m k) taken
  | .sle, false | .sge, true => s.signedGuard m (signedOf m k + 1) taken
  | .sgt, false | .slt, true => s.signedGuard m (signedOf m k + 1) (!taken)
  | .sge, false | .sle, true => s.signedGuard m (signedOf m k) (!taken)

private theorem guardSpan_sound {s : Span} {m k : Nat} (hx : s.has x)
    (ex : maskU m x = x) (ek : maskU m k = k) (pred : IcmpPred) (rev : Bool) :
    (guardSpan s m pred rev k (compareInt pred m (if rev then k else x)
      (if rev then x else k))).has x := by
  cases pred <;> cases rev
  all_goals
    simp [guardSpan, compareInt, ex, ek]
    first
    | simpa only [bne, Bool.not_not, BEq.comm] using Span.equalGuard_sound hx k
    | apply Span.signedGuard_sound hx
      apply Bool.eq_iff_iff.mpr
      simp <;> omega
    | split <;> simp only [Span.has, Word] at * <;> omega

private def guardTest (a : State) (flag : String) (pred : IcmpPred) (w : Nat)
    (n : String) (k : Int) (rev : Bool) : Option Test := do
  let some (some s) := lookup a.regs n | none
  let m := width w
  guard (flag != n && s.hi < 2^m)
  let bound := guardSpan s m pred rev (mask m k)
  return ⟨flag, n, bound true, bound false⟩

def testOf (a : State) (st : Stmt) : Option Test :=
  match st.body, st.result with
  | .icmp p (.int w) (.reg n) (.int _ k), some flag => guardTest a flag p w n k false
  | .icmp p (.int w) (.int _ k) (.reg n), some flag => guardTest a flag p w n k true
  | _, _ => none

def Implies (r : Rt) : Option Test → Prop
  | none => True
  | some g => ∀ z, controlWord r 1 (.reg g.flag) = some z →
    satisfies (r.get g.reg) (some (some (g.bound (z != 0))))

private theorem guardTest_sound (h : Valid r a) (flag : String) (pred : IcmpPred)
    (w bits : Nat) (n : String) (k : Int) (rev : Bool)
    (run : applyInstr r (some flag) (.icmp pred (.int w)
      (if rev then .int bits k else .reg n) (if rev then .reg n else .int bits k)) = some t) :
    Implies t (guardTest a flag pred w n k rev) := by
  unfold guardTest
  split <;> try trivial
  rename_i s hs
  by_cases ok : (flag != n && s.hi < 2^(width w)) = true
  · simp only [ok, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
    have hr := h.1 n
    rw [hs] at hr
    obtain ⟨x, hx, fx⟩ := hr
    let m := width w
    let limit := mask m k
    let cmp := compareInt pred m (if rev then limit else x) (if rev then x else limit)
    have eq : r.set flag (.word (if cmp then 1 else 0)) = t := by
      have scalarWidth : (if (IcmpType.int w == 0) then 32 else (IcmpType.int w).bits) = m := rfl
      cases rev <;> simpa only [applyInstr, compareWords, scalarWidth, evalScalar, hx,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        ← width.eq_def, Rt.bindResult, cmp, m, limit, Bool.false_eq_true, ↓reduceIte] using run
    subst t
    intro z hz
    simp only [other _ ok.1.symm]
    have ex : maskU m x = x := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fx.2 ok.2)
    have ek : maskU m limit = limit := Nat.mod_eq_of_lt (Address.mask_lt _ _)
    have bound := guardSpan_sound (show s.has x from fx) ex ek pred rev
    change (guardSpan s m pred rev limit cmp).has x at bound
    cases hc : cmp <;> rw [hc] at bound <;>
      simp [controlWord, maskU, evalVal, evalScalar, Rt.get, Rt.set, hc, Scalar.concrete] at hz <;>
      subst z <;> exact ⟨x, hx, bound⟩
  · simp only [ok, guard]; trivial

theorem test_sound (h : Valid r a) (run : applyInstr r st.result st.body = some t) :
    Implies t (testOf a st) := by
  unfold testOf
  split
  · rename_i pred w n bits k flag hi hf
    rw [hf, hi] at run
    exact guardTest_sound h flag pred w bits n k false run
  · rename_i pred w bits k n flag hi hf
    rw [hf, hi] at run
    exact guardTest_sound h flag pred w bits n k true run
  · trivial

def refineBranch (e : Env) (g : Option Test) (c : Val) (taken : Bool) : Env :=
  match g, c with
  | some g, .reg n => if g.flag == n then put e g.reg (some (some (g.bound taken))) else e
  | _, _ => e

theorem refine_sound {g : Option Test} (h : Holds r e) (hg : Implies r g)
    (hv : controlWord r 1 v = some x) : Holds r (refineBranch e g v (x != 0)) := by
  unfold refineBranch
  split <;> try exact h
  split <;> try exact h
  rename_i g n eq
  have same := beq_iff_eq.mp eq
  subst n
  intro m
  rw [lookup_put]
  split
  · subst m; exact hg x hv
  · exact h m

def covers (src : Value) (dst : Bound) : Bool :=
  match src, dst with
  | some _, none => true
  | some (some s), some d => decide (d.lo ≤ s.lo ∧ s.hi ≤ d.hi)
  | _, _ => false

theorem covers_sound {src : Value} {dst : Bound} {v : Option Scalar}
    (ok : covers src dst = true) (h : satisfies v src) : satisfies v (some dst) := by
  cases src with
  | none => cases dst <;> contradiction
  | some b =>
    obtain ⟨z, hz, fz⟩ := h
    refine ⟨z, hz, ?_⟩
    cases b <;> cases dst <;> simp [covers, fit, Span.has, Word] at ok fz ⊢ <;> omega

def subset (src dst : Env) := dst.all fun p => covers (lookup src p.1) p.2

theorem subset_sound {dst : Env} (h : Holds r e) (ok : subset e dst = true) :
    Holds r dst := by
  intro m
  unfold lookup
  cases found : dst.find? (·.1 == m) with
  | none => trivial
  | some p =>
    have eq : p.1 = m := by simpa using (List.find?_some (p := fun a : String × Bound => a.1 == m) found)
    have sub := List.all_eq_true.mp ok p (List.mem_of_find?_eq_some found)
    subst m
    exact covers_sound sub (h p.1)

structure Cut where
  pred : String
  label : String
  regs : Env

abbrev Cert := List Cut

def Cut.accepts (d : Cut) (p l : String) (e : Env) : Bool :=
  d.pred == p && d.label == l && subset e d.regs

/-- The emitter orders cuts by predecessor and destination. Probe a
half-open interval, halving it on every miss. Never trust the order or
the index for soundness: validate the actual row before use. -/
private def probe (a : Array Cut) (p l : String) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, lo, hi => do
    guard (lo < hi)
    let mid := (lo + hi) / 2
    let d ← a[mid]?
    match (if d.pred == p then compare d.label l else compare d.pred p) with
    | .eq => some mid
    | .lt => probe a p l fuel (mid + 1) hi
    | .gt => probe a p l fuel lo mid

def edge (a : Array Cut) (p l : String) (e : Env) : Bool :=
  let hit := (probe a p l a.size 0 a.size).bind (a[·]?)
  -- Preserve the existential semantics for unordered or duplicate cuts.
  hit.any (·.accepts p l e) || a.any (·.accepts p l e)

theorem edge_sound {a : Array Cut} {p l : String} (ok : edge a p l e = true) :
    ∃ d ∈ a, d.accepts p l e = true := by
  rcases Bool.or_eq_true_iff.mp ok with hit | scan
  · cases idx : probe a p l a.size 0 a.size with
    | none => rw [idx] at hit; contradiction
    | some i =>
      cases row : a[i]? with
      | none => simp only [idx, Option.bind_some, row, Option.any_none] at hit; contradiction
      | some d =>
        exact ⟨d, Array.mem_of_getElem? row,
          by simpa only [idx, Option.bind_some, row, Option.any_some] using hit⟩
  · obtain ⟨i, hi, yes⟩ := Array.any_eq_true.mp scan
    exact ⟨a[i], Array.mem_iff_getElem.mpr ⟨i, hi, rfl⟩, yes⟩

/-- The proof carries every body it uses. Names only index this table. -/
structure Row where
  fn : Fn
  cuts : Cert
  rank : Nat
  post : Value
  selectors : Bool

abbrev Table := List Row

def target (table : Table) (name : String) : Option Row :=
  table.find? (·.fn.name == name)

/-- A missing result fact imposes no requirement, even on poison.
A call crosses two widths: the response word and the destination type. -/
structure Plan where
  cuts : Array Cut
  table : Table := []
  rank : Nat := 0
  post : Value := none
  bits : Nat := 0
  uniform : Option Env := none
  selectors : Bool := true
  stores : Bool := false

def Row.plan (row : Row) (table : Table) : Plan :=
  -- An empty list requests the parameter invariant at every block.
  let shared := if row.cuts.isEmpty then some (row.fn.params.map fun p => (p.1, none)) else none
  ⟨row.cuts.toArray, table, row.rank, row.post, row.fn.ret.bits, shared, row.selectors, false⟩

def summary (cs : Plan) (name : String) : Value := do
  let row ← target cs.table name
  if row.rank ≤ cs.rank then row.post else none

def callValue (cs : Plan) (c : Call) : Value := do
  let .fn name := c.callee | none
  let ty ← c.ret
  let b ← summary cs name
  some (some (clip ty.bits (some (clip 64 b))))

def transfer (cs : Plan) (a : State) (st : Stmt) : State :=
  match st.body, st.result with
  | .call c, some n =>
    if Effect.localCall c then advance a st
    else ⟨put a.regs n (callValue cs c), none⟩
  | _, _ => advance a st

def returns (cs : Plan) (e : Env) (v : Option Val) : Bool :=
  match cs.post with
  | none => true
  | some b => covers (match v with
    | some x => read e cs.bits x
    | none => exactWord 0) b

/-- A single invariant for every block avoids quadratic edge searches
on large switches. It deliberately retains no predecessor-specific facts. -/
def arrives (cs : Plan) (p l : String) (e : Env) : Bool :=
  match cs.uniform with
  | some shared => subset e shared
  | none => edge cs.cuts p l e

/-- The listed cases cover the whole span. The length guard comes first so
that a wide span is never enumerated. -/
def exhaustive (s : Span) (cases : List Case) : Bool :=
  decide (s.hi - s.lo < cases.length) &&
  (List.range (s.hi - s.lo + 1)).all fun i => cases.any fun c => mask 64 c.value == s.lo + i

/-- Destinations a switch can reach from a bounded selector. Without a bound,
every listed destination remains. -/
def switchTargets (b : Value) (d : String) (cases : List Case) : List String :=
  match b with
  | some (some b) =>
    let s := clip 64 (some b)
    let listed := (cases.filter fun c =>
      decide (s.lo ≤ mask 64 c.value ∧ mask 64 c.value ≤ s.hi)).map Case.target
    if exhaustive s cases then listed else d :: listed
  | _ => d :: cases.map Case.target

/-- The destination taken by the existing terminator semantics is kept. -/
theorem switchTargets_sound {rt : Rt} {ty : Ty} {e : Env} {v : Val} {d l : String}
    {cases : List Case} (h : Holds rt e)
    (run : finish rt ty (.switch v d cases) = some (.jump l)) :
    l ∈ switchTargets (read e 64 v) d cases := by
  have all : l ∈ d :: cases.map Case.target := SSA.jump run
  have sound := read_sound h 64 v
  unfold switchTargets
  split
  case h_2 => exact all
  rename_i b bounded
  rw [bounded] at sound
  obtain ⟨x, value, fits⟩ := sound
  have inside := clip_sound fits 64
  have concrete : controlWord rt 64 v = some (maskU 64 x) := by
    simp [controlWord, evalVal, value, Scalar.concrete]
  generalize maskU 64 x = w at inside concrete
  generalize clip 64 (some b) = s at inside ⊢
  simp only [finish, concrete, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq, Exit.jump.injEq] at run
  dsimp only
  cases found : cases.find? (fun c => mask 64 c.value == w) with
  | some c =>
    rw [found] at run
    simp only [Option.map_some, Option.getD_some] at run
    have eq : mask 64 c.value = w := by simpa using List.find?_some found
    have mem : l ∈ (cases.filter fun c =>
        decide (s.lo ≤ mask 64 c.value ∧ mask 64 c.value ≤ s.hi)).map Case.target :=
      List.mem_map.mpr ⟨c, List.mem_filter.mpr
        ⟨List.mem_of_find?_eq_some found, decide_eq_true (eq ▸ inside)⟩, run⟩
    split
    · exact mem
    · exact List.mem_cons_of_mem _ mem
  | none =>
    rw [found] at run
    simp only [Option.map_none, Option.getD_none] at run
    split
    · rename_i full
      simp only [exhaustive, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at full
      obtain ⟨c, mem, hit⟩ := full.2 (w - s.lo)
        (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_right inside.2 _)))
      rw [Nat.add_sub_of_le inside.1] at hit
      exact absurd hit (List.find?_eq_none.mp found c mem)
    · exact run ▸ List.mem_cons_self

/-- The one word a selector can hold, when its interval is a singleton. -/
def known : Value → Option Nat
  | some (some s) => if s.lo = s.hi then some s.lo else none
  | _ => none

/-- A branch arm needs no incoming fact when the known selector cannot take it. -/
def skips (v : Value) (arm : Bool) : Bool :=
  match known v with
  | some n => (maskU 1 n != 0) != arm
  | none => false

/-- For a callee we may only need the result of a successful return.
Both successors still have to preserve its invariant. Only a row checking
all of its own selectors can be used as a dispatch root. -/
def exitOK (cs : Plan) (p : String) (e : Env) (g : Option Test) (term : Term) : Bool :=
  match term with
  | .cbr c yes no => (!cs.selectors || (read e 1 c).isSome) &&
    (skips (read e 1 c) true || arrives cs p yes (refineBranch e g c true)) &&
    (skips (read e 1 c) false || arrives cs p no (refineBranch e g c false))
  | .switch v d cases => (!cs.selectors || (read e 64 v).isSome) &&
    (switchTargets (read e 64 v) d cases).all fun l => arrives cs p l e
  | .br l => arrives cs p l e
  | .ret v => returns cs e v
  | .unreachable => true
  | _ => false

def payload (e : Env) : Instr → Bool
  | .store ty _ v _ => (read e ty.bits v).isSome
  | _ => true

def replay (cs : Plan) (p : String) (term : Term) (a : State) (g : Option Test) :
    List Stmt → Bool
  | [] => exitOK cs p a.regs g term
  | st :: rest => (!cs.stores || payload a.regs st.body) &&
    replay cs p term (transfer cs a st) (testOf a st) rest

def start (d : Cut) : State := ⟨d.regs, some (.phi d.pred d.regs)⟩

def checkPlan (fn : Fn) (cs : Plan) : Bool :=
  arrives cs "" "entry" (fn.params.map fun p => (p.1, none)) &&
  match cs.uniform with
  | some shared => fn.blocks.all fun b =>
    replay cs b.label b.term ⟨shared, none⟩ none b.body
  | none => cs.cuts.all fun d =>
    match fn.blocks.find? (·.label == d.label) with
    | none => false
    | some b => replay cs b.label b.term (start d) none b.body

variable {fn : Fn} {cs : Plan} {f : Frame} {g : Option Test}

def check (fn : Fn) (cs : Cert) := checkPlan fn { cuts := cs.toArray }

def Inv (fn : Fn) (cs : Plan) : Control → Prop
  | .running f => f.fn = fn ∧ ∃ a g, Valid f.rt a ∧ Implies f.rt g ∧
    replay cs f.block.label f.block.term a g f.block.body = true
  | .halted v => satisfies (some v) cs.post
  | .faulted _ => True

private theorem enterCut {p l : String} {b : Block}
    (ok : checkPlan fn cs = true) (go : arrives cs p l e = true)
    (found : fn.blocks.find? (·.label == l) = some b)
    (h : Holds r e) (hp : r.pred = p) (src : r.phiRegs = none) :
    Inv fn cs (.running ⟨fn, b, r⟩) := by
  have blocks := (Bool.and_eq_true_iff.mp ok).2
  unfold arrives at go
  cases uniform : cs.uniform <;> rw [uniform] at go blocks
  case some shared =>
    exact ⟨rfl, ⟨shared, none⟩, none, ⟨subset_sound h go, trivial⟩, trivial,
      List.all_eq_true.mp blocks b (List.mem_of_find?_eq_some found)⟩
  obtain ⟨d, mem, hit⟩ := edge_sound go
  simp only [Cut.accepts, Bool.and_eq_true, beq_iff_eq] at hit
  have regs := subset_sound h hit.2
  have prev : r.phiSource = r := by cases r; simp_all [Rt.phiSource]
  have body : (match fn.blocks.find? (·.label == d.label) with
      | none => false
      | some blk => replay cs blk.label blk.term (start d) none blk.body) = true := by
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
    exact Array.all_eq_true.mp blocks i hi
  rw [hit.1.2, found] at body
  exact ⟨rfl, start d, none, ⟨regs, hp.trans hit.1.1.symm, prev.symm ▸ regs⟩, trivial, body⟩

private theorem init_sound {u : Control} (ok : checkPlan fn cs = true)
    (entry : Dispatch.entry fn u) : Inv fn cs u := by
  obtain ⟨args, r, len, run⟩ := entry
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at run
  obtain ⟨b, found, rfl⟩ := run
  apply enterCut ok (Bool.and_eq_true_iff.mp ok).1 found _ rfl rfl
  intro m
  simp only [lookup, entryState, Rt.get]
  generalize fn.params = ps at *
  induction ps generalizing args with
  | nil => trivial
  | cons p ps ih =>
    cases args with
    | nil => simp at len
    | cons x args =>
      by_cases eq : p.1 = m
      · simp [eq, satisfies, fit]
      · simpa [eq] using ih args (by simpa using len)

private theorem known_sound {n x : Nat} (h : Holds r e)
    (one : known (read e w v) = some n) (run : evalVal r w v = some x) : x = n := by
  cases eq : read e w v with
  | none => simp [eq, known] at one
  | some b =>
    cases b with
    | none => simp [eq, known] at one
    | some s =>
      simp only [eq, known] at one
      split at one <;> try contradiction
      rename_i same
      obtain ⟨y, hy, fy⟩ := operand h eq
      have : y = x := by simpa [evalVal, hy, Scalar.concrete] using run
      subst y
      cases one
      simp only [fit, Span.has] at fy
      exact Nat.le_antisymm (same ▸ fy.2) fy.1

private theorem jump_sound {l : String} {b : Block}
    (ok : checkPlan fn cs = true) (same : f.fn = fn) (h : Holds f.rt e) (hg : Implies f.rt g)
    (out : exitOK cs f.block.label e g f.block.term = true)
    (run : finish f.rt f.fn.ret f.block.term = some (.jump l))
    (found : f.fn.blocks.find? (·.label == l) = some b) :
    Inv fn cs (.running ⟨f.fn, b, f.rt.arrive f.block.label⟩) := by
  rw [same] at found ⊢
  suffices ∃ dst, arrives cs f.block.label l dst = true ∧ Holds f.rt dst by
    obtain ⟨dst, go, holds⟩ := this
    exact enterCut ok go found (r := f.rt.arrive f.block.label) holds rfl rfl
  have target := SSA.jump run
  cases eq : f.block.term <;> rw [eq] at target out run <;>
    simp only [exitOK, Bool.and_eq_true, Bool.false_eq_true] at out
  case ret => contradiction
  case unreachable => contradiction
  case br =>
    simp [SSA.targets] at target
    exact ⟨e, target.symm ▸ out, h⟩
  case switch => exact ⟨e, List.all_eq_true.mp out.2 l (switchTargets_sound h run), h⟩
  case cbr f_c _ _ =>
    simp [finish, Option.bind_eq_some_iff] at run
    obtain ⟨x, hx, rfl⟩ := run
    have kept := refine_sound h hg hx
    have taken (arm : Bool) (eq : (x != 0) = arm) : skips (read e 1 f_c) arm = false := by
      unfold skips
      split
      · rename_i n one
        obtain ⟨y, hy, masked⟩ := Option.map_eq_some_iff.mp hx
        rw [← known_sound h one hy, masked, eq, bne_self_eq_false]
      · rfl
    split
    · rename_i zero
      have live := out.2
      rw [taken false (by simp [zero]), Bool.false_or] at live
      exact ⟨_, live, by simpa [zero] using kept⟩
    · rename_i nz
      have live := out.1.2
      rw [taken true (bne_iff_ne.mpr nz), Bool.false_or] at live
      exact ⟨_, live, by rwa [bne_iff_ne.mpr nz] at kept⟩

def replyFits (cs : Plan) : EffectRequest → EffectResponse → Prop
  | .call n, .word v => ∀ b, summary cs n = some b →
    ∃ x : Word, v = x.toUInt64 ∧ fit x b
  | .call n, .poison => summary cs n = none
  | _, _ => True

private def After (cs : Plan) (P : Control → Prop) : Outcome → Prop
  | .ret v => satisfies (some v) cs.post
  | .tau y => P y
  | .vis req k => ∀ a, replyFits cs req a → P (k a)

private theorem return_sound {v : Scalar} (bits : cs.bits = f.fn.ret.bits)
    (h : Holds f.rt e) (ok : exitOK cs f.block.label e g f.block.term = true)
    (run : finish f.rt f.fn.ret f.block.term = some (.done v)) :
    satisfies (some v) cs.post := by
  cases post : cs.post with
  | none => trivial
  | some b =>
    cases term : f.block.term <;> rw [term] at run ok
    all_goals simp [finish, Option.bind_eq_some_iff, failure] at run
    case ret val =>
      simp only [exitOK, returns, post, bits] at ok
      cases val with
      | none =>
        simp at run
        subst v
        cases b <;> simp [exactWord, covers, satisfies, fit, Span.has] at ok ⊢
        exact ok
      | some x =>
        simp at run
        cases src : read e f.fn.ret.bits x with
        | none => simp [src, covers] at ok
        | some d =>
          obtain ⟨y, hy, fy⟩ := operand h src
          rw [hy] at run
          cases run
          refine ⟨y, rfl, ?_⟩
          cases b <;> cases d <;> simp [src, covers, fit, Span.has, Word] at ok fy ⊢ <;> omega

private theorem next_sound (resolve : Resolve) (ok : checkPlan fn cs = true)
    (bits : cs.bits = fn.ret.bits ∨ cs.post = none)
    (inv : Inv fn cs (.running f)) : After cs (Inv fn cs) (next resolve f) := by
  obtain ⟨same, a, g, h, hg, checkBody⟩ := inv
  have failed (why) : After cs (Inv fn cs) (fault why) := fun _ _ => trivial
  unfold next
  cases body : f.block.body with
  | nil =>
    rw [body, replay] at checkBody
    dsimp only
    split
    · exact failed _
    cases move : finish f.rt f.fn.ret f.block.term with
    | none => exact failed _
    | some e =>
      cases e with
      | done =>
        rcases bits with eq | eq
        · exact return_sound (same.symm ▸ eq) h.1 checkBody move
        · simp [After, eq, satisfies]
      | jump dest =>
        dsimp only
        cases found : f.fn.blocks.find? (·.label == dest) with
        | none => exact failed _
        | some b => exact jump_sound ok same h.1 hg checkBody move found
  | cons st rest =>
    rw [body, replay] at checkBody
    have tail := (Bool.and_eq_true_iff.mp checkBody).2
    dsimp only
    split
    · rename_i inside
      cases step : applyInstr f.rt st.result st.body with
      | none => exact failed _
      | some t =>
        have agree : transfer cs a st = advance a st := by
          unfold transfer
          split
          · rename_i c n eq named
            rw [eq] at inside step
            by_cases plain : localCall c = true
            · exact ite_eq_left plain
            cases bytes : memCall c with
            | none => simp [internal, privateMem, plain, bytes] at inside
            | some _ =>
              have scalar : scalarCall c = .none := by
                cases e : scalarCall c
                · rfl
                · simp [localCall, e] at plain
              have void := (applyInstr_mem bytes scalar step).1
              have value : callValue cs c = .none := by
                unfold callValue
                cases c.callee <;> simp [void]
              rw [ite_eq_right plain]
              simp [advance, eq, named, value, inferValue, scalarValue, scalar, nextSource]
          · rfl
        rw [agree] at tail
        exact ⟨same, advance a st, testOf a st, advance_sound h inside step,
          test_sound h step, tail⟩
    · rename_i outside
      obtain ⟨name, i⟩ := st
      cases i <;> simp only [internal, not_true_eq_false] at outside
      case call c =>
        replace outside : ¬localCall c = true := fun h => outside (by simp [h])
        dsimp only
        have anyResult (v : Scalar) (hv : satisfies (some v) (callValue cs c)) :
            Inv fn cs (resume f rest (f.rt.bindResult name v)) := by
          refine ⟨same, transfer cs a ⟨name, .call c⟩, none, ⟨?_, ?_⟩, trivial, tail⟩
          · cases name with
            | none => exact h.1
            | some n =>
              intro m
              simp only [transfer, outside, Bool.false_eq_true, ↓reduceIte, lookup_put, Rt.bindResult]
              split
              · subst m; simpa [Rt.get, Rt.set] using hv
              · rename_i ne; rw [other _ ne]; exact h.1 m
          · cases name <;> simp [transfer, outside, advance, nextSource, Snapshot]
        have unitResult (noRet : c.ret = none) : Inv fn cs (resume f rest f.rt) := by
          refine ⟨same, transfer cs a ⟨name, .call c⟩, none, ⟨?_, ?_⟩, trivial, tail⟩
          · cases name with
            | none => exact h.1
            | some n =>
              intro m
              simp only [transfer, outside, Bool.false_eq_true, ↓reduceIte, lookup_put]
              split
              · cases eq : c.callee <;> simp [callValue, eq, noRet, satisfies]
              · exact h.1 m
          · cases name <;> simp [transfer, outside, advance, nextSource, Snapshot]
        cases target : c.callee <;> try exact failed _
        rename_i n
        dsimp only
        split
        · intro res _
          cases res <;> trivial
        intro res fits
        cases res with
        | faulted => trivial
        | unit =>
          cases ret : c.ret
          · exact unitResult ret
          · trivial
        | poison =>
          cases ret : c.ret
          · trivial
          · apply anyResult
            change summary cs n = none at fits
            simp [callValue, ret, target, fits, satisfies]
        | word v =>
          cases ret : c.ret
          · trivial
          · apply anyResult
            cases fact : summary cs n with
            | none => simp [callValue, ret, target, fact, satisfies]
            | some b =>
              obtain ⟨x, rfl, hx⟩ := fits b fact
              simp only [callValue, ret, target, fact, Option.bind_eq_bind, Option.bind_some]
              exact ⟨_, rfl, clip_sound (b := some _) (clip_sound hx 64) _⟩
      case load ty ptr al =>
        dsimp only
        cases ac : access resolve f.rt ty ptr with
        | none => exact failed _
        | some pair =>
          have resumeLoad (v : Scalar) :
              Inv fn cs (resume f rest (f.rt.bindResult name v)) := by
            refine ⟨same, advance a ⟨name, .load ty ptr al⟩, none,
              ⟨update h ?_ (fun _ _ => trivial), trivial⟩, trivial, tail⟩
            intro m ne
            cases name with
            | none => rfl
            | some n => exact other _ (fun eq => ne (congrArg some eq.symm))
          intro res _
          cases res <;> first | exact resumeLoad _ | trivial
      case store ty ptr v al =>
        have resumeStore : Inv fn cs (resume f rest f.rt) :=
          ⟨same, advance a ⟨name, .store ty ptr v al⟩, none,
            ⟨update h (fun _ _ => rfl) (fun _ _ => trivial), trivial⟩, trivial, tail⟩
        dsimp only
        cases ac : access resolve f.rt ty ptr <;> cases val : evalScalar f.rt ty.bits v <;>
          try exact failed _
        rename_i pair x
        cases x <;> intro res _ <;> cases res <;> first | exact resumeStore | trivial

variable {p : Platform} {d : DeviceSpec} {b : Hardware.Binding} {c : CpuId}

private theorem hardwareReply {s t : Hardware.System p d} {req res l}
    (handled : Hardware.Handle p d b s c req res l t) : replyFits cs req res := by
  cases handled <;> try trivial
  unfold Hardware.request
  split <;> trivial

theorem preserve (ok : checkPlan fn cs = true) (bits : cs.bits = fn.ret.bits ∨ cs.post = none)
    {s u : Hardware.System p d} {l : Label}
    (h : Inv fn cs (s.cpus c).control) (step : (Hardware.machine p d b).step s l u) :
    Inv fn cs (u.cpus c).control := by
  rcases SSA.frame step c with eq | run
  · rw [eq]; exact h
  cases run with
  | ret f v pc move =>
    rw [pc] at h
    have out := next_sound (Hardware.resolve (p := p) (d := d) b s c) ok bits h
    rw [move] at out
    simpa [setControl, Inv, After] using out
  | tau f y pc move =>
    rw [pc] at h
    have out := next_sound (Hardware.resolve (p := p) (d := d) b s c) ok bits h
    rw [move] at out
    simpa [setControl, After] using out
  | vis t f req cont res l pc move handled =>
    rw [pc] at h
    have out := next_sound (Hardware.resolve (p := p) (d := d) b s c) ok bits h
    rw [move] at out
    simpa [setControl] using out res (hardwareReply handled)

private theorem safe (required : cs.selectors = true) {u : Control} (h : Inv fn cs u) : Dispatch.safe u := by
  cases u with
  | running f =>
    obtain ⟨_, a, _, valid, _, body⟩ := h
    intro empty
    rw [empty, replay] at body
    have word {v : Val} {w : Nat} (known : (read a.regs w v).isSome = true) :
        ∃ x, evalVal f.rt w v = some x := by
      obtain ⟨_, eq⟩ := Option.isSome_iff_exists.mp known
      obtain ⟨x, hx, _⟩ := operand valid.1 eq
      exact ⟨x, by simp [evalVal, hx, Scalar.concrete]⟩
    cases eq : f.block.term <;> try trivial
    all_goals rw [eq] at body; simp only [exitOK, required, Bool.not_true, Bool.false_or, Bool.and_eq_true] at body
    · exact word body.1.1
    · exact word body.1
  | _ => trivial

/- Each component projects the concrete transition relation. Alone it may
forget everything. In the product, one common witness must simultaneously
cover the program point, the registers and the predecessor snapshot. -/
abbrev Witness := State × Option Test

def component {P : Platform} (M : MachineSemantics P) (holds : Witness → MachineState P → Prop) :
    View M :=
  let rep := fun (w : Option Witness) s => ∀ a, w = some a → holds a s
  { AbsState := Option Witness
    represents := rep
    transfer := fun a l b => ∃ s t, rep a s ∧ M.step s l t ∧ rep b t
    sim := by
      intro a s l u ha step
      have top : rep none u := fun _ eq => nomatch eq
      exact ⟨none, ⟨s, u, ha, step, top⟩, top⟩ }

def product (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (fn : Fn) (cs : Plan) : View (Hardware.machine p d b) :=
  View.product
    (component _ fun w s => match (s.cpus c).control with
      | .running f => f.fn = fn ∧ replay cs f.block.label f.block.term w.1 w.2 f.block.body = true
      | _ => True)
    (component _ fun w s => match (s.cpus c).control with
      | .running f => Valid f.rt w.1 ∧ Implies f.rt w.2
      | .halted v => satisfies (some v) cs.post
      | .faulted _ => True)

theorem represented (s : Hardware.System p d) :
    Inv fn cs (s.cpus c).control ↔
    ∃ w : Witness, (product p d b c fn cs).represents (some w, some w) s := by
  simp only [product, View.product, component, Option.some.injEq, forall_eq']
  cases (s.cpus c).control with
  | running f =>
    constructor
    · rintro ⟨same, a, g, hv, hg, out⟩
      exact ⟨(a, g), ⟨same, out⟩, hv, hg⟩
    · rintro ⟨⟨a, g⟩, ⟨same, out⟩, hv, hg⟩
      exact ⟨same, a, g, hv, hg, out⟩
  | _ => exact ⟨fun h => ⟨(⟨[], none⟩, none), trivial, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- Restrict the product to the diagonal and rule out forgetting on a
checked step. Each transition has witnesses on the actual hardware step. -/
def checkedView (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (ok : checkPlan fn cs = true) (bits : cs.bits = fn.ret.bits ∨ cs.post = none) : View (Hardware.machine p d b) :=
  let v := product p d b c fn cs
  { AbsState := Witness
    represents := fun w => v.represents (some w, some w)
    transfer := fun x l y => v.transfer (some x, some x) l (some y, some y)
    sim := by
      intro a s l u rep step
      have h := (represented (b := b) (fn := fn) (cs := cs) (c := c) s).mpr ⟨a, rep⟩
      obtain ⟨w, hw⟩ := (represented (b := b) u).mp (preserve ok bits h step)
      exact ⟨w, ⟨⟨s, u, rep.1, step, hw.1⟩, ⟨s, u, rep.2, step, hw.2⟩⟩, hw⟩ }

private theorem verifiedPlan (ok : checkPlan fn cs = true)
    (bits : cs.bits = fn.ret.bits ∨ cs.post = none) (required : cs.selectors = true) :
    Dispatch.Verified fn false := by
  intro p d b c init entry _
  refine ⟨entry, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  obtain ⟨a, ha⟩ := (represented (b := b) init).mp (init_sound ok entry)
  refine (checkedView p d b c ok bits).sound_reachable (a₀ := a) (Inv := fun _ => True)
    ha trivial (fun _ _ _ _ _ => trivial) ?_
  intro w s _ hs
  exact safe required ((represented (fn := fn) (cs := cs) (b := b) (c := c) s).mpr ⟨w, hs⟩)

theorem verified {cs : Cert} (ok : check fn cs = true) : Dispatch.Verified fn false :=
  verifiedPlan (cs := { cuts := cs.toArray }) ok (.inr rfl) rfl

/-- Caller stores are checked independently of selectors. Calls may return
poison and change all memory, so no return summary or load premise is used. -/
def storePlan (cuts : Cert) : Plan :=
  { cuts := cuts.toArray, selectors := false, stores := true }

private theorem storeSafe {u : Control} (required : cs.stores = true)
    (h : Inv fn cs u) : DefinedStores.NoPoison u := by
  cases u with
  | running f =>
    obtain ⟨_, a, _, valid, _, checked⟩ := h
    intro resolve addr width k
    unfold next
    cases body : f.block.body with
    | nil =>
      dsimp only
      repeat' first | split | simp [fault]
    | cons st rest =>
      rw [body, replay, Bool.and_eq_true] at checked
      have known := checked.1
      simp only [required, Bool.not_true, Bool.false_or] at known
      dsimp only
      split
      · split <;> simp [fault]
      obtain ⟨name, i⟩ := st
      cases i <;> try simp [fault]
      case load => split <;> simp
      case call => split <;> (try split) <;> simp
      case store ty ptr v align _ =>
        obtain ⟨_, eq⟩ := Option.isSome_iff_exists.mp
          (show (read a.regs ty.bits v).isSome = true from known)
        obtain ⟨x, hx, _⟩ := operand valid.1 eq
        simp only [hx]
        cases access resolve f.rt ty ptr <;> simp
  | _ => trivial

private theorem returnStores {cuts : Cert} {s t : Hardware.System p d} {l : Label}
    (inv : Inv fn (storePlan cuts) (s.cpus c).control)
    (ret : Dispatch.CallReturn c s l t) :
    Inv fn (storePlan cuts) (t.cpus c).control := by
  cases ret with
  | resume w f name call rest rt pc body outside keeps =>
    rw [pc] at inv
    obtain ⟨same, a, _, valid, _, tail⟩ := inv
    rw [body, replay, Bool.and_eq_true] at tail
    simp only [setControl, ↓reduceIte]
    refine ⟨same, transfer (storePlan cuts) a ⟨name, .call call⟩, none,
      ⟨?_, ?_⟩, trivial, tail.2⟩
    · intro m
      cases name with
      | none => rw [keeps m (by simp)]; exact valid.1 m
      | some n =>
        simp only [transfer, outside, Bool.false_eq_true, ↓reduceIte, lookup_put]
        split
        · cases callee : call.callee <;>
            simp [callValue, callee, summary, target, storePlan, satisfies]
        · rename_i ne
          rw [keeps m (by simp [Ne.symm ne])]
          exact valid.1 m
    · cases name <;> simp [transfer, outside, advance, nextSource, Snapshot]

def StoresVerified (fn : Fn) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (s : Hardware.System p d), Dispatch.entry fn (s.cpus c).control →
    ContractSatisfied (Dispatch.returning p d b c) s (DefinedStores.contract p d b c fn)

theorem verifiedStores {cuts : Cert} (ok : checkPlan fn (storePlan cuts) = true) :
    StoresVerified fn := by
  intro p d b c s entry
  have post : ∀ t, Reachable (Dispatch.returning p d b c) s t →
      DefinedStores.NoPoison (t.cpus c).control := by
    intro t reach
    apply storeSafe (fn := fn) (cs := storePlan cuts) rfl
    refine Reachable.invariant_induction (M := Dispatch.returning p d b c)
      (Inv := fun u => Inv fn (storePlan cuts) (u.cpus c).control)
      (init_sound ok entry) ?_ t reach
    intro u l v inv step
    rcases step with hw | ret
    · exact preserve ok (.inr rfl) inv hw
    · exact returnStores inv ret
  obtain ⟨args, r, _, start⟩ := entry
  exact ⟨⟨args, r, start⟩, fun u _ _ reach _ => DefinedStores.marks (post u reach),
    post, fun _ _ _ => trivial⟩

/-- A call returns the actual emitted body's result through the 64-bit
effect interface. Each invocation starts with arbitrary word parameters.
Neither the rank nor any proposed bound occurs in these transition rules. -/
def response : Scalar → EffectResponse
  | .word x => .word x.toUInt64
  | .poison => .poison

def external (table : Table) : EffectRequest → Prop
  | .call n => target table n = none
  | _ => True

/-- Also check the suffix after arbitrary results for scalar placeholders
and unbound assembly/indirect calls. This avoids relying on a placeholder's
concrete value or the absence of a handler for an indirect target. -/
def arbitraryResult : Instr → Bool
  | .extram .. => true
  | .call c => match c.callee with
    | .fn _ => false
    | _ => true
  | _ => false

private theorem arbitrary_sound {rest : List Stmt} (v : Scalar)
    (inv : Inv fn cs (.running f)) (body : f.block.body = st :: rest)
    (arbitrary : arbitraryResult st.body = true) :
    Inv fn cs (resume f rest (f.rt.bindResult st.result v)) := by
  obtain ⟨same, a, g, h, _, tail⟩ := inv
  rw [body, replay, Bool.and_eq_true] at tail
  replace tail := tail.2
  have empty : inferValue a st.body = none ∧ transfer cs a st = advance a st ∧
      (advance a st).source = none ∧ testOf a st = none := by
    obtain ⟨name, i⟩ := st
    cases i <;> simp only [arbitraryResult, Bool.false_eq_true] at arbitrary
    case extram => cases name <;> exact ⟨rfl, rfl, rfl, rfl⟩
    case call c =>
      cases c with
      | mk callee args ret isTail =>
        cases callee <;> cases name <;> first | contradiction | exact ⟨rfl, rfl, rfl, rfl⟩
  rw [empty.2.1, empty.2.2.2] at tail
  refine ⟨same, advance a st, none, ⟨update h ?_ ?_, ?_⟩, trivial, tail⟩
  · intro m ne
    cases name : st.result with
    | none => rfl
    | some n => exact other _ (by grind)
  · intro n _
    rw [empty.1]
    trivial
  · rw [empty.2.2.1]
    trivial

/-- A separately checked implementation may supply a successful return.
The relation describes actual returns independently of any proposed range. -/
abbrev Imports := String → Scalar → Prop

def noImports : Imports := fun _ _ => False

inductive Execution (table : Table) (imports : Imports) : Fn → Nat → Control → Prop where
  | start {fn : Fn} {f : Frame} : Dispatch.entry fn (.running f) → Execution table imports fn 0 (.running f)
  | arbitrary {fn : Fn} {n : Nat} {f : Frame} {st : Stmt} {rest : List Stmt} (v : Scalar) :
      Execution table imports fn n (.running f) → f.block.body = st :: rest →
      arbitraryResult st.body = true →
      Execution table imports fn (n+1) (resume f rest (f.rt.bindResult st.result v))
  | tau {fn : Fn} {n : Nat} {f : Frame} {resolve : Resolve} {u : Control} :
      Execution table imports fn n (.running f) → next resolve f = .tau u → Execution table imports fn (n+1) u
  | ret {fn : Fn} {n : Nat} {f : Frame} {resolve : Resolve} {v : Scalar} :
      Execution table imports fn n (.running f) → next resolve f = .ret v → Execution table imports fn (n+1) (.halted v)
  | vis {fn : Fn} {n : Nat} {f : Frame} {resolve : Resolve}
      {req : EffectRequest} {k : EffectResponse → Control} (res : EffectResponse) :
      Execution table imports fn n (.running f) →
      next resolve f = .vis req k → external table req → Execution table imports fn (n+1) (k res)
  | call {fn : Fn} {n : Nat} {f : Frame} {resolve : Resolve}
      {name : String} {k : EffectResponse → Control} {row : Row} {m : Nat} {v : Scalar} :
      Execution table imports fn n (.running f) →
      next resolve f = .vis (.call name) k → target table name = some row →
      Execution table imports row.fn m (.halted v) → Execution table imports fn (n+m+1) (k (response v))
  | imported {fn : Fn} {n : Nat} {f : Frame} {resolve : Resolve}
      {name : String} {k : EffectResponse → Control} {v : Scalar} :
      Execution table imports fn n (.running f) →
      next resolve f = .vis (.call name) k → imports name v →
      Execution table imports fn (n+1) (k (response v))

/-- The ordinary prefix relation has no separately supplied calls. -/
abbrev Prefix (table : Table) := Execution table noImports

namespace Prefix
export Execution (start arbitrary tau ret vis call)
end Prefix

def Implements (table : Table) (imports : Imports) : Prop :=
  ∀ name v, imports name v → ∃ row, target table name = some row ∧ satisfies (some v) row.post

def checkTable (table : Table) : Bool :=
  table.all fun row => checkPlan row.fn (row.plan table)

variable {table : Table}

private theorem externalFits {req : EffectRequest} {row : Row}
    (free : external table req) (res : EffectResponse) :
    replyFits (row.plan table) req res := by
  cases req <;> cases res <;> try trivial
  all_goals simp only [external] at free; simp [replyFits, summary, Row.plan, free]

private theorem callFits {row callee : Row} {name : String} {v : Scalar}
    (found : target table name = some callee)
    (result : callee.rank ≤ row.rank → satisfies (some v) callee.post) :
    replyFits (row.plan table) (.call name) (response v) := by
  by_cases le : callee.rank ≤ row.rank
  · have h := result le
    cases p : callee.post with
    | none => cases v <;> simp [response, replyFits, summary, Row.plan, found, le, p]
    | some b =>
      rw [p] at h
      obtain ⟨x, eq, fitx⟩ := h
      cases eq
      simp [response, replyFits, summary, Row.plan, found, le, p]
      exact ⟨x, rfl, fitx⟩
  · cases v <;> simp [response, replyFits, summary, Row.plan, found, le]

theorem executions {imports : Imports} (ok : checkTable table = true)
    (impl : Implements table imports) :
    ∀ row n, row ∈ table → ∀ u, Execution table imports row.fn n u → Inv row.fn (row.plan table) u := by
  apply Solver.CallGraph.bottomUp Row.rank
  intro row n prior shorter mem u run
  have checked := List.all_eq_true.mp ok row mem
  have progress {m f} (lt : m < n) (path : Execution table imports row.fn m (.running f)) (resolve) :=
    next_sound resolve checked (.inl rfl) (shorter row rfl m lt mem _ path)
  cases run with
  | start entry => exact init_sound checked entry
  | arbitrary v path body arbitrary =>
    exact arbitrary_sound v (shorter row rfl _ (Nat.lt_succ_self _) mem _ path) body arbitrary
  | @ret _ m f resolve v path step =>
    have out := progress (by omega) path resolve
    rw [step] at out
    exact out
  | @tau _ m f resolve y path step =>
    have out := progress (by omega) path resolve
    rw [step] at out
    exact out
  | @vis _ m f resolve req k res path step free =>
    have out := progress (by omega) path resolve
    rw [step] at out
    exact out res (externalFits free res)
  | @imported _ m f resolve name k v path step result =>
    have out := progress (by omega) path resolve
    rw [step] at out
    obtain ⟨callee, found, fits⟩ := impl name v result
    exact out _ (callFits found (fun _ => fits))
  | @call _ m f resolve name k callee j v path step found child =>
    have out := progress (by omega) path resolve
    rw [step] at out
    have result : callee.rank ≤ row.rank → satisfies (some v) callee.post := by
      have inside := List.mem_of_find?_eq_some found
      intro le
      rcases Nat.lt_or_eq_of_le le with lt | eq
      · exact (prior callee lt j inside _ child)
      · exact (shorter callee eq j (by omega) inside _ child)
    exact out _ (callFits found result)

theorem prefixes (ok : checkTable table = true) :
    ∀ row n, row ∈ table → ∀ u, Prefix table row.fn n u → Inv row.fn (row.plan table) u :=
  executions ok (fun _ _ h => False.elim h)

/-- Same selector contract on the hardware machine, plus a second proof
covering returning calls on the supplied SSA bodies and arbitrary replies
for every other external effect. -/
def Certified (fn : Fn) (table : Table) (imports : Imports := noImports) : Prop :=
  Dispatch.Verified fn false ∧ ∀ n u, Execution table imports fn n u → Dispatch.safe u

theorem composeWith {root : Row} {rest : Table} {imports : Imports}
    (checked : (root.selectors && checkTable (root :: rest)) = true)
    (impl : Implements (root :: rest) imports) :
    Certified root.fn (root :: rest) imports := by
  obtain ⟨required, ok⟩ := Bool.and_eq_true_iff.mp checked
  have mem : root ∈ root :: rest := List.mem_cons_self
  exact ⟨verifiedPlan (List.all_eq_true.mp ok root mem) (.inl rfl) required,
    fun n u run => safe (cs := root.plan (root :: rest)) required (executions ok impl root n mem u run)⟩

theorem compose {root : Row} {rest : Table}
    (checked : (root.selectors && checkTable (root :: rest)) = true) :
    Certified root.fn (root :: rest) :=
  composeWith checked (fun _ _ h => False.elim h)

end Klean.Llvm.Reduced
