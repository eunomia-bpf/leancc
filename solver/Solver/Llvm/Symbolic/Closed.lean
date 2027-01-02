import Solver.Llvm.Symbolic.Call

/-!
# Automatic closure of direct call chains

`select` keeps, in callee-first order, each function whose paths can be shown
to reach a return using only the signatures of functions already kept.
`verified` discharges those signatures with the callee bodies, so the result
has no contract premise: every answered call is the execution of a selected
body (`Solver.Llvm.Symbolic.Call`).

The walk tracks which registers hold a defined word and which of its bits may
be set. That is enough to accept a wrap flag, `disjoint`, `nneg` or a variable
shift amount wherever no operand value can make the result poison. It follows
every branch and switch case, so it covers acyclic control flow over integers,
and pointers which are compared or passed on. Scalar intrinsics are accepted
when their operands are defined and no operand can request poison, and `freeze`
when its operand is defined. Memory, assembly, indirect calls, recursion and
operations which can trap or produce poison are rejected.

The statement is about the emitted SSA. Parameter and return attributes are
not part of that syntax. A call is one atomic step of `Effect.machine`;
refining it into stack frames, and relating the SSA to linked bytes, remain
linking obligations.
-/
namespace Klean.Llvm.Symbolic.Closed
open Effect Solver.Core Klean.Llvm.Symbolic.Call

/-- Registers known to hold a word, each with the bits which may be set in it. -/
abbrev Regs := List (String × Nat)

/-- Every set bit of `x` is set in `m`. -/
def Within (x m : Nat) : Prop := ∀ i, x.testBit i = true → m.testBit i = true

/-- All bits of a word of the given width. -/
def full (bits : Nat) : Nat := 2 ^ bits - 1

/-- All bits up to the highest one of `m`, covering every number up to `m`. -/
def upTo (m : Nat) : Nat := full (m.log2 + 1)

/-- Abstract counterpart of the register file, the pending phi snapshot and the
predecessor label. -/
structure Abs where
  pred : String
  regs : Regs
  phi : Option Regs := none

def Typed (g : Regs) (r : Rt) : Prop :=
  ∀ n m, g.lookup n = some m → ∃ x, r.get n = some (.word x) ∧ Within x m

structure Holds (a : Abs) (r : Rt) : Prop where
  pred : r.pred = a.pred
  regs : Typed a.regs r
  phi : match a.phi with
    | none => r.phiRegs = none
    | some g => ∃ old, r.phiRegs = some old ∧ Typed g { r with regs := old }

/-- The possible bits of an operand which evaluates to a word below `2 ^ bits`. -/
def possible (g : Regs) (bits : Nat) : Val → Option Nat
  | .reg n => (g.lookup n).filter fun m => decide (m < 2 ^ bits)
  | .int _ v => some (mask bits v)
  | .null => some 0
  | _ => none

def operand (g : Regs) (bits : Nat) (v : Val) : Bool := (possible g bits v).isSome

def literal (bits : Nat) : Val → Option Word
  | .int _ v => some (mask bits v)
  | _ => none

/-- The possible bits of a binary result, given those of both operands, when
the operation can neither trap nor produce poison. A divisor must be a nonzero
literal. A wrap flag is accepted when the largest operands cannot wrap, and
`disjoint` when no bit may be set on both sides. -/
def transfer (op : BinOp) (fl : Flags) (w a b : Nat) (rhs : Val) : Option Nat :=
  let fits (n : Nat) : Bool :=
    (!fl.nuw || decide (n < 2 ^ w)) && (!fl.nsw || decide (n < 2 ^ (w - 1)))
  match op with
  | .and => some (a &&& b)
  | .or => if !fl.disjoint || a &&& b == 0 then some (a ||| b) else none
  | .xor => some (a ||| b)
  | .add => if fits (a + b) then
      some (if a + b < 2 ^ w then upTo (a + b) else full w)
    -- A nonnegative masked field plus a negative literal cannot overflow
    -- the signed range. Unsigned wrap is still possible.
    else match literal w rhs with
      | some k =>
        if !fl.nuw && decide (a < 2 ^ (w - 1)) &&
            decide (-(2 ^ (w - 1) : Int) ≤ signedOf w k ∧ signedOf w k < 0) then
          some (full w) else none
      | none => none
  | .sub => if !fl.nuw && !fl.nsw then some (full w) else none
  | .mul => if fits (a * b) then
      some (if a * b < 2 ^ w then upTo (a * b) else full w) else none
  | .shl => if decide (b < w) && fits (a * 2 ^ b) then
      some (match literal w rhs with
        | some k => a <<< (k % 2 ^ w) &&& full w
        | none => full w) else none
  | .lshr => if decide (b < w) && !fl.exact then
      some (match literal w rhs with
        | some k => a >>> (k % 2 ^ w)
        | none => upTo a) else none
  | .ashr => if decide (b < w) && !fl.exact then
      some (if a < 2 ^ (w - 1) then upTo a else full w) else none
  | .udiv => match literal w rhs with
    | some k => if decide (k % 2 ^ w ≠ 0) && !fl.exact then some (upTo a) else none
    | none => none
  | .urem => match literal w rhs with
    | some k => if k % 2 ^ w ≠ 0 then some (upTo (min a (k % 2 ^ w - 1))) else none
    | none => none
  | .sdiv | .srem => none

def bind (a : Abs) (name : Option String) (w : Nat) : Abs :=
  match name with
  | some n => { a with regs := (n, w) :: a.regs }
  | none => a

def arguments (g : Regs) : List (String × Ty) → List Val → Bool
  | [], [] => true
  | p :: ps, v :: vs => operand g p.2.bits v && arguments g ps vs
  | _, _ => false

/-- Scalar intrinsics which yield a word for all defined operands. The flag of
`ctlz`, `cttz` and `abs` must be a literal false, which excludes poison. -/
def scalar (g : Regs) (op : ScalarOp) (w : Nat) : List Val → Bool
  | [x] => match op with
    | .reverse _ | .count .population => operand g w x
    | _ => false
  | [x, y] => match op with
    | .limit .. => operand g w x && operand g w y
    | .count .leading | .count .trailing | .abs =>
      operand g w x && literal w y == some 0
    | _ => false
  | [x, y, z] => match op with
    | .funnelShift _ => operand g w x && operand g w y && operand g w z
    | _ => false
  | _ => false

variable (env : String → Option Fn)

def step (a : Abs) (s : Stmt) : Option Abs :=
  match s.body with
  | .binop op fl w x y =>
    match possible a.regs w x, possible a.regs w y with
    | some l, some r =>
      if 0 < w then (transfer op fl w l r y).map (bind a s.result) else none
    | _, _ => none
  | .icmp _ ty x y =>
    if decide (0 < ty.bits) && operand a.regs ty.bits x && operand a.regs ty.bits y then
      some (bind a s.result (full 1)) else none
  | .select c ty t f =>
    match possible a.regs ty.bits t, possible a.regs ty.bits f with
    | some l, some r =>
      if operand a.regs 1 c then some (bind a s.result (l ||| r)) else none
    | _, _ => none
  | .zext fw tw v nneg =>
    match possible a.regs fw v with
    | some m =>
      if (!nneg || decide (m < 2 ^ (fw - 1))) && decide (fw ≤ tw) then
        some (bind a s.result m) else none
    | none => none
  | .sext fw tw v =>
    if operand a.regs fw v then some (bind a s.result (full tw)) else none
  | .ptrtoint tw v =>
    -- A word within a 64-bit mask carries no block tag.
    match possible a.regs 64 v with
    | some m => some (bind a s.result (m &&& full tw))
    | none => none
  | .trunc fw tw v fl =>
    match possible a.regs fw v with
    | some m =>
      if (!fl.nuw || decide (m < 2 ^ tw)) &&
          (!fl.nsw || decide (m < 2 ^ (tw - 1)) && decide (tw ≤ fw)) then
        some (bind a s.result (m &&& full tw)) else none
    | none => none
  | .phi ty inc =>
    match inc.find? (fun e => e.2 == a.pred) with
    | none => none
    | some (v, _) =>
      let source := a.phi.getD a.regs
      match possible source ty.bits v with
      | some m => some { bind a s.result m with phi := some source }
      | none => none
  | .freeze ty v =>
    match possible a.regs ty.bits v with
    | some m => some (bind a s.result m)
    | none => none
  | .call c =>
    match c.callee, scalarCall c with
    | .fn _, some (op, w) =>
      if scalar a.regs op w c.args then some (bind a s.result (full w)) else none
    | .fn n, none =>
      -- A lifetime marker runs no code and binds no callee. Its pointer
      -- operand must be defined, and it has no result to bind.
      match lifetimeMarker c with
      | some ptr => if operand a.regs 64 ptr && c.ret.isNone then some a else none
      | none =>
        match (env n).filter (fun _ => (lifetimeMarker c).isNone && (memCall c).isNone) with
        | none => none
        | some g =>
          if arguments a.regs g.params c.args && ((c.ret.getD .void).bits == g.ret.bits) then
            match c.ret with
            | none => some a
            | some t => if t.bits ≤ 64 then some (bind a s.result (full t.bits)) else none
          else none
    | _, _ => none
  | _ => none

def body (a : Abs) : List Stmt → Option Abs
  | [] => some a
  | s :: rest => (step env a s).bind (body · rest)

/-- Follow every path from `label`, at most `fuel` blocks long. Every return
must satisfy `accept` on the path state after its last instruction. -/
def walkState {σ : Type} (accept : σ → Bool) (scan : σ → Abs → List Stmt → Option (σ × Abs)) (f : Fn) :
    Nat → σ → Abs → String → Bool
  | 0, _, _, _ => false
  | fuel + 1, st, a, label =>
    match f.blocks.find? (fun b => b.label == label) with
    | none => false
    | some blk =>
      match scan st a blk.body with
      | none => false
      | some (st', out) =>
        let next := walkState accept scan f fuel st' ⟨blk.label, out.regs, none⟩
        match blk.term with
        | .ret (some v) => accept st' && operand out.regs f.ret.bits v
        | .ret none => accept st'
        | .br t => next t
        | .cbr c t e => operand out.regs 1 c && next t && next e
        | .switch v d cases =>
          operand out.regs 64 v && next d && cases.all fun c => next c.target
        | _ => false

def walkWith (scan : Abs → List Stmt → Option Abs) (f : Fn) (fuel : Nat) :=
  walkState (fun _ => true) (fun _ a body => (scan a body).map ((), ·)) f fuel ()

def walk := walkWith (body env)

def entryRegs (f : Fn) : Regs := f.params.map fun p => (p.1, full p.2.bits)

def checkFn (f : Fn) : Bool := walk env f f.blocks.length ⟨"", entryRegs f, none⟩ "entry"

/-- Arguments of the declared arity and widths. -/
def Fits : List (String × Ty) → List Word → Prop
  | [], [] => True
  | p :: ps, x :: xs => x < 2 ^ p.2.bits ∧ Fits ps xs
  | _, _ => False

/-! ## Soundness of the walk -/

theorem get_set (r : Rt) (n m : String) (v : Scalar) :
    (r.set n v).get m = if m = n then some v else r.get m := by
  by_cases h : m = n
  · subst m; simp [Rt.set, Rt.get]
  · have other : (n == m) = false := by simp [Ne.symm h]
    simp only [Rt.set, Rt.get, List.find?_cons, other, h, ↓reduceIte, List.find?_filter]
    congr 2
    funext x
    by_cases e : x.1 = m
    · simp [e, h]
    · simp [e]

theorem Within.le {x m : Nat} (h : Within x m) : x ≤ m := Nat.le_of_testBit h

theorem Within.lt {x m n : Nat} (h : Within x m) (small : m < n) : x < n :=
  Nat.lt_of_le_of_lt h.le small

theorem within_full {x bits : Nat} (h : x < 2 ^ bits) : Within x (full bits) := by
  intro i set
  have : i < bits := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt (Nat.ge_two_pow_of_testBit set) h)
  simp [full, this]

theorem within_upTo {x m : Nat} (h : x ≤ m) : Within x (upTo m) :=
  within_full (Nat.lt_of_le_of_lt h Nat.lt_log2_self)

theorem within_refl (x : Nat) : Within x x := fun _ h => h

theorem Within.left {x a : Nat} (h : Within x a) (b : Nat) : Within x (a ||| b) :=
  fun i set => by simp [h i set]

theorem Within.right {x b : Nat} (h : Within x b) (a : Nat) : Within x (a ||| b) :=
  fun i set => by simp [h i set]

theorem Within.and {x y a b : Nat} (l : Within x a) (r : Within y b) :
    Within (x &&& y) (a &&& b) := by
  intro i set
  simp only [Nat.testBit_and, Bool.and_eq_true] at set ⊢
  exact ⟨l i set.1, r i set.2⟩

theorem Within.or {x y a b : Nat} (l : Within x a) (r : Within y b) :
    Within (x ||| y) (a ||| b) := by
  intro i set
  simp only [Nat.testBit_or, Bool.or_eq_true] at set ⊢
  exact set.imp (l i) (r i)

theorem Within.xor {x y a b : Nat} (l : Within x a) (r : Within y b) :
    Within (x ^^^ y) (a ||| b) := by
  intro i set
  rw [Nat.testBit_xor] at set
  rw [Nat.testBit_or, Bool.or_eq_true]
  cases h : x.testBit i
  · exact .inr (r i (by simpa [h] using set))
  · exact .inl (l i h)

theorem Within.disjoint {x y a b : Nat} (l : Within x a) (r : Within y b) (none : a &&& b = 0) :
    x &&& y = 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.zero_testBit]
  cases h : (x &&& y).testBit i
  · rfl
  · simpa [none] using l.and r i h

theorem Within.mod {x m : Nat} (h : Within x m) (bits : Nat) :
    Within (x % 2 ^ bits) (m &&& full bits) := by
  intro i set
  simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at set
  simp [full, set.1, h i set.2]

theorem Within.shiftLeft {x m : Nat} (h : Within x m) (k : Nat) : Within (x <<< k) (m <<< k) := by
  intro i set
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true] at set ⊢
  exact ⟨set.1, h _ set.2⟩

theorem Within.shiftRight {x m : Nat} (h : Within x m) (k : Nat) :
    Within (x >>> k) (m >>> k) := by
  intro i set
  simp only [Nat.testBit_shiftRight] at set ⊢
  exact h _ set

theorem Typed.set {g : Regs} {r : Rt} (ok : Typed g r) {n : String} {w : Nat} {x : Word}
    (fits : Within x w) : Typed ((n, w) :: g) (r.set n (.word x)) := by
  intro m k found
  rw [get_set]
  by_cases h : m = n
  · subst m
    simp only [List.lookup_cons_self, Option.some.injEq] at found
    exact ⟨x, by simp, found ▸ fits⟩
  · have other : (m == n) = false := by simp [h]
    simp only [List.lookup_cons, other] at found
    simpa [h] using ok m k found

theorem Holds.bind {a : Abs} {r : Rt} (ok : Holds a r) (name : Option String) {w : Nat}
    {x : Word} (fits : Within x w) : Holds (bind a name w) (r.bindResult name (.word x)) := by
  cases name with
  | none => exact ok
  | some n =>
    refine ⟨ok.pred, ok.regs.set fits, ?_⟩
    have snapshot := ok.phi
    simp only [Closed.bind] at snapshot ⊢
    cases h : a.phi with
    | none => simpa [h, Rt.bindResult, Rt.set] using snapshot
    | some g => simpa [h, Rt.bindResult, Rt.set, Typed, Rt.get] using snapshot

theorem mask_lt (w : Nat) (v : Int) : mask w v < 2 ^ w := by
  have pos : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have cast : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  unfold mask
  rw [Int.toNat_lt (Int.emod_nonneg v (Int.ne_of_gt pos)), cast]
  exact Int.emod_lt_of_pos v pos

theorem maskU_lt (w : Nat) (x : Word) : maskU w x < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

theorem possible_sound {g : Regs} {r : Rt} (typed : Typed g r) {bits : Nat} {v : Val}
    {m : Nat} (ok : possible g bits v = some m) :
    ∃ x, evalScalar r bits v = some (.word x) ∧ Within x m ∧ m < 2 ^ bits := by
  cases v with
  | reg n =>
    simp only [possible, Option.filter_eq_some_iff, decide_eq_true_eq] at ok
    obtain ⟨x, got, within⟩ := typed n m ok.1
    exact ⟨x, got, within, ok.2⟩
  | int t k =>
    cases ok
    exact ⟨_, rfl, within_refl _, mask_lt _ _⟩
  | null =>
    cases ok
    exact ⟨0, rfl, within_refl _, Nat.two_pow_pos _⟩
  | _ => simp [possible] at ok

theorem operand_sound {g : Regs} {r : Rt} (typed : Typed g r) {bits : Nat} {v : Val}
    (ok : operand g bits v = true) :
    ∃ x, evalScalar r bits v = some (.word x) ∧ x < 2 ^ bits := by
  obtain ⟨m, found⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨x, got, within, small⟩ := possible_sound typed found
  exact ⟨x, got, within.lt small⟩

theorem literal_sound {r : Rt} {bits : Nat} {v : Val} {k x : Word}
    (lit : literal bits v = some k) (got : evalScalar r bits v = some (.word x)) : x = k := by
  cases v <;> simp [literal, evalScalar] at lit got
  exact got.symm.trans lit

theorem transfer_sound {op : BinOp} {fl : Flags} {w a b out : Nat} {rhs : Val} {r : Rt}
    {x y : Word} (ok : transfer op fl w a b rhs = some out)
    (got : evalScalar r w rhs = some (.word y))
    (left : Within x a) (right : Within y b) (aw : a < 2 ^ w) (bw : b < 2 ^ w) :
    ∃ z, evalBinary op fl w (.word x) (.word y) = some (.word z) ∧ Within z out := by
  have xw := left.lt aw
  have yw := right.lt bw
  have xm : x % 2 ^ w = x := Nat.mod_eq_of_lt xw
  have ym : y % 2 ^ w = y := Nat.mod_eq_of_lt yw
  have lit : ∀ k, literal w rhs = some k → y = k := fun k h => literal_sound h got
  have kept : ∀ z, z < 2 ^ w → ∀ n, z ≤ n →
      Within z (if n < 2 ^ w then upTo n else full w) := by
    intro z zw n le
    split
    · exact within_upTo le
    · exact within_full zw
  have signed : ∀ v : Nat, v < 2 ^ (w - 1) → signedOf w v = v := fun v h => by
    simp [signedOf, h]
  have range : ∀ v : Nat, v < 2 ^ (w - 1) →
      -(2 ^ (w - 1) : Int) ≤ (v : Int) ∧ (v : Int) ≤ 2 ^ (w - 1) - 1 := by
    intro v h
    have cast : (v : Int) < 2 ^ (w - 1) := by exact_mod_cast h
    omega
  suffices ∃ z, evalBinop op fl w x y = some z ∧ Within z out by
    obtain ⟨z, value, within⟩ := this
    refine ⟨z, ?_, within⟩
    cases op <;> simp [evalBinary, deferred, value]
  cases op with
  | and =>
    cases ok
    exact ⟨x &&& y, by simp [evalBinop, xm, ym], left.and right⟩
  | xor =>
    cases ok
    exact ⟨x ^^^ y, by simp [evalBinop, xm, ym], left.xor right⟩
  | or =>
    simp only [transfer] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      refine ⟨x ||| y, ?_, left.or right⟩
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      rcases h with unflagged | apart
      · simp [evalBinop, xm, ym, unflagged]
      · simp [evalBinop, xm, ym, left.disjoint right apart]
  | add =>
    simp only [transfer] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      have le : x + y ≤ a + b := Nat.add_le_add left.le right.le
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      have unsigned : fl.nuw = false ∨ x + y < 2 ^ w :=
        h.1.imp id (Nat.lt_of_le_of_lt le)
      have wrap : fl.nsw = false ∨ (signedOf w x = x ∧ signedOf w y = y ∧
          -(2 ^ (w - 1) : Int) ≤ (x : Int) + y ∧ (x : Int) + y ≤ 2 ^ (w - 1) - 1) := by
        refine h.2.imp id fun small => ?_
        have sum := Nat.lt_of_le_of_lt le small
        have bounds := range (x + y) sum
        rw [Int.natCast_add] at bounds
        exact ⟨signed x (by omega), signed y (by omega), bounds⟩
      refine ⟨(x + y) % 2 ^ w, ?_,
        kept _ (Nat.mod_lt _ (Nat.two_pow_pos w)) _ (Nat.le_trans (Nat.mod_le _ _) le)⟩
      rcases unsigned with u | u <;> rcases wrap with s | ⟨sx, sy, low, high⟩ <;>
        simp [evalBinop, maskU, *]
    next =>
      split at ok <;> try contradiction
      next k hk =>
        split at ok <;> try contradiction
        next bounds =>
          cases ok
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at bounds
          obtain ⟨⟨nuw, low⟩, lo, hi⟩ := bounds
          have eq := lit k hk
          subst k
          have sx := signed x (left.lt low)
          obtain ⟨_, upper⟩ := range x (left.lt low)
          have fits : -(2 ^ (w - 1) : Int) ≤ (x : Int) + signedOf w y ∧
              (x : Int) + signedOf w y ≤ 2 ^ (w - 1) - 1 := by omega
          exact ⟨maskU w (x + y), by simp [evalBinop, xm, ym, nuw, sx, fits],
            within_full (maskU_lt _ _)⟩
  | sub =>
    simp only [transfer] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨_, by simp [evalBinop, h.1, h.2, maskU]; rfl,
        within_full (Nat.mod_lt _ (Nat.two_pow_pos w))⟩
  | mul =>
    simp only [transfer] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      have le : x * y ≤ a * b := Nat.mul_le_mul left.le right.le
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      have unsigned : fl.nuw = false ∨ x * y < 2 ^ w :=
        h.1.imp id (Nat.lt_of_le_of_lt le)
      have wrap : fl.nsw = false ∨ (signedOf w x * signedOf w y = (x : Int) * y ∧
          -(2 ^ (w - 1) : Int) ≤ (x : Int) * y ∧ (x : Int) * y ≤ 2 ^ (w - 1) - 1) := by
        refine h.2.imp id fun small => ?_
        have product := Nat.lt_of_le_of_lt le small
        have bounds := range (x * y) product
        rw [Int.natCast_mul] at bounds
        refine ⟨?_, bounds⟩
        by_cases zx : x = 0
        · simp [zx, signed 0 (Nat.two_pow_pos _)]
        by_cases zy : y = 0
        · simp [zy, signed 0 (Nat.two_pow_pos _)]
        rw [signed x (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero zy)) product),
          signed y (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left y (Nat.pos_of_ne_zero zx)) product)]
      refine ⟨(x * y) % 2 ^ w, ?_,
        kept _ (Nat.mod_lt _ (Nat.two_pow_pos w)) _ (Nat.le_trans (Nat.mod_le _ _) le)⟩
      rcases unsigned with u | u <;> rcases wrap with s | ⟨product, low, high⟩ <;>
        simp [evalBinop, maskU, *]
  | shl =>
    simp only [transfer] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨amount, unsignedFlag, signedFlag⟩ := h
      have below : y < w := Nat.lt_of_le_of_lt right.le amount
      have le : x * 2 ^ y ≤ a * 2 ^ b :=
        Nat.mul_le_mul left.le (Nat.pow_le_pow_right (by decide) right.le)
      have unsigned : fl.nuw = false ∨ x * 2 ^ y < 2 ^ w :=
        unsignedFlag.imp id (Nat.lt_of_le_of_lt le)
      have wrap : fl.nsw = false ∨ (signedOf w x = x ∧
          -(2 ^ (w - 1) : Int) ≤ (x : Int) * 2 ^ y ∧ (x : Int) * 2 ^ y ≤ 2 ^ (w - 1) - 1) := by
        refine signedFlag.imp id fun small => ?_
        have product := Nat.lt_of_le_of_lt le small
        have bounds := range (x * 2 ^ y) product
        rw [Int.natCast_mul, Int.natCast_pow] at bounds
        exact ⟨signed x (Nat.lt_of_le_of_lt
          (Nat.le_mul_of_pos_right x (Nat.two_pow_pos y)) product), bounds⟩
      refine ⟨(x * 2 ^ y) % 2 ^ w, ?_, ?_⟩
      · rcases unsigned with u | u <;> rcases wrap with s | ⟨sx, low, high⟩ <;>
          simp [evalBinop, maskU, Nat.not_le.mpr below, *]
      · split
        next k found =>
          have amountEq : y = k % 2 ^ w := by rw [← lit k found, ym]
          rw [amountEq, ← Nat.shiftLeft_eq]
          exact (left.shiftLeft _).mod w
        next => exact within_full (Nat.mod_lt _ (Nat.two_pow_pos w))
  | lshr =>
    simp only [transfer] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      have below : y < w := Nat.lt_of_le_of_lt right.le h.1
      refine ⟨x / 2 ^ y, by simp [evalBinop, xm, ym, h.2, Nat.not_le.mpr below], ?_⟩
      split
      next k found =>
        have amountEq : y = k % 2 ^ w := by rw [← lit k found, ym]
        rw [amountEq, ← Nat.shiftRight_eq_div_pow]
        exact left.shiftRight _
      next => exact within_upTo (Nat.le_trans (Nat.div_le_self _ _) left.le)
  | ashr =>
    simp only [transfer] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      have below : y < w := Nat.lt_of_le_of_lt right.le h.1
      refine ⟨mask w (Int.fdiv (signedOf w x) (2 ^ y : Int)),
        by simp [evalBinop, xm, ym, h.2, Nat.not_le.mpr below], ?_⟩
      split
      next positive =>
        have small : x < 2 ^ (w - 1) := left.lt positive
        have le : x / 2 ^ y ≤ x := Nat.div_le_self _ _
        have value : mask w (Int.fdiv (signedOf w x) (2 ^ y : Int)) = x / 2 ^ y := by
          rw [signed x small, Int.fdiv_eq_ediv_of_nonneg _ (Int.pow_nonneg (by decide))]
          have cast : (x : Int) / 2 ^ y = ((x / 2 ^ y : Nat) : Int) := by simp
          have wide : ((x / 2 ^ y : Nat) : Int) < 2 ^ w := by
            exact_mod_cast Nat.lt_of_le_of_lt le xw
          rw [cast, mask, Int.emod_eq_of_lt (Int.natCast_nonneg _) wide, Int.toNat_natCast]
        rw [value]
        exact within_upTo (Nat.le_trans le left.le)
      next => exact within_full (mask_lt _ _)
  | udiv =>
    simp only [transfer] at ok
    split at ok <;> try contradiction
    next k found =>
      split at ok <;> try contradiction
      next h =>
        cases ok
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        have nonzero : y ≠ 0 := by rw [← ym, lit k found]; exact h.1
        exact ⟨x / y, by simp [evalBinop, xm, ym, h.2, nonzero],
          within_upTo (Nat.le_trans (Nat.div_le_self _ _) left.le)⟩
  | urem =>
    simp only [transfer] at ok
    split at ok <;> try contradiction
    next k found =>
      split at ok <;> try contradiction
      next h =>
        cases ok
        have divisor : k % 2 ^ w = y := by rw [← lit k found, ym]
        rw [divisor] at h ⊢
        have below := Nat.mod_lt x (Nat.pos_of_ne_zero h)
        have le : x % y ≤ x := Nat.mod_le _ _
        exact ⟨x % y, by simp [evalBinop, xm, ym, h],
          within_upTo (Nat.le_min.mpr ⟨Nat.le_trans le left.le, Nat.le_pred_of_lt below⟩)⟩
  | sdiv => simp [transfer] at ok
  | srem => simp [transfer] at ok

theorem arguments_sound {g : Regs} {r : Rt} (typed : Typed g r) :
    ∀ {ps : List (String × Ty)} {vs : List Val}, arguments g ps vs = true →
      vs.length = ps.length ∧
        ∃ xs, (ps.zip vs).mapM (fun p => evalVal r p.1.2.bits p.2) = some xs ∧ Fits ps xs := by
  intro ps
  induction ps with
  | nil =>
    intro vs ok
    cases vs with
    | nil => exact ⟨rfl, [], rfl, trivial⟩
    | cons => simp [arguments] at ok
  | cons p ps ih =>
    intro vs ok
    cases vs with
    | nil => simp [arguments] at ok
    | cons v vs =>
      simp only [arguments, Bool.and_eq_true] at ok
      obtain ⟨x, got, small⟩ := operand_sound typed ok.1
      obtain ⟨length, xs, all, fits⟩ := ih ok.2
      have word : evalVal r p.2.bits v = some x := by simp [evalVal, got, Scalar.concrete]
      exact ⟨by simp [length], x :: xs, by simp [word, all], small, fits⟩

theorem reverseGroups_lt (k x n : Nat) : reverseGroups k x n < 2 ^ (k * n) := by
  induction n with
  | zero => simp [reverseGroups]
  | succ n ih =>
    rw [reverseGroups, Nat.mul_succ]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k))
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
    · rw [Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos k)

theorem literal_eval {r : Rt} {bits : Nat} {v : Val} {k : Word}
    (lit : literal bits v = some k) : evalScalar r bits v = some (.word k) := by
  cases v <;> simp [literal] at lit
  simp [evalScalar, lit]

theorem scalar_sound {g : Regs} {r : Rt} (typed : Typed g r) {op : ScalarOp} {w : Nat}
    {args : List Val} (ok : scalar g op w args = true) :
    ∃ xs z, args.mapM (evalScalar r w) = some xs ∧
      op.eval w xs = some (.word z) ∧ z < 2 ^ w := by
  have width : w < 2 ^ w := Nat.lt_two_pow_self
  match args, ok with
  | [x], ok =>
    cases op with
    | reverse kind =>
      obtain ⟨u, got, _⟩ := operand_sound typed ok
      cases kind with
      | bits =>
        exact ⟨[.word u], reverseGroups 1 u w, by simp [got], rfl,
          by simpa using reverseGroups_lt 1 u w⟩
      | bytes =>
        exact ⟨[.word u], reverseGroups 8 u (w / 8), by simp [got], rfl,
          Nat.lt_of_lt_of_le (reverseGroups_lt 8 u (w / 8))
            (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le w 8))⟩
    | count kind =>
      cases kind <;> simp only [scalar, Bool.false_eq_true] at ok
      obtain ⟨u, got, _⟩ := operand_sound typed ok
      refine ⟨[.word u], (List.range w).countP u.testBit, by simp [got], rfl,
        Nat.lt_of_le_of_lt ?_ width⟩
      exact Nat.le_trans List.countP_le_length (by simp)
    | _ => simp [scalar] at ok
  | [x, y], ok =>
    cases op with
    | limit signed high =>
      simp only [scalar, Bool.and_eq_true] at ok
      obtain ⟨u, gotU, _⟩ := operand_sound typed ok.1
      obtain ⟨v, gotV, _⟩ := operand_sound typed ok.2
      exact ⟨[.word u, .word v], _, by simp [gotU, gotV], rfl, BitVec.isLt _⟩
    | abs =>
      simp only [scalar, Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨u, gotU, _⟩ := operand_sound typed ok.1
      have gotF := literal_eval (r := r) ok.2
      exact ⟨[.word u, .word 0], (BitVec.ofNat w u).abs.toNat, by simp [gotU, gotF],
        by simp [ScalarOp.eval, guard], BitVec.isLt _⟩
    | count kind =>
      cases kind with
      | population => simp [scalar] at ok
      | leading =>
        simp only [scalar, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨u, gotU, _⟩ := operand_sound typed ok.1
        have gotF := literal_eval (r := r) ok.2
        by_cases zero : maskU w u = 0
        · exact ⟨[.word u, .word 0], w, by simp [gotU, gotF],
            by simp [ScalarOp.eval, BitCount.eval, guard, zero], width⟩
        · refine ⟨[.word u, .word 0], w - 1 - (maskU w u).log2, by simp [gotU, gotF],
            by simp [ScalarOp.eval, BitCount.eval, guard, zero],
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) width⟩
      | trailing =>
        simp only [scalar, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨u, gotU, _⟩ := operand_sound typed ok.1
        have gotF := literal_eval (r := r) ok.2
        by_cases zero : maskU w u = 0
        · exact ⟨[.word u, .word 0], w, by simp [gotU, gotF],
            by simp [ScalarOp.eval, BitCount.eval, guard, zero], width⟩
        · refine ⟨[.word u, .word 0], ((List.range w).find? (maskU w u).testBit).getD w,
            by simp [gotU, gotF], by simp [ScalarOp.eval, BitCount.eval, guard, zero],
            Nat.lt_of_le_of_lt ?_ width⟩
          cases found : (List.range w).find? (maskU w u).testBit with
          | none => exact Nat.le_refl _
          | some i => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some found))
    | _ => simp [scalar] at ok
  | [x, y, z], ok =>
    cases op with
    | funnelShift left =>
      simp only [scalar, Bool.and_eq_true] at ok
      obtain ⟨u, gotU, _⟩ := operand_sound typed ok.1.1
      obtain ⟨v, gotV, _⟩ := operand_sound typed ok.1.2
      obtain ⟨n, gotN, _⟩ := operand_sound typed ok.2
      exact ⟨[.word u, .word v, .word n], _, by simp [gotU, gotV, gotN], rfl, BitVec.isLt _⟩
    | _ => simp [scalar] at ok
  | [], ok => simp [scalar] at ok
  | _ :: _ :: _ :: _ :: _, ok => simp [scalar] at ok

/-- The signature of a function as a contract: fitting arguments yield a word
of the return width. -/
def signature (g : Fn) : Klean.Llvm.Symbolic.Call.Contract :=
  ⟨Fits g.params, fun _ v => ∃ x, v = .word x ∧ x < 2 ^ g.ret.bits⟩

variable {env}
variable {prog : String → Option Fn} {calls : Calls}

/-- Each callee in scope is the linked definition and its signature may be used. -/
def Provides (env prog : String → Option Fn) (calls : Calls) : Prop :=
  ∀ n g, env n = some g → prog n = some g ∧
    ∀ args K, Fits g.params args → (∀ v, (signature g).post args v → K v) → calls n args K

theorem step_sound (provides : Provides env prog calls) {a out : Abs} {s : Stmt}
    (ok : step env a s = some out) {r : Rt} (holds : Holds a r) {rest : List Stmt}
    {Q : Rt → Prop} (next : ∀ t, Holds out t → Body prog calls t rest Q) :
    Body prog calls r (s :: rest) Q := by
  have local_ : ∀ t, site s.body = none → internal r s.body = true →
      applyInstr r s.result s.body = some t → Holds out t → Body prog calls r (s :: rest) Q := by
    intro t direct priv run typed
    simp only [Body, direct]
    exact ⟨priv, t, run, next t typed⟩
  cases kind : s.body with
  | binop op fl w x y =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next l rm first second =>
      split at ok <;> try contradiction
      next positive =>
        obtain ⟨result, moved, rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨u, gotU, withinU, smallU⟩ := possible_sound holds.regs first
        obtain ⟨v, gotV, withinV, smallV⟩ := possible_sound holds.regs second
        obtain ⟨z, value, within⟩ := transfer_sound moved gotV withinU withinV smallU smallV
        have width : (w == 0) = false := beq_false_of_ne (Nat.ne_of_gt positive)
        exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
          (by simp [applyInstr, kind, width, gotU, gotV, value]) (holds.bind _ within)
  | icmp pred w x y =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨positive, left⟩, right⟩ := h
      obtain ⟨u, gotU, _⟩ := operand_sound holds.regs left
      obtain ⟨v, gotV, _⟩ := operand_sound holds.regs right
      have width : (w == 0) = false := by
        cases w with
        | int bits => exact show (bits == 0) = false from beq_false_of_ne (Nat.ne_of_gt positive)
        | ptr => rfl
      have bit : ∀ b : Bool, Within (if b = true then 1 else 0) (full 1) :=
        fun b => within_full (by cases b <;> decide)
      exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
        (by simp only [applyInstr, kind, width, Bool.false_eq_true, ↓reduceIte, gotU, gotV,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl) (holds.bind _ (bit _))
  | select c ty t f =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next l rm first second =>
      split at ok <;> try contradiction
      next cond =>
        cases ok
        obtain ⟨b, gotC, small⟩ := operand_sound holds.regs cond
        have narrow : maskU 1 b = b := Nat.mod_eq_of_lt small
        obtain ⟨u, gotU, withinU, _⟩ := possible_sound holds.regs first
        obtain ⟨v, gotV, withinV, _⟩ := possible_sound holds.regs second
        have within : Within (if b != 0 then u else v) (l ||| rm) := by
          split
          · exact withinU.left _
          · exact withinV.right _
        exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
          (by simp [applyInstr, kind, gotC, gotU, gotV, narrow]) (holds.bind _ within)
  | zext fw tw v nneg =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next m found =>
      split at ok <;> try contradiction
      next h =>
        cases ok
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        obtain ⟨flag, wider⟩ := h
        obtain ⟨u, got, within, small⟩ := possible_sound holds.regs found
        have narrow : maskU fw u = u := Nat.mod_eq_of_lt (within.lt small)
        have wide : maskU tw u = u := Nat.mod_eq_of_lt
          (Nat.lt_of_lt_of_le (within.lt small) (Nat.pow_le_pow_right (by decide) wider))
        have value : evalZext fw tw nneg (.word u) = .word u := by
          cases nneg
          · simp [evalZext, Scalar.map, narrow, wide]
          · have positive : u < 2 ^ (fw - 1) := within.lt (flag.resolve_left (by simp))
            simp [evalZext, narrow, wide, positive]
        exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
          (by simp [applyInstr, kind, got, value]) (holds.bind _ within)
  | sext fw tw v =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next source =>
      cases ok
      obtain ⟨u, got, _⟩ := operand_sound holds.regs source
      exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
        (by simp [applyInstr, kind, got, Scalar.map]; rfl)
        (holds.bind _ (within_full (mask_lt _ _)))
  | trunc fw tw v fl =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next m found =>
      split at ok <;> try contradiction
      next h =>
        cases ok
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        obtain ⟨u, got, within, small⟩ := possible_sound holds.regs found
        have narrow : maskU fw u = u := Nat.mod_eq_of_lt (within.lt small)
        have unsigned : fl.nuw = false ∨ maskU tw u = u :=
          h.1.imp id fun fits => Nat.mod_eq_of_lt (within.lt fits)
        have signed : fl.nsw = false ∨ (maskU tw u = u ∧ signedOf fw u = signedOf tw u) := by
          refine h.2.imp id fun ⟨fits, narrower⟩ => ?_
          have short : u < 2 ^ (tw - 1) := within.lt fits
          have wider : u < 2 ^ (fw - 1) :=
            Nat.lt_of_lt_of_le short
              (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right narrower 1))
          refine ⟨Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le short
            (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))), ?_⟩
          simp [signedOf, short, wider]
        have exact_ : ((fl.nuw && u != maskU tw u) ||
            (fl.nsw && signedOf fw u != signedOf tw (maskU tw u))) = false := by
          rcases unsigned with a | a <;> rcases signed with b | ⟨b, c⟩ <;> simp [*]
        have value : evalTrunc fw tw fl (.word u) = .word (u % 2 ^ tw) := by
          simp only [evalTrunc, narrow, exact_, Bool.false_eq_true, ↓reduceIte]
          rfl
        exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
          (by simp [applyInstr, kind, got, value]) (holds.bind _ (within.mod tw))
  | ptrtoint tw v =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next m found =>
      cases ok
      obtain ⟨u, got, within, small⟩ := possible_sound holds.regs found
      have flat : u < 2 ^ 64 := within.lt small
      exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
        (by simp [applyInstr, kind, got, evalPtrtoint, flat, maskU])
        (holds.bind _ (within.mod tw))
  | phi ty inc =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next v label found =>
      split at ok <;> try contradiction
      next m source =>
        cases ok
        have incoming : inc.find? (fun e => e.2 == r.pred) = some (v, label) := by
          rw [holds.pred]; exact found
        have snapshot : Typed (a.phi.getD a.regs) r.phiSource := by
          have saved := holds.phi
          cases h : a.phi with
          | none =>
            rw [h] at saved
            simpa [Rt.phiSource, saved, Typed, Rt.get] using holds.regs
          | some g =>
            rw [h] at saved
            obtain ⟨old, kept, typed⟩ := saved
            simpa [Rt.phiSource, kept, Typed, Rt.get] using typed
        obtain ⟨u, got, small, _⟩ := possible_sound snapshot source
        refine local_ { r.bindResult s.result (.word u) with phiRegs := some r.phiSource.regs }
          (by simp [site, kind]) (by simp [internal, kind])
          (by simp [applyInstr, kind, incoming, got]) ?_
        have bound := holds.bind s.result small
        refine ⟨bound.pred, bound.regs, r.phiSource.regs, rfl, ?_⟩
        simpa [Typed, Rt.get] using snapshot
  | freeze ty v =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next m source =>
      cases ok
      obtain ⟨u, got, within, _⟩ := possible_sound holds.regs source
      have present : (v == Val.undef) = false := by
        cases v <;> first | rfl | simp [possible] at source
      have bound := holds.bind s.result within
      exact local_ { r.bindResult s.result (.word u) with cursor := r.cursor + 1 }
        (by simp [site, kind]) (by simp [internal, kind])
        (by simp [applyInstr, kind, present, got, Scalar.freeze, Scalar.concrete])
        ⟨bound.pred, bound.regs, bound.phi⟩
  | call c =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next _ op w _ intrinsic =>
      split at ok <;> try contradiction
      next h =>
        cases ok
        obtain ⟨xs, z, inputs, value, small⟩ := scalar_sound holds.regs h
        exact local_ _ (by simp [site, kind, localCall, intrinsic]) (by simp [internal, kind, localCall, intrinsic])
          (by simp [applyInstr, kind, intrinsic, inputs, value]) (holds.bind _ (within_full small))
    next n target intrinsic =>
      split at ok <;> try contradiction
      next ptr eq =>
        split at ok <;> try contradiction
        next h =>
          cases ok
          obtain ⟨hptr, hret⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨x, got, small⟩ := operand_sound holds.regs hptr
          have guard : writesVarList n = false := by
                cases h : writesVarList n with
                | false => rfl
                | true =>
                  exfalso
                  have cond : ("llvm.lifetime.start".toList.isPrefixOf n.toList ||
                      "llvm.lifetime.end".toList.isPrefixOf n.toList) = true := by
                    cases hc : ("llvm.lifetime.start".toList.isPrefixOf n.toList ||
                      "llvm.lifetime.end".toList.isPrefixOf n.toList) with
                    | false => simp only [lifetimeMarker, target, hc, Bool.false_eq_true, ↓reduceIte] at eq; exact absurd eq (by simp)
                    | true => rfl
                  simp only [Bool.or_eq_true] at cond
                  simp only [writesVarList, Bool.or_eq_true] at h
                  rcases cond with hpre | hpre <;> rcases h with h | h <;>
                    rw [List.isPrefixOf_iff_prefix] at h hpre <;>
                    obtain ⟨r1, hn1⟩ := h <;>
                    obtain ⟨r2, hn2⟩ := hpre <;>
                    have hboth : _ = _ := hn1.trans hn2.symm <;> simp at hboth
          have hget : evalVal r 64 ptr = some x := by
            simp only [evalVal, got]
            rfl
          have run : applyInstr r s.result s.body = some
              { r with mem := r.mem.forget (blockOf x) } := by
            simp only [applyInstr, kind, intrinsic, target, eq, hget, guard]
            rfl
          exact local_ _ (by simp [site, kind, localCall, intrinsic, eq])
            (by simp [internal, kind, localCall, intrinsic, eq]) run
            ⟨holds.pred, holds.regs, holds.phi⟩
      next noMarker =>
        split at ok <;> try contradiction
        next g found =>
          split at ok <;> try contradiction
          next h =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨passed, width⟩ := h
            obtain ⟨found, plain⟩ := Option.filter_eq_some_iff.mp found
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
            obtain ⟨plain, bytes⟩ := plain
            obtain ⟨linked, use⟩ := provides n g found
            obtain ⟨length, xs, values, fits⟩ := arguments_sound holds.regs passed
            have direct : site s.body = some (n, c) := by simp [site, kind, target, localCall, intrinsic, plain, bytes]
            simp only [Body, direct]
            refine ⟨g, xs, linked, by simp [argWords, length, values], width,
              use xs _ fits fun v ⟨x, word, small⟩ => ?_⟩
            subst v
            cases ty : c.ret with
            | none =>
              rw [ty] at ok
              cases ok
              exact ⟨r, rfl, next r holds⟩
            | some t =>
              rw [ty] at ok width
              simp only at ok
              split at ok <;> try contradiction
              next narrow =>
                cases ok
                have small' : x < 2 ^ t.bits := width ▸ small
                exact ⟨_, by simp only [receive, small', narrow, and_self, ↓reduceIte],
                  next _ (holds.bind _ (within_full small'))⟩
  | _ => simp [step, kind] at ok

theorem body_sound (provides : Provides env prog calls) {stmts : List Stmt} :
    ∀ {a out : Abs} {r : Rt} {Q : Rt → Prop}, body env a stmts = some out → Holds a r →
      (∀ t, Holds out t → Q t) → Body prog calls r stmts Q := by
  induction stmts with
  | nil =>
    intro a out r Q ok holds post
    cases ok
    exact post r holds
  | cons s rest ih =>
    intro a out r Q ok holds post
    simp only [body, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, first, tail⟩ := ok
    exact step_sound provides first holds fun t h => ih tail h post

/-- A block interpreter may thread an additional invariant through the same
branch and phi walk. The invariant is available at the point of return. -/
theorem walkState_sound {σ : Type} {accept : σ → Bool} {scan : σ → Abs → List Stmt → Option (σ × Abs)}
    {I : σ → Rt → Prop} {post : Rt → Prop}
    (arrive : ∀ {st} t label, I st t → I st (t.arrive label))
    (done : ∀ st t, I st t → accept st = true → post t)
    (sound : ∀ {stmts st a st' out r} {Q : Rt → Prop}, scan st a stmts = some (st', out) →
      Holds a r → I st r → (∀ t, Holds out t → I st' t → Q t) → Body prog calls r stmts Q)
    {f : Fn} : ∀ {fuel : Nat} {st : σ} {a : Abs} {label : String} {r : Rt},
      walkState accept scan f fuel st a label = true → Holds a r → I st r →
      Wp prog calls f fuel r label (fun t v => post t ∧ (signature f).post [] v) := by
  intro fuel
  induction fuel with
  | zero => intro st a label r ok; simp [walkState] at ok
  | succ fuel ih =>
    intro st a label r ok holds inv
    simp only [walkState] at ok
    split at ok <;> try contradiction
    next blk found =>
      split at ok <;> try contradiction
      next st' out checked =>
        have term : localTerm blk.term = true := by
          cases h : blk.term <;> first | rfl | (rw [h] at ok; simp at ok)
        refine ⟨blk, found, term, sound checked holds inv fun t typed kept => ?_⟩
        have goto : ∀ dest, walkState accept scan f fuel st' ⟨blk.label, out.regs, none⟩ dest = true →
            Wp prog calls f fuel (t.arrive blk.label) dest (fun t v => post t ∧ (signature f).post [] v) := by
          intro dest sub
          exact ih (r := t.arrive blk.label) sub ⟨rfl, by simpa [Typed, Rt.get, Rt.arrive] using typed.regs, rfl⟩
            (arrive _ _ kept)
        cases h : blk.term with
        | ret v =>
          rw [h] at ok
          cases v with
          | none => exact ⟨.done (.word 0), rfl, done _ _ kept ok, 0, rfl, Nat.two_pow_pos _⟩
          | some v =>
            obtain ⟨exit, value⟩ := Bool.and_eq_true_iff.mp ok
            obtain ⟨x, got, small⟩ := operand_sound typed.regs value
            exact ⟨.done (.word x), by simp [finish, got], done _ _ kept exit, x, rfl, small⟩
        | br dest =>
          rw [h] at ok
          exact ⟨.jump dest, rfl, goto _ ok⟩
        | cbr c yes no =>
          rw [h] at ok
          simp only [Bool.and_eq_true] at ok
          obtain ⟨⟨cond, left⟩, right⟩ := ok
          obtain ⟨b, got, small⟩ := operand_sound typed.regs cond
          have word : controlWord t 1 c = some b :=
            controlWord_of_lt (by simp [evalVal, got, Scalar.concrete]) small
          by_cases taken : (b != 0) = true
          · refine ⟨.jump yes, ?_, goto _ left⟩
            simp [finish, word, show b ≠ 0 by simpa using taken]
          · refine ⟨.jump no, ?_, goto _ right⟩
            simp [finish, word, show b = 0 by simpa using taken]
        | switch v d cases =>
          rw [h] at ok
          simp only [Bool.and_eq_true, List.all_eq_true] at ok
          obtain ⟨⟨selector, fallback⟩, every⟩ := ok
          obtain ⟨x, got, small⟩ := operand_sound typed.regs selector
          have word : controlWord t 64 v = some x :=
            controlWord_of_lt (by simp [evalVal, got, Scalar.concrete]) small
          cases taken : cases.find? fun c => mask 64 c.value == x with
          | none => exact ⟨.jump d, by simp [finish, word, taken], goto _ fallback⟩
          | some case =>
            exact ⟨.jump case.target, by simp [finish, word, taken],
              goto _ (every case (List.mem_of_find?_eq_some taken))⟩
        | _ => rw [h] at ok; simp at ok

theorem walkWith_sound {scan : Abs → List Stmt → Option Abs} {I : Rt → Prop}
    (arrive : ∀ t label, I t → I (t.arrive label))
    (sound : ∀ {stmts a out r} {Q : Rt → Prop}, scan a stmts = some out → Holds a r → I r →
      (∀ t, Holds out t → I t → Q t) → Body prog calls r stmts Q) {f : Fn} :
    ∀ {fuel : Nat} {a : Abs} {label : String} {r : Rt}, walkWith scan f fuel a label = true →
      Holds a r → I r → Wp prog calls f fuel r label (fun t v => I t ∧ (signature f).post [] v) := by
  intro fuel a label r ok holds inv
  refine walkState_sound (I := fun _ => I) (fun t l h => arrive t l h)
    (fun _ _ h _ => h) ?_ ok holds inv
  intro stmts st a st' out r Q checked typed h k
  obtain ⟨b, run, eq⟩ := Option.map_eq_some_iff.mp checked
  cases eq
  exact sound run typed h k

theorem walk_sound (provides : Provides env prog calls) {f : Fn} :
    ∀ {fuel : Nat} {a : Abs} {label : String} {r : Rt}, walk env f fuel a label = true →
      Holds a r → Wp prog calls f fuel r label (fun _ v => (signature f).post [] v) := by
  intro fuel a label r ok holds
  have checked := walkWith_sound (prog := prog) (calls := calls) (I := fun _ => True)
    (scan := body env) (fun _ _ h => h)
    (fun h hr _ k => body_sound provides h hr fun t ht => k t ht trivial) ok holds trivial
  simpa only [true_and] using checked

theorem entry_holds {f : Fn} {args : List Word} (fits : Fits f.params args) (r : Rt) :
    Holds ⟨"", entryRegs f, none⟩ (entryState f args r) := by
  refine ⟨rfl, ?_, rfl⟩
  suffices ∀ (ps : List (String × Ty)) (xs : List Word), Fits ps xs → ∀ n w,
      (ps.map fun p => (p.1, full p.2.bits)).lookup n = some w →
      ∃ x, (((ps.zip xs).map fun ((n, _), v) => (n, Scalar.word v)).find?
        (fun e => e.1 == n)).map Prod.snd = some (.word x) ∧ Within x w by
    exact this f.params args fits
  intro ps
  induction ps with
  | nil => intro xs _ n w found; simp at found
  | cons p ps ih =>
    intro xs fits n w found
    cases xs with
    | nil => exact fits.elim
    | cons x xs =>
      by_cases h : n = p.1
      · subst n
        simp only [List.map_cons, List.lookup_cons_self, Option.some.injEq] at found
        exact ⟨x, by simp, found ▸ within_full fits.1⟩
      · have other : (n == p.1) = false := by simp [h]
        have flipped : (p.1 == n) = false := by simp [Ne.symm h]
        simp only [List.map_cons, List.lookup_cons, other] at found
        simpa [List.find?_cons, flipped] using ih xs fits.2 n w found

/-! ## Callee-first closure -/

def find (fns : List Fn) (n : String) : Option Fn := fns.find? fun g => g.name == n

/-- A function can extend a closed list when its name is new and it checks
against the signatures already present. -/
def admits (done : List Fn) (f : Fn) : Bool :=
  (find done f.name).isNone && checkFn (find done) f

/-- Untrusted ordering is harmless: a function offered before its callees is
dropped. -/
def select (fns : List Fn) : List Fn :=
  fns.foldl (fun done f => if admits done f then done ++ [f] else done) []

/-- Every element was admitted against its own prefix. -/
def Ordered (fns : List Fn) : Prop :=
  ∀ done f rest, fns = done ++ f :: rest → admits done f = true

theorem ordered_snoc {done : List Fn} {f : Fn} (ok : Ordered done) (new : admits done f = true) :
    Ordered (done ++ [f]) := by
  intro pre g post eq
  rcases List.eq_nil_or_concat post with rfl | ⟨init, last, rfl⟩
  · obtain ⟨same, one⟩ := List.append_inj' eq rfl
    cases one
    exact same ▸ new
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at eq
    exact ok pre g init (List.append_inj' eq rfl).1

theorem select_ordered (fns : List Fn) : Ordered (select fns) := by
  suffices ∀ done, Ordered done →
      Ordered (fns.foldl (fun done f => if admits done f then done ++ [f] else done) done) by
    refine this [] fun pre f rest eq => ?_
    cases pre <;> simp at eq
  induction fns with
  | nil => exact fun _ ok => ok
  | cons f rest ih =>
    intro done ok
    simp only [List.foldl_cons]
    split
    next new => exact ih _ (ordered_snoc ok new)
    next => exact ih _ ok

def contracts (fns : List Fn) : Contracts := fun n => (find fns n).map signature

def rank (fns : List Fn) (n : String) (_ : List Word) : Nat := fns.findIdx fun g => g.name == n

/-- Scalar definitions remain executable in any larger program with
the same bindings for their names. -/
theorem Ordered.dischargesIn {fns : List Fn} (ok : Ordered fns) (init : String → List Word → Rt)
    (extends_ : ∀ n g, find fns n = some g → prog n = some g) :
    Discharges prog init (contracts fns) (rank fns) := by
  intro n c args found pre
  obtain ⟨g, linked, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨named, done, rest, split, _⟩ := List.find?_eq_some_iff_append.mp linked
  have name : g.name = n := by simpa using named
  have new := ok done g rest split
  simp only [admits, Bool.and_eq_true, Option.isNone_iff_eq_none] at new
  obtain ⟨fresh, checked⟩ := new
  have index : ∀ m (pre : List Fn), find pre m = none →
      ∀ post, (pre ++ post).findIdx (fun h => h.name == m) =
        pre.length + post.findIdx (fun h => h.name == m) := by
    intro m pre none_ post
    rw [List.findIdx_append, ite_eq_right]
    · omega
    · rw [List.findIdx_eq_length_of_false]
      · omega
      intro x member
      simpa using List.find?_eq_none.mp none_ x member
  have own : rank fns n args = done.length := by
    unfold rank
    rw [split, index n done (name ▸ fresh)]
    simp [List.findIdx_cons, named]
  have provides : Provides (find done) prog
      (assumeWhen (contracts fns) fun m b => rank fns m b < rank fns n args) := by
    intro m h earlierFound
    have full : find fns m = some h := by
      rw [split]
      unfold find at earlierFound ⊢
      rw [List.find?_append, earlierFound]
      rfl
    refine ⟨extends_ m h full, fun xs K fits post => ⟨signature h, by simp [contracts, full], ?_, fits, post⟩⟩
    rw [own]
    show fns.findIdx (fun k => k.name == m) < done.length
    have earlier : done.findIdx (fun k => k.name == m) < done.length :=
      List.findIdx_lt_length_of_exists
        ⟨h, List.mem_of_find?_eq_some earlierFound,
          List.find?_some (p := fun k : Fn => k.name == m) earlierFound⟩
    rw [split, List.findIdx_append, ite_eq_left earlier]
    exact earlier
  exact ⟨g, g.blocks.length, extends_ n g linked,
    walk_sound provides checked (entry_holds pre (init n args))⟩

theorem Ordered.discharges {fns : List Fn} (ok : Ordered fns) (init : String → List Word → Rt) :
    Discharges (find fns) init (contracts fns) (rank fns) :=
  ok.dischargesIn init (fun _ _ h => h)

/-- Every fitting invocation runs to a returned word on the machine, with each
call answered by the execution of the linked body. -/
def Returns (prog : String → Option Fn) (f : Fn) : Prop :=
  ∀ (init : String → List Word → Rt) (p : Platform) (resolve : Resolve) (c : CpuId)
    (args : List Word), Fits f.params args →
    ∃ depth blk, f.blocks.find? (fun b => b.label == "entry") = some blk ∧
      ∀ s : Effect.State p,
        (s.cpus c).control = .running ⟨f, blk, entryState f args (init f.name args)⟩ →
        ∃ x trace, x < 2 ^ f.ret.bits ∧
          Steps (Effect.machine p resolve (answer p prog (linked prog init depth)) c) s trace
            (setControl s c (.halted (.word x)))

theorem Ordered.returns {fns : List Fn} (ok : Ordered fns) :
    ∀ f ∈ fns, Returns (find fns) f := by
  intro f member init p resolve c args fits
  have linked_ : find fns f.name = some f := by
    obtain ⟨done, rest, split⟩ := List.append_of_mem member
    have new := ok done f rest split
    simp only [admits, Bool.and_eq_true, Option.isNone_iff_eq_none] at new
    unfold find at new ⊢
    rw [split, List.find?_append, new.1]
    simp
  obtain ⟨depth, v, ⟨x, word, small⟩, run⟩ :=
    (ok.discharges init).result (n := f.name) (c := signature f) (a := args)
      (by simp [contracts, linked_]) fits
  subst v
  cases depth with
  | zero => exact run.elim
  | succ depth =>
    obtain ⟨g, fuel, found, checked⟩ := run
    have same : g = f := Option.some.inj (found.symm.trans linked_)
    subst g
    obtain ⟨blk, entry, path⟩ :=
      Wp.machine (p := p) (resolve := resolve) (linked_exact depth) c checked
    refine ⟨depth, blk, entry, fun s pc => ?_⟩
    obtain ⟨_, v, trace, value, steps⟩ := path s pc
    subst v
    exact ⟨x, trace, small, steps⟩

/-- The selected functions need no contract premise. -/
theorem verified (fns : List Fn) : ∀ f ∈ select fns, Returns (find (select fns)) f :=
  (select_ordered fns).returns

end Klean.Llvm.Symbolic.Closed
