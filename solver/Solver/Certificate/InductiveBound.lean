import Solver.Certificate.LoopBound
import Solver.Llvm.LoopRefinement

/-! Indexed edge invariants for cyclic SSA step bounds. A rank is a
loop-carried unsigned word. Contracting recurrences use interval bands.
Linear recurrences carry the word through a region and prove a strict
drop at its latch, independently of the number of iterations. -/
namespace Solver.Certificate.InductiveBound
open Klean.Llvm Klean.Llvm.Effect Klean.Llvm.Reduced
open Solver.EndToEnd LoopBound

structure Row where
  cut : Cut
  limit : Nat
  yes : Nat
  no : Nat
  rank : Option (String × List Nat)

abbrev Table := Array Row

/-- Indices are hints only. Check both labels, the full projected
invariant and the available credit at the referenced row. -/
def edge (rows : Table) (n i : Nat) (p l : String) (e : Env) : Bool :=
  rows[i]?.any fun d =>
    d.cut.accepts p l e && d.limit ≤ n

def branches (go : Nat → String → Env → Bool) (d : Row)
    (e : Env) (g : Option Test) : Term → Bool
  | .ret _ | .unreachable => true
  | .br l => go d.yes l e
  | .cbr c y z =>
    let take (side : Bool) := go (if side then d.yes else d.no)
      (if side then y else z) (refineBranch e g c side)
    match constant e 1 c with
    | some x => take (maskU 1 x != 0)
    | none => take true && take false
  | _ => false

/-- A self edge goes back to the same incoming cut only after the
first iteration. Other predecessors must prove initiation via the table. -/
def visit (rows : Table) (d : Row) (b : Block) (n : Nat) (e : Env)
    (back : Env → Bool) : Bool :=
  let a := start {d.cut with regs := e}
  let go := fun i l out =>
    if d.cut.pred == b.label && l == d.cut.label then back out
    else edge rows (n - (b.body.length + 1)) i b.label l out
  decide (b.body.length < n) &&
    branches go d (b.body.foldl LoopBound.advance a).regs (lastTest a none b.body) b.term

def restrict (e : Env) (key : String) (lo hi : Nat) :=
  put e key (some (some ⟨lo, hi⟩))

/-- Descending split points. The smallest band must exclude every
self edge. Each larger band must re-enter below its lower endpoint. -/
def bands (rows : Table) (d : Row) (b : Block) (key : String) (lo : Nat) :
    List Nat → Nat → Nat → Bool
  | [], hi, n => visit rows d b n (restrict d.cut.regs key lo hi) (fun _ => false)
  | k :: ks, hi, n =>
    let lower := restrict d.cut.regs key lo (k-1)
    decide (lo < k ∧ k ≤ hi) &&
    visit rows d b n (restrict d.cut.regs key k hi) (fun e => subset e lower) &&
    bands rows d b key lo ks (k-1) (n - (b.body.length + 1))

/-- Increasing bands on an inferred incoming interval. Check one lower
endpoint at a time and pass the remaining interval to the back edge. -/
def ascending (rows : Table) (d : Row) (b : Block) (key : String) (hi : Nat) :
    Nat → Nat → Nat → Bool
  | 0, lo, n => visit rows d b n (restrict d.cut.regs key lo hi) (fun _ => false)
  | k+1, lo, n =>
    decide (lo < hi) &&
    visit rows d b n (restrict d.cut.regs key lo lo)
      (fun e => subset e (restrict d.cut.regs key (lo+1) hi)) &&
    ascending rows d b key hi k (lo+1) (n - (b.body.length + 1))

def checkRow (fn : Fn) (rows : Table) (d : Row) : Bool :=
  (fn.blocks.find? (·.label == d.cut.label)).any fun b =>
    match d.rank with
    | none => visit rows d b d.limit d.cut.regs (fun _ => false)
    | some (key, ks) =>
      match lookup d.cut.regs key with
      | some (some s) =>
        -- Zero is never a legal descending split.
        if ks.head? == some 0 then ascending rows d b key s.hi (ks[1]?.getD 0) s.lo d.limit
        else bands rows d b key s.lo ks s.hi d.limit
      | _ => false


/-- Split a long list of increasing bands without changing the cuts, credit,
or the continuation passed to each visit. -/
def segment (rows : Table) (d : Row) (b : Block) (key : String) (hi : Nat) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, lo, n =>
    decide (lo < hi) &&
    visit rows d b n (restrict d.cut.regs key lo lo)
      (fun e => subset e (restrict d.cut.regs key (lo+1) hi)) &&
    segment rows d b key hi k (lo+1) (n - (b.body.length + 1))

theorem joinSegments {rows : Table} {d : Row} {b : Block} {key : String} {hi lo n k j : Nat}
    (first : segment rows d b key hi k lo n = true)
    (rest : ascending rows d b key hi j (lo+k) (n - k * (b.body.length+1)) = true) :
    ascending rows d b key hi (k+j) lo n = true := by
  induction k generalizing lo n with
  | zero => simpa using rest
  | succ k ih =>
    rw [Nat.succ_add, ascending]
    rw [segment, Bool.and_eq_true] at first
    refine Bool.and_eq_true_iff.mpr ⟨first.1, ih first.2 ?_⟩
    rw [Nat.succ_mul] at rest
    rw [Nat.sub_sub, show lo+1+k = lo+k.succ by omega, Nat.add_comm (b.body.length + 1)]
    exact rest

theorem ascendingRow {fn : Fn} {rows : Table} {d : Row} {b : Block}
    {key : String} {lo hi k : Nat}
    (found : fn.blocks.find? (·.label == d.cut.label) = some b)
    (rank : d.rank = some (key, [0,k]))
    (span : lookup d.cut.regs key = some (some ⟨lo, hi⟩))
    (ok : ascending rows d b key hi k lo d.limit = true) :
    checkRow fn rows d = true := by
  simp only [checkRow, found, Option.any_some, rank, span]
  exact ok

variable {fn : Fn} {rows : Table} {d : Row} {b : Block} {r : Rt} {n : Nat}

def Covered (fn : Fn) (p l : String) (e : Env) (n : Nat) : Prop :=
  ∀ b, fn.blocks.find? (·.label == l) = some b →
    ∀ r, Holds r e → Within n (.running ⟨fn, b, r.arrive p⟩)

private theorem edge_sound {i : Nat} {p l : String} {e : Env}
    (ih : ∀ z ∈ rows, z.limit ≤ n → Covered fn z.cut.pred z.cut.label z.cut.regs z.limit)
    (ok : edge rows n i p l e = true) : Covered fn p l e n := by
  unfold edge at ok
  cases hit : rows[i]? with
  | none => simp [hit] at ok
  | some z =>
    simp only [hit, Option.any_some, Cut.accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨rfl, rfl⟩, sub⟩, le⟩ := ok
    intro blk found t holds
    exact (ih z (Array.mem_of_getElem? hit) le blk found t (subset_sound holds sub)).mono le

private theorem branches_sound {go : Nat → String → Env → Bool} {term : Term}
    {ty : Ty} {e : Env} {g : Option Test} {l : String}
    (ok : branches go d e g term = true) (h : Holds r e) (hg : Implies r g)
    (run : finish r ty term = some (.jump l)) :
    ∃ i out, go i l out = true ∧ Holds r out := by
  cases term <;> simp only [branches] at ok <;> try contradiction
  case ret => have := SSA.jump run; contradiction
  case br =>
    simp [finish] at run
    exact ⟨_, _, run ▸ ok, h⟩
  case cbr c y z =>
    simp [finish, Option.bind_eq_some_iff] at run
    obtain ⟨x, hx, rfl⟩ := run
    refine ⟨if x != 0 then d.yes else d.no, _, ?_, refine_sound h hg hx⟩
    cases known : constant e 1 c with
    | none =>
      rw [known] at ok
      by_cases eq : x = 0
      · simpa [eq] using (Bool.and_eq_true_iff.mp ok).2
      · simpa [eq, bne_iff_ne.mpr eq] using (Bool.and_eq_true_iff.mp ok).1
    | some u =>
      have same : maskU 1 u = x := by
        simpa [controlWord, evalVal, constant_sound h known, Scalar.concrete] using hx
      rw [known] at ok
      subst x
      by_cases eq : maskU 1 u = 0 <;> simpa [eq] using ok

private theorem visit_sound {e : Env} {back : Env → Bool}
    (found : fn.blocks.find? (·.label == d.cut.label) = some b)
    (ih : ∀ z ∈ rows, z.limit < n → Covered fn z.cut.pred z.cut.label z.cut.regs z.limit)
    (ok : visit rows d b n e back = true)
    (loop : ∀ out, back out = true →
      Covered fn d.cut.pred d.cut.label out (n - (b.body.length + 1))) :
    Covered fn d.cut.pred d.cut.label e n := by
  intro blk hit r holds
  have sameBlock := Option.some.inj (found.symm.trans hit)
  subst b
  obtain ⟨cost, branchesOK⟩ := Bool.and_eq_true_iff.mp ok
  have lt : blk.body.length < n := of_decide_eq_true cost
  let a := start { d.cut with regs := e }
  have valid : Valid (r.arrive d.cut.pred) a := ⟨holds, rfl, holds⟩
  let m := n - (blk.body.length + 1)
  suffices Within (m + blk.body.length + 1) (.running ⟨fn, blk, r.arrive d.cut.pred⟩) by
    simpa only [show m + blk.body.length + 1 = n by unfold m; omega] using this
  apply block_sound (g := none) valid trivial
  · intro t ht hg l run dst target
    obtain ⟨i, out, go, kept⟩ := branches_sound branchesOK ht hg run
    split at go
    · rename_i same
      obtain ⟨pred, label⟩ := Bool.and_eq_true_iff.mp same
      rw [← beq_iff_eq.mp pred]
      rw [beq_iff_eq.mp label] at target
      exact loop out go dst target t kept
    · exact edge_sound (fun z mem le => ih z mem (by omega)) go dst target t kept

private theorem restrict_sound {e : Env} {key : String} {x lo hi : Nat}
    (h : Holds r e) (get : r.get key = some (.word x)) (l : lo ≤ x) (u : x ≤ hi) :
    Holds r (restrict e key lo hi) := by
  intro m
  rw [restrict, lookup_put]
  split
  · subst m; exact ⟨x, get, l, u⟩
  · exact h m

/-- A covered back edge decreases the concrete linear rank, even
when its abstract source contains many different words. -/
theorem descent {e : Env} {key : String} {lo k x : Nat} (pos : 0 < k)
    (high : k ≤ x) (h : Holds r (restrict e key lo (k-1))) :
    ∃ y < x, r.get key = some (.word y) := by
  have v := h key
  rw [restrict, lookup_put, ite_eq_left rfl] at v
  obtain ⟨y, get, _, le⟩ := v
  exact ⟨y, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt le (Nat.sub_lt pos (by decide))) high, get⟩

private theorem bands_sound {key : String} {lo hi : Nat} {ks : List Nat} {x : Nat}
    (found : fn.blocks.find? (·.label == d.cut.label) = some b)
    (ih : ∀ z ∈ rows, z.limit < n → Covered fn z.cut.pred z.cut.label z.cut.regs z.limit)
    (ok : bands rows d b key lo ks hi n = true)
    (h : Holds r (restrict d.cut.regs key lo hi)) (get : r.get key = some (.word x)) :
    Within n (.running ⟨fn, b, r.arrive d.cut.pred⟩) := by
  induction x using Nat.strongRecOn generalizing r hi ks n with
  | ind x drop =>
    induction ks generalizing hi n with
    | nil => exact visit_sound found ih ok (by simp) b found r h
    | cons k ks lower =>
      simp only [bands, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨pos, _⟩, top⟩, bottom⟩ := ok
      have v := h key
      rw [restrict, lookup_put, ite_eq_left rfl] at v
      obtain ⟨y, hy, l, u⟩ := v
      cases Option.some.inj (get.symm.trans hy)
      have narrow {a b : Nat} (ha : a ≤ x) (hb : x ≤ b) :
          Holds r (restrict d.cut.regs key a b) := by
        intro m
        have v := h m
        rw [restrict, lookup_put] at v ⊢
        split <;> rename_i eq
        · subst m; exact ⟨x, get, ha, hb⟩
        · rwa [ite_eq_right eq] at v
      by_cases high : k ≤ x
      · refine visit_sound found ih top ?_ b found r (narrow high u)
        intro out sub target locate t ht
        have next := subset_sound ht sub
        obtain ⟨z, less, val⟩ := descent (by omega) high next
        cases Option.some.inj (locate.symm.trans found)
        exact drop z less (fun a mem lt => ih a mem (by omega)) bottom next val
      · have below := narrow l (Nat.le_sub_one_of_lt (Nat.lt_of_not_ge high))
        exact (lower (fun z mem lt => ih z mem (by omega)) bottom below).mono (Nat.sub_le ..)

private theorem ascending_sound {key : String} {lo hi k : Nat}
    (found : fn.blocks.find? (·.label == d.cut.label) = some b)
    (ih : ∀ z ∈ rows, z.limit < n → Covered fn z.cut.pred z.cut.label z.cut.regs z.limit)
    (ok : ascending rows d b key hi k lo n = true) :
    Covered fn d.cut.pred d.cut.label (restrict d.cut.regs key lo hi) n := by
  induction k generalizing lo n with
  | zero => exact visit_sound found ih ok (by simp)
  | succ k next =>
    simp only [ascending, Bool.and_eq_true] at ok
    obtain ⟨⟨_, step⟩, tail⟩ := ok
    have high := next (fun z mem lt => ih z mem (by omega)) tail
    intro dst locate r h
    have v := h key
    rw [restrict, lookup_put, ite_eq_left rfl] at v
    obtain ⟨x, get, lower, upper⟩ := v
    change lo ≤ x at lower
    have narrow {a b : Nat} (ha : a ≤ x) (hb : x ≤ b) :
        Holds r (restrict d.cut.regs key a b) := by
      intro m
      have value := h m
      rw [restrict, lookup_put] at value ⊢
      split <;> rename_i eq
      · subst m; exact ⟨x, get, ha, hb⟩
      · rwa [ite_eq_right eq] at value
    by_cases eq : x = lo
    · refine visit_sound found ih step ?_ dst locate r (narrow lower (Nat.le_of_eq eq))
      exact fun _ sub dst hit t ht => high dst hit t (subset_sound ht sub)
    exact (high dst locate r (narrow (Nat.lt_of_le_of_ne lower (Ne.symm eq)) upper)).mono (Nat.sub_le ..)

theorem rows_sound (all : rows.all (checkRow fn rows) = true) (mem : d ∈ rows) :
    Covered fn d.cut.pred d.cut.label d.cut.regs d.limit := by
  generalize eq : d.limit = budget
  induction budget using Nat.strongRecOn generalizing d with
  | ind budget ih =>
    subst budget
    have smaller (z : Row) (hz : z ∈ rows) (lt : z.limit < d.limit) :=
      ih z.limit lt hz rfl
    have ok : checkRow fn rows d = true := by
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
      exact Array.all_eq_true.mp all i hi
    unfold checkRow at ok
    cases found : fn.blocks.find? (·.label == d.cut.label) with
    | none => simp [found] at ok
    | some blk =>
      simp only [found, Option.any_some] at ok
      split at ok
      · exact visit_sound found smaller ok (by simp)
      · rename_i key ks _
        split at ok <;> try contradiction
        rename_i s hit
        intro dst locate r h
        have v := h key
        rw [hit] at v
        obtain ⟨x, get, l, u⟩ := v
        cases Option.some.inj (locate.symm.trans found)
        split at ok
        · exact ascending_sound found smaller ok blk found r (restrict_sound h get l u)
        · exact bands_sound found smaller ok (restrict_sound h get l u) get

/-- The step contract quantifies over *all* argument lists. Seed the
first parameter only when an empty list faults on the first instruction. -/
def strictFirst : Instr → Bool
  | .icmp _ _ (.reg _) _ | .binop _ _ _ (.reg _) _ | .trunc _ _ (.reg _) _ => true
  | _ => false

def seed (fn : Fn) (b : Block) : Env :=
  match fn.params, b.body with
  | (name, _) :: _, st :: _ => if strictFirst st.body then [(name, none)] else []
  | _, _ => []

/-- The rows and the entry budget, independent of how calls are treated. -/
def covers (fn : Fn) (rows : Table) (limit : Nat) : Bool :=
  rows.all (checkRow fn rows) && decide (0 < limit) &&
    (fn.blocks.find? (·.label == "entry")).any fun blk =>
      edge rows limit 0 "" "entry" (seed fn blk)

def check (fn : Fn) (rows : Table) (limit : Nat) : Bool :=
  Cutpoint.internalBody fn && covers fn rows limit

def checkReturning (fn : Fn) (rows : Table) (limit : Nat) : Bool :=
  LoopBound.returningBody fn && covers fn rows limit

private theorem empty_fault {st : Stmt} {rest : List Stmt} {label : String} {term : Term}
    (rt : Rt) (pos : 0 < n) (strict : strictFirst st.body = true) :
    Within n (.running ⟨fn, ⟨label, st :: rest, term⟩, entryState fn [] rt⟩) := by
  cases n with
  | zero => contradiction
  | succ n =>
    refine ⟨fun resolve => ?_, fun name a rest' t body _ _ => ?_⟩
    case refine_2 =>
      cases (List.cons.inj body).1
      cases strict
    unfold strictFirst at strict
    split at strict <;> try contradiction
    all_goals
      rename_i eq
      simp [next, eq, internal, applyInstr, evalScalar, entryState, Rt.get, fault]
      exact fun _ => stopped ..

private theorem covered {limit : Nat} (ok : covers fn rows limit = true) :
    ∃ b, fn.blocks.find? (·.label == "entry") = some b ∧
      ∀ args rt, Within limit (.running ⟨fn, b, entryState fn args rt⟩) := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨all, pos⟩, entry⟩ := ok
  cases found : fn.blocks.find? (·.label == "entry") with
  | none => simp [found] at entry
  | some blk =>
    simp only [found, Option.any_some] at entry
    refine ⟨blk, rfl, ?_⟩
    intro args rt
    have start := edge_sound (fn := fn) (fun _ mem _ => rows_sound all mem)
      entry blk found (entryState fn args rt)
    suffices Holds (entryState fn args rt) (seed fn blk) ∨
        Within limit (.running ⟨fn, blk, entryState fn args rt⟩) from this.elim start id
    unfold seed
    split
    · rename_i name ty ps st rest params body
      split
      · rename_i strict
        cases args with
        | nil =>
          right
          cases blk
          simp only at body
          subst_vars
          exact empty_fault rt pos strict
        | cons x xs =>
          left
          intro m
          by_cases eq : name = m
          · simp [lookup, entryState, params, Rt.get, eq, satisfies, fit]
          · simp [lookup, eq, satisfies]
      · exact .inl (fun _ => trivial)
    · exact .inl (fun _ => trivial)

theorem entryWithin {limit : Nat} (ok : check fn rows limit = true) :
    ∃ b, fn.blocks.find? (·.label == "entry") = some b ∧
      ∀ args rt, Within limit (.running ⟨fn, b, entryState fn args rt⟩) :=
  covered (Bool.and_eq_true_iff.mp ok).2

theorem verified {limit : Nat} (ok : check fn rows limit = true) :
    LoopBound.Verified fn limit := by
  obtain ⟨_, found, within⟩ := entryWithin ok
  exact verified_of_within (Bool.and_eq_true_iff.mp ok).1 found within

theorem verifiedReturning {limit : Nat} (ok : checkReturning fn rows limit = true) :
    LoopBound.VerifiedReturning fn limit := by
  obtain ⟨inside, rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, found, within⟩ := covered rest
  exact verifiedReturning_of_within inside found within

/-- A private refinement can discharge its existential block budget
using the very same table, without assuming that a fault returns. -/
theorem defined_iff {limit : Nat} (ok : check fn rows limit = true)
    (args : List Word) (rt : Rt) :
    Loop.Defined fn "entry" (entryState fn args rt) ↔
      ∃ frame v, runLocalFrame fn limit (entryState fn args rt) = some (frame, v) := by
  obtain ⟨_, found, within⟩ := entryWithin ok
  constructor
  · rintro ⟨_, frame, v, run, _⟩
    exact ⟨frame, v, (within args rt).replay found run⟩
  · rintro ⟨_, _, run⟩
    exact Loop.Defined.of_run run

namespace Linear

/-- A countdown can have zero as its lower bound before the guard.
A positive minimum, when present, is a fact carried across edges. -/
inductive Direction where
  | up
  | signed (up : Bool)
  | distance (stop : String)
  | signedLive (up : Bool)
  | live  -- increasing and known concrete on this edge
  | down (minimum : Nat)
  deriving DecidableEq

-- Existing certificates use 0 for an increment and positive strides for countdowns.
instance (n : Nat) : OfNat Direction n where
  ofNat := if n = 0 then .up else .down n

def Direction.minimum : Direction → Nat
  | .up | .live | .signedLive _ | .signed _ | .distance _ => 0
  | .down k => k

def Direction.rising : Direction → Bool
  | .up | .live | .signedLive _ | .signed _ | .distance _ => true
  | .down _ => false

inductive Bias where
  | plain
  | signed (up : Bool)
  | distance (stop : String)
  deriving DecidableEq

def Direction.bias : Direction → Bias
  | .signed positive | .signedLive positive => .signed positive
  | .distance stop => .distance stop
  | _ => .plain

structure Axis where
  scale : Nat
  key : String
  bits : Nat
  dir : Direction
  update : Nat
  deriving DecidableEq

structure Point where
  pred : String
  label : String
  base : Nat
  scale : Nat
  key : String
  bits : Nat
  dir : Direction
  update : Nat
  yes : Nat
  no : Nat
  outer : List Axis

abbrev Plan := Array Point

variable {r t u : Rt} {xs : List Stmt} {src dst p : String} {d z : Point}

def Point.value (d : Point) (r : Rt) : Nat :=
  match r.get d.key with
  | some (.word x) => maskU d.bits x
  | _ => if d.dir.rising then 2^d.bits else 0

def Point.rank (d : Point) (r : Rt) :=
  if d.dir.rising then 2^d.bits - d.value r else d.value r

/-- A defined nsw sum is the mathematical sum of the signed operands.
Use a biased signed rank, reserving zero for a poisoned result. -/
def signedRank (w : Nat) (up : Bool) (v : Option Scalar) : Nat :=
  match v with
  | some (.word x) =>
    let a := signedOf w (maskU w x)
    let h := (2 : Int)^(w-1)
    min (2^w) (if up then h - a else h + a + 1).toNat
  | _ => 0

def distanceRank (w : Nat) (a b : Option Scalar) :=
  match a, b with
  | some (.word x), some (.word y) =>
    let i := maskU w x
    let j := maskU w y
    min (2^w) (if i < j then j - i else 2^w - i + j)
  | _, _ => 0

def Point.weight (d : Point) (r : Rt) :=
  match d.dir.bias with
  | .signed up => signedRank d.bits up (r.get d.key)
  | .distance stop => distanceRank d.bits (r.get d.key) (r.get stop)
  | .plain => d.rank r

def Point.credit (d : Point) (r : Rt) := d.base + d.scale * d.weight r

def Point.peak (d : Point) := d.base + d.scale * 2^d.bits

theorem peak (d : Point) (r : Rt) : d.credit r ≤ d.peak := by
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  unfold Point.weight
  split
  · unfold signedRank
    split
    · exact Nat.min_le_left ..
    · exact Nat.zero_le _
  · unfold distanceRank
    split
    · exact Nat.min_le_left ..
    · exact Nat.zero_le _
  unfold Point.rank
  split
  · exact Nat.sub_le ..
  · unfold Point.value
    split
    · exact Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
    · split <;> simp

theorem atStep {i : Nat} {st : Stmt} (run : Run r xs t) (hit : xs[i]? = some st) :
    ∃ a b, Run r (xs.take i) a ∧ Transfer st a b ∧ Run b (xs.drop (i+1)) t := by
  induction run generalizing i with
  | nil => simp at hit
  | cons step rest ih =>
    cases i with
    | zero =>
      simp at hit
      subst st
      exact ⟨_, _, .nil _, step, rest⟩
    | succ i =>
      obtain ⟨_, _, pre, mid, post⟩ := ih (by simpa using hit : _[i]? = some st)
      exact ⟨_, _, .cons step pre, mid, post⟩

def kept (key : String) (xs : List Stmt) := xs.all (·.result != some key)

theorem kept_sound (run : Run r xs t) (ok : kept dst xs = true) :
    t.get dst = r.get dst := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    simp only [kept, List.all_cons, Bool.and_eq_true, bne_iff_ne] at ok
    exact (ih ok.2).trans (step.frame _ ok.1)

/-- Only a leading parallel phi group can rename the incoming word. -/
def renamePhi (p src dst : String) : List Stmt → Bool
  | [] => false
  | st :: rest =>
    match st.body with
    | .phi _ inc =>
      if st.result == some dst then
        (inc.find? (·.2 == p)).any (fun v => match v.1 with | .reg n => n == src | _ => false) && kept dst rest
      else renamePhi p src dst rest
    | _ => false

theorem rename_sound (run : Run r xs t) (hp : r.pred = p)
    (ok : renamePhi p src dst xs = true) : t.get dst = r.phiSource.get src := by
  induction run with
  | nil => contradiction
  | @cons r a t st rest step tail ih =>
    simp only [renamePhi] at ok
    split at ok <;> try contradiction
    rename_i ty inc body
    have exec := step.scalar (by rw [body]; rfl)
    rw [body] at exec
    have same := phi_preserves_source exec
    split at ok
    · rename_i result
      rw [beq_iff_eq.mp result] at exec
      obtain ⟨hit, keep⟩ := Bool.and_eq_true_iff.mp ok
      rw [kept_sound tail keep]
      simp [applyInstr, hp, Option.bind_eq_some_iff] at exec
      obtain ⟨v, find, x, read, rfl⟩ := exec
      obtain ⟨_, find⟩ := find
      simp [find] at hit
      split at hit <;> try contradiction
      simp only [beq_iff_eq] at hit
      subst_vars
      simp only [evalScalar] at read
      rw [read]
      exact Loop.get_set_self ..
    · have pred : a.pred = r.pred := by
        have h := congrArg Rt.pred same
        exact h
      exact (ih (pred.trans hp) ok).trans (by rw [same])

def copies (p src dst : String) (xs : List Stmt) :=
  (src == dst && kept dst xs) || renamePhi p src dst xs

theorem copies_sound (run : Run (r.arrive p) xs t)
    (ok : copies p src dst xs = true) : t.get dst = r.get src := by
  simp only [copies, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with ⟨rfl, h⟩ | h
  · exact kept_sound (r := r.arrive p) run h
  · exact rename_sound run rfl h


/-- A branch consuming a comparison forces both operands to be concrete.
For a countdown it also has to re-establish the stride lower bound. -/
def lower (w k : Nat) (side : Bool) (pred : IcmpPred) (rhs : Val) : Bool :=
  k == 0 || match rhs with
  | .int _ c =>
    let v := maskU w (mask w c)
    match pred with
    | .eq => !side && v == 0 && k == 1
    | .ne => side && v == 0 && k == 1
    | .ugt => side && decide (k ≤ v + 1)
    | .uge => side && decide (k ≤ v)
    | .ult => !side && decide (k ≤ v)
    | .ule => !side && decide (k ≤ v + 1)
    | .sgt => side && decide ((k : Int) ≤ signedOf w v + 1)
    | .sge => side && decide ((k : Int) ≤ signedOf w v)
    | .slt => !side && decide ((k : Int) ≤ signedOf w v)
    | .sle => !side && decide ((k : Int) ≤ signedOf w v + 1)
  | _ => false

theorem lower_sound {w k x y : Nat} {side : Bool} {q : IcmpPred} {rhs : Val}
    (ok : lower w k side q rhs = true) (read : evalScalar r w rhs = some (.word y))
    (cmp : compareInt q w x y = side) : k ≤ maskU w x := by
  unfold lower at ok
  rcases Bool.or_eq_true_iff.mp ok with zero | ok
  · simp [beq_iff_eq.mp zero]
  split at ok <;> try contradiction
  simp [evalScalar] at read
  subst y
  have le : signedOf w (maskU w x) ≤ (maskU w x : Int) := by
    unfold signedOf
    have h : (0 : Int) ≤ 2^w := Int.pow_nonneg (by decide)
    split <;> omega
  cases q <;> cases side <;>
    simp [compareInt, bne_iff_ne] at ok cmp <;> simp only [Word] at * <;> omega

abbrev Signal := Option (Val × Bool)
-- A branch observes a whole word. A bitwise i1 operand only
-- constrains the low bit. Both agree on an icmp result.
def Seen (r : Rt) : Signal → Prop
  | none => True
  | some (c, side) => ∃ x, evalVal r 1 c = some x ∧ ((x != 0) = side ∨ (x % 2 != 0) = side)

/-- A strict upper guard on the old offset leaves room for a stride.
For an unknown end only the unit stride follows from unsigned order. -/
def room (w stride : Nat) (side : Bool) (q : IcmpPred) (rhs : Val) : Bool :=
  stride == 0 || ((match q with | .ult => side | .uge => !side | _ => false) &&
    (stride == 1 || match rhs with
      | .int _ c => decide (maskU w (mask w c) + stride ≤ 2^w)
      | _ => false))

private theorem room_sound {w k x y : Nat} {side : Bool} {q : IcmpPred} {rhs : Val}
    (ok : room w k side q rhs = true) (read : evalScalar r w rhs = some (.word y))
    (cmp : compareInt q w x y = side) : maskU w x + k < 2^w := by
  have hx := Nat.mod_lt x (Nat.two_pow_pos w)
  have hy := Nat.mod_lt y (Nat.two_pow_pos w)
  simp only [room, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with rfl | ⟨guard, step⟩
  · exact hx
  have lt : maskU w x < maskU w y := by
    cases q <;> cases side <;> simp [compareInt] at guard cmp <;> first | assumption | contradiction | omega
  rcases step with rfl | step
  · exact Nat.lt_of_le_of_lt lt hy
  split at step <;> try contradiction
  simp [evalScalar] at read
  subst y
  simp only [decide_eq_true_eq, Word] at step lt ⊢
  omega

def window (stride : Nat) (z : Point) (xs : List Stmt) (s : Signal) : Bool :=
  match xs[xs.length - 1]?, s with
  | some ⟨some flag, .icmp q (.int w) (.reg key) rhs⟩, some (.reg c, side) =>
    flag == c && key == z.key && flag != key && width w == z.bits &&
      lower z.bits z.dir.minimum side q rhs && room z.bits stride side q rhs
  | _, _ => false

theorem window_sound {stride : Nat} {s : Signal} (run : Run r xs t) (seen : Seen t s)
    (ok : window stride z xs s = true) :
    (∃ x, t.get z.key = some (.word x)) ∧ z.dir.minimum ≤ z.value t ∧ z.value t + stride < 2^z.bits := by
  unfold window at ok
  split at ok <;> try contradiction
  rename_i flag q w key rhs c side hit
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨rfl, keyEq⟩, ne⟩, bits⟩, low⟩, space⟩ := ok
  subst key
  obtain ⟨a, b, _, mid, tail⟩ := atStep run hit
  rw [List.drop_eq_nil_of_le (by omega)] at tail
  cases tail
  have exec := mid.scalar rfl
  obtain ⟨v, eval, same⟩ := seen
  change applyInstr a (some flag) (.icmp q (.int w) (.reg z.key) rhs) = some t at exec
  have size : (if (IcmpType.int w == 0) then 32 else (IcmpType.int w).bits) = width w := rfl
  simp only [applyInstr, size, Option.bind_eq_bind, Option.bind_eq_some_iff, evalScalar] at exec
  obtain ⟨x, read, y, arg, result⟩ := exec
  cases x <;> cases y <;> simp at result <;> subst t <;>
    simp [evalVal, evalScalar, Rt.bindResult, Loop.get_set_self, Scalar.concrete] at eval
  rename_i x y
  have get := mid.frame z.key (by simpa using ne)
  rw [read] at get
  refine ⟨⟨x, get⟩, ?_⟩
  simp only [Point.value, get, ← bits]
  rw [← bits] at low space
  subst v
  have flagValue (b : Bool) : ((if b then 1 else 0 : Nat) != 0) = b := by cases b <;> rfl
  have bitValue (b : Bool) : ((if b then 1 else 0 : Nat) % 2 != 0) = b := by cases b <;> rfl
  simp only [flagValue, bitValue, or_self] at same
  have cmp : compareInt q (width w) x y = side := by simpa [width] using same
  exact ⟨lower_sound low arg cmp, room_sound space arg cmp⟩

/-- Pull a branch fact back through a short-circuit select. An unchanged
selector also permits an intervening instruction after the comparison. -/
def previous (st : Stmt) (s : Signal) : Signal :=
  match st, s with
  | ⟨some dst, .select _ (.i 1) (.reg k) (.int _ 0)⟩, some (.reg c, true) =>
    if dst == c then some (.reg k, true) else s
  | ⟨some dst, .select _ (.i 1) (.int _ 1) (.reg k)⟩, some (.reg c, false) =>
    if dst == c then some (.reg k, false) else s
  | _, some (.reg c, _) => if st.result != some c then s else none
  | _, _ => none

theorem previous_sound {st : Stmt} {s : Signal}
    (step : Transfer st r t) (seen : Seen t s) : Seen r (previous st s) := by
  have keep {c : String} {side : Bool} (h : st.result ≠ some c)
      (hs : Seen t (some (.reg c, side))) : Seen r (some (.reg c, side)) := by
    simpa only [Seen, evalVal, evalScalar, step.frame c h] using hs
  unfold previous
  split
  case _ dst cond k lit c | _ dst cond lit k c =>
    split
    · rename_i eq
      have := beq_iff_eq.mp eq
      subst c
      have exec := step.scalar rfl
      obtain ⟨v, hv, nz⟩ := seen
      simp [applyInstr, Option.bind_eq_some_iff, evalScalar] at exec
      obtain ⟨a, _, out⟩ := exec
      cases a with
      | poison =>
        simp [Option.bind_eq_some_iff] at out
        obtain ⟨_, _, rfl⟩ := out
        simp [evalVal, evalScalar, Rt.bindResult, Loop.get_set_self, Scalar.concrete] at hv
      | word val =>
        cases h : r.get k
        · simp [h] at out
          obtain ⟨_, rfl⟩ := out
          simp [evalVal, evalScalar, Rt.bindResult, Loop.get_set_self, Scalar.concrete] at hv
          subst v
          exact absurd nz (by decide)
        rename_i q
        cases q <;> by_cases test : maskU 1 val = 0 <;> simp [h, test] at out <;> subst t <;>
          simp [evalVal, evalScalar, Rt.bindResult, Loop.get_set_self, Scalar.concrete] at hv <;> subst v
        all_goals solve
          | exact absurd nz (by decide)
          | exact ⟨_, by simp [evalVal, evalScalar, h, Scalar.concrete], nz⟩
    · exact keep (by simpa using (show ¬ (dst == c) = true by assumption)) seen
  · split
    · exact keep (bne_iff_ne.mp (by assumption)) seen
    · trivial
  · trivial

/-- A true conjunction or a false disjunction forces both i1 operands.
The observed low bit suffices because comparison results are canonical. -/
def forced (st : Stmt) (s : Signal) : List Signal :=
  match st, s with
  | ⟨some dst, .binop op _ 1 a b⟩, some (.reg c, side) =>
    if dst == c && (op == .and && side || op == .or && !side)
    then [some (a, side), some (b, side)] else [previous st s]
  | ⟨some dst, .select cond (.i 1) _ (.int _ 0)⟩, some (.reg c, true) =>
    if dst == c then [some (cond, true), previous st s] else [previous st s]
  | ⟨some dst, .select cond (.i 1) (.int _ 1) _⟩, some (.reg c, false) =>
    if dst == c then [some (cond, false), previous st s] else [previous st s]
  | _, _ => [previous st s]

private theorem forced_words {x y v : Word} {fl : Flags} {side : Bool}
    (h : evalBinary (if side then .and else .or) fl 1 (.word x) (.word y) = some (.word v))
    (test : (v != 0) = side ∨ (v % 2 != 0) = side) :
    (x % 2 != 0) = side ∧ (y % 2 != 0) = side := by
  cases side
  · simp only [evalBinary, deferred, evalBinop, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> simp only [Option.map, Option.getD, Option.some.injEq] at h
    · contradiction
    have hv := BitVec.isLt (BitVec.ofNat 1 x ||| BitVec.ofNat 1 y)
    simp [BitVec.toNat_or] at h hv
    have a : x % 2 ≤ x % 2 ||| y % 2 := Nat.left_le_or
    have b : y % 2 ≤ x % 2 ||| y % 2 := Nat.right_le_or
    simp only [bne_eq_false_iff_eq, Word] at *
    omega
  · simp [evalBinary, deferred, evalBinop, BitVec.toNat_and] at h
    have a : x % 2 &&& y % 2 ≤ x % 2 := Nat.and_le_left
    have b : x % 2 &&& y % 2 ≤ y % 2 := Nat.and_le_right
    simp only [bne_iff_ne, Word] at *
    omega

theorem forced_sound {st : Stmt} {s q : Signal}
    (step : Transfer st r t) (seen : Seen t s) (mem : q ∈ forced st s) : Seen r q := by
  unfold forced at mem
  split at mem
  · rename_i dst op fl a b c side
    split at mem
    · rename_i eq
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl, h⟩ := eq
      have heq : op = if side then .and else .or := by
        cases side <;> cases op <;> first | rfl | contradiction
      subst op
      obtain ⟨v, read, test⟩ := seen
      have exec := step.scalar rfl
      simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at exec
      obtain ⟨x, hx, y, hy, out, bin, rfl⟩ := exec
      cases out <;> simp [evalVal, evalScalar, Rt.bindResult, Loop.get_set_self, Scalar.concrete] at read
      subst v
      cases x <;> cases y <;> try (solve | cases side <;> simp [evalBinary, deferred] at bin)
      simp at hx hy
      have both := forced_words (side := side) bin test
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, by simp [evalVal, hx, Scalar.concrete], Or.inr both.1⟩
      · exact ⟨_, by simp [evalVal, hy, Scalar.concrete], Or.inr both.2⟩
    · simp at mem
      exact mem.symm ▸ previous_sound step seen
  case _ dst cond a lit c | _ dst cond lit a c =>
    split at mem
    · rename_i eq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      case inr => exact previous_sound step seen
      obtain ⟨v, read, test⟩ := seen
      obtain rfl := beq_iff_eq.mp eq
      have exec := step.scalar rfl
      simp [applyInstr, Option.bind_eq_some_iff] at exec
      obtain ⟨x, hx, out⟩ := exec
      cases x with
      | poison =>
        simp [Option.bind_eq_some_iff] at out
        obtain ⟨_, _, rfl⟩ := out
        simp [evalVal, evalScalar, Rt.bindResult, Loop.get_set_self, Scalar.concrete] at read
      | word x =>
        refine ⟨x, by simp [evalVal, hx, Scalar.concrete], Or.inr ?_⟩
        have bit : maskU 1 x = x % 2 := rfl
        rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;>
          cases ha : evalScalar r (Ty.i 1).bits a <;> try rename_i y
        all_goals try cases y
        all_goals rw [ha] at out; simp [bit, h, evalScalar] at out; subst t; simp [evalVal, evalScalar, Rt.bindResult, Loop.get_set_self,
          Scalar.concrete] at read; subst v; exact absurd test (by decide)
    · simp at mem
      exact mem.symm ▸ previous_sound step seen
  · simp at mem
    exact mem.symm ▸ previous_sound step seen

/-- Walk back across the actual suffix, stopping at a redefinition.
The recursion index is the number of instructions still in the block. -/
private def traceGuard (z : Point) : Nat → List Stmt → Signal → Bool
  | 0, _, _ => false
  | _+1, _, none => false
  | n+1, xs, some c =>
    window 0 z xs (some c) || (xs[n]?).any fun st =>
      st.result != some z.key && (forced st (some c)).any (traceGuard z n (xs.take n))

/-- Backward concrete-word demands from the branch and actual addresses.
No fact is assumed about a load's payload. -/
def registers : Val → List String
  | .reg k => [k]
  | _ => []

def strictInputs : Instr → List String
  | .gep _ base steps => registers base ++ steps.flatMap (fun step => registers step.value)
  | .binop _ _ _ a b | .icmp _ _ a b => registers a ++ registers b
  | .trunc _ _ v _ | .zext _ _ v _ | .sext _ _ v | .ptrtoint _ v | .select v .. => registers v
  | _ => []

def addressInputs : Instr → List String
  | .load _ ptr _ | .store _ ptr _ _ => registers ptr
  | _ => []

def needs (s : Signal) : List Stmt → List String
  | [] => match s with | some (v, _) => registers v | none => []
  | st :: rest =>
    let live := needs s rest
    let args := if st.result.any (live.contains ·) then strictInputs st.body else []
    addressInputs st.body ++ args ++ live.filter (fun k => st.result != some k)

def Concrete (r : Rt) (k : String) := ∃ x, r.get k = some (.word x)

private theorem read_reg {v : Val} {w x : Nat} (ok : evalScalar r w v = some (.word x))
    (mem : src ∈ registers v) : Concrete r src := by
  cases v <;> simp [registers] at mem
  subst src
  exact ⟨_, ok⟩

private theorem val_reg {v : Val} {w x : Nat} (ok : evalVal r w v = some x)
    (mem : src ∈ registers v) : Concrete r src := by
  simp only [evalVal, Option.bind_eq_some_iff] at ok
  obtain ⟨a, eq, val⟩ := ok
  cases a <;> try contradiction
  exact read_reg eq mem

private theorem indices {steps : List GepStep} {vs : List Scalar}
    (eval : steps.mapM (fun step => evalScalar r step.ty.bits step.value) = some vs)
    (good : vs.contains .poison ≠ true)
    (mem : src ∈ steps.flatMap (fun step => registers step.value)) : Concrete r src := by
  induction steps generalizing vs with
  | nil => contradiction
  | cons step rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at eval
    obtain ⟨v, read, tail, run, rfl⟩ := eval
    simp only [List.flatMap_cons, List.mem_append] at mem
    cases v with
    | poison => exact (good rfl).elim
    | word _ => exact mem.elim (read_reg read) (ih run good)

private theorem operands {i : Instr} {v : Word}
    (run : applyInstr r (some dst) i = some t) (out : t.get dst = some (.word v))
    (mem : src ∈ strictInputs i) : Concrete r src := by
  unfold strictInputs at mem
  split at mem <;> try contradiction
  · simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨a, ha, vs, hv, step⟩ := run
    split at step
    · cases Option.some.inj step
      simp [Rt.bindResult, Loop.get_set_self] at out
    rename_i good
    cases a with
    | poison => exact (good rfl).elim
    | word _ => exact (List.mem_append.mp mem).elim (read_reg ha) (indices hv good)
  · rename_i op fl w a b
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at run
    obtain ⟨x, hx, y, hy, res, eq, rfl⟩ := run
    simp only [Rt.bindResult, Loop.get_set_self, Option.some.injEq] at out
    subst res
    cases x <;> cases y
    · exact (List.mem_append.mp mem).elim (read_reg hx) (read_reg hy)
    all_goals cases op <;> simp [evalBinary, deferred] at eq <;> split at eq <;> contradiction
  · simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨x, hx, y, hy, eq⟩ := run
    cases x <;> cases y
    · exact (List.mem_append.mp mem).elim (read_reg hx) (read_reg hy)
    all_goals cases Option.some.inj eq; simp [Rt.bindResult, Loop.get_set_self] at out
  · simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at run
    obtain ⟨x, hx, rfl⟩ := run
    cases x
    · exact read_reg hx mem
    simp [Rt.bindResult, Loop.get_set_self, evalTrunc] at out
  · simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at run
    obtain ⟨x, hx, rfl⟩ := run
    cases x
    · exact read_reg hx mem
    simp [Rt.bindResult, Loop.get_set_self, evalZext, Scalar.map] at out
  · simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at run
    obtain ⟨x, hx, rfl⟩ := run
    cases x
    · exact read_reg hx mem
    simp [Rt.bindResult, Loop.get_set_self, Scalar.map] at out
  · simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at run
    obtain ⟨x, hx, y, cast, rfl⟩ := run
    cases x
    · exact read_reg hx mem
    cases Option.some.inj cast
    simp [Rt.bindResult, Loop.get_set_self] at out
  · simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨x, hx, eq⟩ := run
    cases x
    · exact read_reg hx mem
    simp [Option.bind_eq_some_iff] at eq
    obtain ⟨_, _, _, _, rfl⟩ := eq
    simp [Rt.bindResult, Loop.get_set_self] at out

theorem needs_sound {s : Signal} (run : Run r xs t) (seen : Seen t s)
    (mem : src ∈ needs s xs) : Concrete r src := by
  induction run generalizing src with
  | nil =>
    cases s with
    | none => contradiction
    | some c => exact val_reg seen.choose_spec.1 mem
  | @cons r a t st rest move _ ih =>
    simp only [needs, List.mem_append, List.mem_filter, bne_iff_ne] at mem
    rcases mem with (addr | args) | ⟨later, ne⟩
    · have h := move.address
      unfold addressInputs at addr
      split at addr <;> try contradiction
      all_goals rw [show st.body = _ by assumption] at h; exact val_reg h.choose_spec addr
    · split at args <;> try contradiction
      rename_i yes
      simp only [Option.any_eq_true, List.contains_iff_mem] at yes
      obtain ⟨k, name, live⟩ := yes
      obtain ⟨x, get⟩ := ih seen live
      have inside : internal r st.body = true := by
        unfold strictInputs at args
        split at args <;> try contradiction
        all_goals rw [show st.body = _ by assumption]; rfl
      have exec := move.scalar inside
      rw [name] at exec
      exact operands exec get args
    · obtain ⟨x, get⟩ := ih seen later
      exact ⟨x, (move.frame src ne).symm.trans get⟩

def demanded (key : String) (s : Signal) : List Stmt → Bool
  | [] => false
  | st :: rest => (st.result == some key && kept key rest && (needs s rest).contains key) ||
      demanded key s rest

theorem demanded_sound {s : Signal} (run : Run r xs t) (seen : Seen t s)
    (ok : demanded src s xs = true) : Concrete t src := by
  induction run with
  | nil => contradiction
  | cons _ rest ih =>
    simp only [demanded, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at ok
    rcases ok with ⟨⟨_, keep⟩, use⟩ | tail
    · obtain ⟨v, get⟩ := needs_sound rest seen use
      exact ⟨v, (kept_sound rest keep).trans get⟩
    exact ih seen tail

/-- Only register signals survive an earlier instruction, so comparing
register names suffices to share repeated demands. -/
def same (c : Val × Bool) : Signal → Bool
  | some (.reg k, side) =>
    match c with
    | (.reg k', side') => k' == k && side' == side
    | _ => false
  | _ => false

private theorem same_sound {c : Val × Bool} {s : Signal} (ok : same c s = true) : s = some c := by
  unfold same at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  simp [ok.1, ok.2]

/-- The live signals demanded at one prefix, with registers listed once. -/
def unique : List Signal → List Signal
  | [] => []
  | none :: rest => unique rest
  | some c :: rest =>
    let tail := unique rest
    if tail.any (same c) then tail else some c :: tail

private theorem unique_any (p : Signal → Bool) (dead : p none = false) (signals : List Signal) :
    (unique signals).any p = signals.any p := by
  induction signals with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | none => simp [unique, dead, ih]
    | some c =>
      simp only [unique, List.any_cons]
      split
      · rename_i found
        obtain ⟨q, mem, eq⟩ := List.any_eq_true.mp found
        cases same_sound eq
        cases hit : p (some c)
        · simpa using ih
        · simpa using List.any_eq_true.mpr ⟨_, mem, hit⟩
      · simp [ih]

/-- Evaluate `traceGuard` for all demanded signals together. Every operand
moves to the same shorter prefix, so a signal shared by several paths is
expanded once. The block is reversed to avoid rescanning its prefix. -/
def walk (z : Point) : List Stmt → List Signal → Bool
  | [], _ => false
  | st :: before, signals =>
    signals.any (window 0 z [st]) || (!signals.isEmpty && st.result != some z.key &&
      walk z before (unique (signals.flatMap (forced st))))

private theorem walk_any (z : Point) (rs : List Stmt) (signals : List Signal) :
    walk z rs signals = signals.any (traceGuard z rs.length rs.reverse) := by
  induction rs generalizing signals with
  | nil => simp [walk, traceGuard]
  | cons st before ih =>
    have step : traceGuard z (st :: before).length (st :: before).reverse = fun s =>
        window 0 z [st] s || (st.result != some z.key &&
          (forced st s).any (traceGuard z before.length before.reverse)) := by
      funext s
      have dead : traceGuard z before.length before.reverse none = false := by
        cases before <;> simp [traceGuard]
      cases s with
      | none => simp [traceGuard, window, forced, previous, dead]
      | some c =>
        have last : window 0 z (before.reverse ++ [st]) (some c) = window 0 z [st] (some c) := by
          simp [window]
        simp [traceGuard, last]
    have dead : traceGuard z before.length before.reverse none = false := by
      cases before <;> simp [traceGuard]
    rw [step, walk, ih, unique_any _ dead, List.any_flatMap]
    have either (w g : Signal → Bool) (l : List Signal) :
        (l.any w || l.any g) = l.any (fun s => w s || g s) := by
      induction l with
      | nil => rfl
      | cons s rest more => simp [← more, Bool.or_assoc, Bool.or_left_comm]
    have live (g : Signal → Bool) (l : List Signal) : (!l.isEmpty && l.any g) = l.any g := by
      cases l <;> rfl
    cases st.result != some z.key
    · simp
    · simp only [Bool.and_true, Bool.true_and, live, either]

/-- The shared walk accepts exactly the guards found by the path search. -/
theorem walk_trace (z : Point) (xs : List Stmt) (s : Signal) :
    walk z xs.reverse [s] = traceGuard z xs.length xs s := by
  simp [walk_any]

def guarded (z : Point) (xs : List Stmt) (s : Signal) :=
  walk z xs.reverse [s] || (z.dir.minimum == 0 &&
    (demanded z.key s xs || (kept z.key xs && (needs s xs).contains z.key)))

theorem guarded_sound {s : Signal} (run : Run r xs t) (seen : Seen t s)
    (ok : guarded z xs s = true) :
    (∃ x, t.get z.key = some (.word x)) ∧ z.dir.minimum ≤ z.value t := by
  unfold guarded at ok
  rw [walk_trace, Bool.or_eq_true] at ok
  rcases ok with ok | demand
  case inr =>
    obtain ⟨zero, need⟩ := Bool.and_eq_true_iff.mp demand
    refine ⟨?_, by simp [beq_iff_eq.mp zero]⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true] at need
    rcases need with found | ⟨stable, use⟩
    · exact demanded_sound run seen found
    obtain ⟨v, get⟩ := needs_sound run seen (List.contains_iff_mem.mp use)
    exact ⟨v, (kept_sound run stable).trans get⟩
  generalize len : xs.length = n at ok
  induction n generalizing xs s t with
  | zero => contradiction
  | succ n ih =>
    cases s with
    | none => contradiction
    | some c =>
      rw [traceGuard] at ok
      rcases Bool.or_eq_true_iff.mp ok with h | h
      · have good := window_sound run seen h
        exact ⟨good.1, good.2.1⟩
      cases hit : xs[n]? with
      | none => simp [hit] at h
      | some st =>
        simp only [hit, Option.any_some, Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at h
        obtain ⟨ne, q, mem, pass⟩ := h
        obtain ⟨a, b, pre, step, post⟩ := atStep run hit
        rw [List.drop_eq_nil_of_le (by omega)] at post
        cases post
        have good := ih pre (forced_sound step seen mem) (by simp [len]) pass
        simpa only [Point.value, step.frame z.key ne] using good

def progress (op : BinOp) (fl : Flags) (w k y : Nat) : Bool :=
  let v := maskU w y
  match op with
  | .add => if k == 0 then fl.nuw && decide (0 < v)
            else decide (2^w ≤ k + v)
  | .sub => decide (0 < v ∧ v ≤ k)
  | .lshr => decide (0 < k ∧ 0 < v)
  | .udiv => decide (0 < k ∧ 1 < v)
  | _ => false

/-- A defined increment cannot wrap under nuw. For a decrement, the
incoming guard covers the stride, including a negative addend. -/
theorem progress_sound {op : BinOp} {fl : Flags} {w k x y v : Nat}
    (ok : progress op fl w k y = true) (bound : k ≤ maskU w x)
    (run : evalBinary op fl w (.word x) (.word y) = some (.word v)) :
    if k = 0 then 2^w - maskU w v < 2^w - maskU w x else maskU w v < maskU w x := by
  have hx := Nat.mod_lt x (Nat.two_pow_pos w)
  have hy := Nat.mod_lt y (Nat.two_pow_pos w)
  simp only [maskU, Word] at bound ⊢
  cases op <;> simp only [progress, maskU] at ok <;> try contradiction
  · simp only [evalBinary, deferred, evalBinop, BitVec.toNat_ofNat, maskU] at run
    split at run
    · simp at run
    rename_i fits
    split at run <;> simp at run
    subst v
    simp only [Word] at *
    rw [Nat.mod_mod]
    rw [Nat.add_mod]
    split at ok
    · rename_i hz
      simp at hz ok
      simp [ok.1] at fits
      rw [Nat.mod_eq_of_lt fits]
      have pos : 0 < y % 2^w := of_decide_eq_true ok.2
      split <;> omega
    · rename_i hz
      simp at hz ok
      have big : 2^w ≤ k + y % 2^w := of_decide_eq_true ok
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      split <;> omega
  · simp only [evalBinary, deferred, evalBinop, BitVec.toNat_ofNat, maskU] at run
    split at run
    · simp at run
    split at run <;> simp at run
    subst v
    simp only [Word] at *
    have stride : 0 < y % 2^w ∧ y % 2^w ≤ k := of_decide_eq_true ok
    rw [Nat.mod_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  · have stride : 0 < k ∧ 0 < y % 2^w := of_decide_eq_true ok
    simp only [evalBinary, deferred, evalBinop, BitVec.toNat_ofNat] at run
    split at run
    · simp at run
    split at run <;> simp at run
    subst v
    have drop := Nat.div_lt_self (Nat.lt_of_lt_of_le stride.1 bound)
      (Nat.one_lt_two_pow (Nat.ne_of_gt stride.2))
    rw [ite_eq_right (Nat.ne_of_gt stride.1)]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) drop

  · have stride : 0 < k ∧ 1 < y % 2^w := of_decide_eq_true ok
    have nz : y % 2^w ≠ 0 := by omega
    simp only [evalBinary, evalBinop, BitVec.toNat_ofNat] at run
    by_cases exactDiv : (fl.exact && x % 2^w % (y % 2^w) != 0) = true
    · simp [nz, exactDiv] at run
    simp [nz, exactDiv] at run
    subst v
    rw [ite_eq_right (Nat.ne_of_gt stride.1)]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..)
      (Nat.div_lt_self (Nat.lt_of_lt_of_le stride.1 bound) stride.2)

def isReg (key : String) : Val → Bool
  | .reg k => k == key
  | _ => false

/-- A following AND may clear additional bits of a countdown. It must
read the actual arithmetic result; no restriction on the mask is needed. -/
def projects (z : Point) (key : String) (rest : List Stmt) : Bool :=
  (key == z.key && kept key rest) ||
  (z.dir.minimum != 0 && match rest with
    | ⟨some dst, .binop .and _ w lhs rhs⟩ :: tail =>
      dst == z.key && width w == z.bits && kept dst tail &&
        (isReg key lhs || isReg key rhs)
    | _ => false)

private theorem and_drop {a b : Scalar} {w v : Nat} {fl : Flags}
    (ok : evalBinary .and fl w a b = some (.word v)) :
    ∃ x y, a = .word x ∧ b = .word y ∧ maskU w v ≤ maskU w x ∧ maskU w v ≤ maskU w y := by
  cases a <;> cases b <;> simp [evalBinary, deferred, evalBinop, BitVec.toNat_and] at ok
  subst v
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [maskU]
  exact ⟨Nat.le_trans (Nat.mod_le ..) Nat.and_le_left, Nat.le_trans (Nat.mod_le ..) Nat.and_le_right⟩

theorem projects_sound {key : String} (run : Run r xs t) (ok : projects z key xs = true)
    (get : ∃ v, t.get z.key = some (.word v)) :
    ∃ v, r.get key = some (.word v) ∧
      (if z.dir.minimum = 0 then z.value t = maskU z.bits v else z.value t ≤ maskU z.bits v) := by
  obtain ⟨v, get⟩ := get
  simp only [projects, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  rcases ok with ⟨rfl, same⟩ | ⟨pos, ok⟩
  · exact ⟨v, (kept_sound run same).symm.trans get, by simp [Point.value, get]⟩
  split at ok <;> try contradiction
  rename_i dst fl w lhs rhs rest
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨rfl, size⟩, keep⟩, source⟩ := ok
  cases run with
  | cons step tail =>
    have exec := step.scalar rfl
    simp only [applyInstr, ← width.eq_def, size, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at exec
    obtain ⟨a, ha, b, hb, val, bin, rfl⟩ := exec
    have hv := get
    rw [kept_sound tail keep] at hv
    simp only [Rt.bindResult, Loop.get_set_self, Option.some.injEq] at hv
    subst val
    obtain ⟨x, y, rfl, rfl, lo, hi⟩ := and_drop bin
    simp only [Point.value, get, ite_eq_right pos]
    rcases source with hs | hs
    · cases lhs <;> simp [isReg] at hs
      subst_vars
      exact ⟨x, ha, lo⟩
    · cases rhs <;> simp [isReg] at hs
      subst_vars
      exact ⟨y, hb, hi⟩

def advances (d z : Point) (xs : List Stmt) : Bool :=
  match xs[d.update]? with
  | some ⟨some key, .binop op fl w (.reg input) (.int _ c)⟩ =>
    width w == d.bits &&
      copies d.pred d.key input (xs.take d.update) &&
      projects z key (xs.drop (d.update + 1)) &&
      progress op fl d.bits d.dir.minimum (mask d.bits c)
  | _ => false

theorem advances_sound (run : Run (r.arrive d.pred) xs t)
    (bound : d.dir.minimum ≤ d.value r) (ok : advances d z xs = true)
    (concrete : ∃ v, t.get z.key = some (.word v))
    (bits : d.bits = z.bits) (direction : d.dir = z.dir) (regular : d.dir ≠ .down 0) :
    z.rank t < d.rank r := by
  unfold advances at ok
  split at ok <;> try contradiction
  rename_i key op fl w input lit c hit
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨size, copy⟩, keep⟩, move⟩ := ok
  obtain ⟨a, b, pre, step, post⟩ := atStep run hit
  obtain ⟨v, get, le⟩ := projects_sound post keep concrete
  have exec := step.scalar rfl
  simp only [applyInstr, ← width.eq_def, size, evalScalar, copies_sound pre copy,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at exec
  obtain ⟨x, read, _, rfl, y, bin, rfl⟩ := exec
  simp only [Rt.bindResult, Loop.get_set_self, Option.some.injEq] at get
  subst y
  simp only [Point.value, read] at bound
  have floor := congrArg Direction.minimum direction
  rw [← bits, ← floor] at le
  unfold Point.rank
  rw [← direction]
  cases x with
  | word x =>
    have h := progress_sound move bound bin
    have same : d.value r = maskU d.bits x := by simp [Point.value, read]
    rw [same]
    have rising : d.dir.rising = true ↔ d.dir.minimum = 0 := by
      cases hd : d.dir <;> simp [Direction.rising, Direction.minimum]
      exact fun h => regular (by rw [hd, h])
    simp only [rising]
    split at h
    · rename_i eq
      simp only [eq, ↓reduceIte] at le ⊢
      rwa [le, ← bits]
    · rename_i eq
      simp only [eq, ↓reduceIte] at le ⊢
      exact Nat.lt_of_le_of_lt le h
  | poison => cases op <;> simp [progress, evalBinary, deferred, signedDivision] at move bin


/-- Use the offset projection of the same incoming pointer as the GEP.
Pointer order across blocks is unconstrained, so a raw pointer comparison
cannot replace this integer guard. -/
def pointerStep (d z : Point) (xs : List Stmt) (s : Signal) : Bool :=
  match xs[d.update]?, xs[xs.length - 2]? with
  | some ⟨some out, .gep elem (.reg ptr) [⟨_, .int _ n⟩]⟩,
    some ⟨some off, .ptrtoint 64 (.reg src)⟩ =>
    let delta := n * (allocSize elem : Int)
    decide (d.dir = .up) && d.bits == 64 && decide (0 < delta) && out == z.key &&
      copies d.pred d.key ptr (xs.take d.update) && kept out (xs.drop (d.update+1)) &&
      copies d.pred d.key src (xs.take (xs.length-2)) && kept off (xs.drop (xs.length-2+1)) &&
      window delta.toNat {d with key := off} xs s
  | _, _ => false

private theorem pointer_drop {m : Mem} {elem ty : Ty} {x q lit : Nat} {n : Int}
    (addr : gepOf m elem x r [⟨ty, .int lit n⟩] = some q)
    (pos : 0 < n * (allocSize elem : Int))
    (space : ofsOf x + (n * (allocSize elem : Int)).toNat < 2^64) :
    2^64 - ofsOf q < 2^64 - ofsOf x := by
  obtain ⟨delta, path, eq, _⟩ := Address.result addr
  rw [Address.path_element] at path
  change some (n * (allocSize elem : Int)) = some delta at path
  rw [← Option.some.inj path] at eq
  have offEq : (ofsOf x : Int) + n * allocSize elem =
      ((ofsOf x + (n * (allocSize elem : Int)).toNat : Nat) : Int) := by
    rw [Int.natCast_add, Int.toNat_of_nonneg (Int.le_of_lt pos)]
  rw [eq, offEq, Address.mask_of_lt space, Address.ofsOf_ptrOf _ space]
  omega

private theorem gepStep {a b : Rt} {key ptr : String} {elem : Ty} {x y : Nat}
    {steps : List GepStep}
    (op : applyInstr a (some key) (.gep elem (.reg ptr) steps) = some b)
    (input : a.get ptr = some (.word x))
    (indices : (steps.mapM fun idx => evalScalar a idx.ty.bits idx.value) = some [.word y]) :
    ∃ q, gepOf a.mem elem x a steps = some q ∧ b.get key = some (.word q) := by
  simp only [applyInstr, show evalScalar a 64 (.reg ptr) = some (.word x) from input,
    indices, Option.bind_eq_bind, Option.bind_some] at op
  have good : ([Scalar.word y].contains .poison) = false := rfl
  simp [good, Scalar.concrete] at op
  cases addr : gepOf a.mem elem x a steps <;> rw [addr] at op <;> cases op
  exact ⟨_, rfl, Loop.get_set_self ..⟩

def Direction.requiresWord : Direction → Bool
  | .live | .signedLive _ => true
  | _ => false

def Point.allowed (d : Point) (r : Rt) :=
  d.dir.minimum ≤ d.value r ∧ (d.dir.requiresWord = true → d.value r < 2^d.bits)

def initialDir (dir : Direction) := dir.minimum == 0 && decide (dir.requiresWord ≠ true)

private theorem initial_sound (ok : initialDir d.dir = true) : d.allowed r := by
  simp only [initialDir, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  exact ⟨by simp [ok.1], fun h => (ok.2 h).elim⟩

private theorem allowed_guard {s : Signal} (run : Run r xs t) (seen : Seen t s)
    (ok : guarded z xs s = true) : z.allowed t := by
  obtain ⟨⟨v, read⟩, low⟩ := guarded_sound run seen ok
  refine ⟨low, fun _ => ?_⟩
  simp only [Point.value, read]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pointerStep_sound {s : Signal} (run : Run (r.arrive d.pred) xs t) (seen : Seen t s)
    (ok : pointerStep d z xs s = true) (bits : d.bits = z.bits) (direction : d.dir = z.dir) :
    z.allowed t ∧ z.rank t < d.rank r := by
  unfold pointerStep at ok
  split at ok <;> try contradiction
  rename_i out elem ptr ty lit n off src gep cast
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨zero, size⟩, pos⟩, rfl⟩, cp⟩, keep⟩, source⟩, stable⟩, guard⟩ := ok
  obtain ⟨⟨v, get⟩, _, space⟩ := window_sound run seen guard
  obtain ⟨a, b, pre, step, post⟩ := atStep run cast
  have exec := step.scalar rfl
  simp only [applyInstr, evalScalar, copies_sound pre source, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at exec
  obtain ⟨x, read, y, cast, rfl⟩ := exec
  change t.get off = some (.word v) at get
  have hv := get
  rw [kept_sound post stable] at hv
  simp only [Rt.bindResult, Loop.get_set_self, Option.some.injEq] at hv
  subst y
  cases x with
  | poison => simp [evalPtrtoint] at cast
  | word x =>
  simp only [evalPtrtoint] at cast
  split at cast <;> try contradiction
  simp only [Option.some.injEq, Scalar.word.injEq] at cast
  subst v
  simp only [Point.value, size, get, maskU, Nat.mod_mod] at space
  obtain ⟨a', b', pre', step', post'⟩ := atStep run gep
  obtain ⟨q, addr, result⟩ := gepStep (y := mask ty.bits n) (step'.scalar rfl)
    ((copies_sound pre' cp).trans read) rfl
  have drop := pointer_drop addr pos space
  refine ⟨by simp [Point.allowed, ← direction, zero, Direction.minimum, Direction.requiresWord], ?_⟩
  have dst : t.get z.key = some (.word q) := (kept_sound post' keep).trans result
  simp only [Point.rank, ← direction, zero, Direction.rising, ↓reduceIte, Point.value, ← bits, size, read, dst]
  exact drop

private theorem keptAt {i j : Nat} {a : Rt} (tail : Run a (xs.drop i) t)
    (stable : kept src (xs.drop j) = true) (le : j ≤ i) : a.get src = t.get src := by
  apply Eq.symm
  apply kept_sound tail
  rw [← Nat.add_sub_of_le le, ← List.drop_drop]
  exact List.all_eq_true.mpr fun _ h => List.all_eq_true.mp stable _ (List.mem_of_mem_drop h)

/-- A select with a poison alternative exposes the successful comparison
whenever the selected pointer is concrete. The comparison is on integer
projections, so it does not depend on the runtime's pointer order. -/
def selectedRise (d z : Point) (xs : List Stmt) (s : Signal) : Bool :=
  match xs[d.update]?, xs[d.update+1]?, xs[d.update+2]?, xs[d.update+3]? with
  | some ⟨some lo, .ptrtoint 64 (.reg src)⟩,
    some ⟨some hi, .ptrtoint 64 (.reg val)⟩,
    some ⟨some flag, .icmp .ult (.int 64) (.reg l) (.reg h)⟩,
    some ⟨some out, .select (.reg c) _ (.reg v) .poison⟩ =>
    decide (d.dir = .up ∨ d.dir = .live) && decide (z.dir = .up) && d.bits == 64 &&
    lo == l && hi == h && flag == c && val == v && out == z.key &&
    copies d.pred d.key src (xs.take d.update) &&
    kept lo (xs.drop (d.update+1)) && kept hi (xs.drop (d.update+2)) &&
    kept val (xs.drop (d.update+1)) && kept flag (xs.drop (d.update+3)) &&
    kept out (xs.drop (d.update+4)) &&
    (d.dir.requiresWord || (copies d.pred d.key src xs && guarded {d with key := src} xs s))
  | _, _, _, _ => false

theorem selectedRise_sound {s : Signal} (run : Run (r.arrive d.pred) xs t)
    (bound : d.allowed r) (seen : Seen t s) (ok : selectedRise d z xs s = true)
    (bits : d.bits = z.bits) : z.allowed t ∧ z.rank t < d.rank r := by
  unfold selectedRise at ok
  split at ok <;> try contradiction
  rename_i lo src hi val flag l h out c ty v old new cmp sel
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨dir, up⟩, size⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    cp⟩, klo⟩, khi⟩, kval⟩, kflag⟩, kout⟩, guard⟩ := ok
  have rising : d.dir.rising = true := by rcases dir with e | e <;> rw [e] <;> rfl
  have concrete : Concrete r d.key := by
    rcases Bool.or_eq_true_iff.mp guard with live | use
    · have le := bound.2 live
      cases read : r.get d.key with
      | none => simp [Point.value, read, rising] at le
      | some x =>
        cases x with
        | poison => simp [Point.value, read, rising] at le
        | word x => exact ⟨x, read⟩
    · obtain ⟨copy, demand⟩ := Bool.and_eq_true_iff.mp use
      obtain ⟨x, get⟩ := (guarded_sound run seen demand).1
      exact ⟨x, (copies_sound run copy).symm.trans get⟩
  obtain ⟨x, read⟩ := concrete
  refine ⟨initial_sound (by rw [up]; rfl), ?_⟩
  simp only [Point.rank, Point.value, rising, up, read, ← bits, size, ↓reduceIte]
  simp only [Direction.rising, ↓reduceIte]
  have hx := Nat.mod_lt x (Nat.two_pow_pos 64)
  cases dst : t.get z.key with
  | none => simp only [maskU, Word]; omega
  | some y =>
    cases y with
    | poison => simp only [maskU, Word]; omega
    | word y =>
      obtain ⟨a, b, pre, st, post⟩ := atStep run old
      have low := st.scalar rfl
      simp only [applyInstr, evalScalar, copies_sound pre cp, read, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, evalPtrtoint] at low
      split at low <;> try contradiction
      simp only [Option.bind_some, Option.some.injEq] at low
      subst b
      have getLo := (kept_sound post klo).trans (Loop.get_set_self ..)
      obtain ⟨a, b, pre, st, post⟩ := atStep run sel
      have exec := st.scalar rfl
      have dest := (kept_sound post kout).symm.trans dst
      have reg := keptAt (st.suffix post sel) kval (by omega)
      have flagVal := keptAt (st.suffix post sel) kflag (by omega)
      simp only [applyInstr, evalScalar, reg, flagVal, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at exec
      obtain ⟨cond, get, res⟩ := exec
      have good : t.get val = some (.word y) ∧ ∃ k, t.get flag = some (.word k) ∧ k ≠ 0 := by
        cases cond with
        | poison =>
          simp [Option.bind_eq_some_iff] at res
          obtain ⟨_, _, rfl⟩ := res
          simp [Rt.bindResult, Loop.get_set_self] at dest
        | word k =>
          by_cases nz : maskU 1 k = 0
          · simp [nz] at res
            subst b
            simp [Rt.bindResult, Loop.get_set_self] at dest
          simp [nz, Option.bind_eq_some_iff] at res
          obtain ⟨w, hv, rfl⟩ := res
          simp [Rt.bindResult, Loop.get_set_self] at dest
          exact ⟨dest ▸ hv, k, get, fun zero => nz (by rw [zero]; rfl)⟩
      obtain ⟨valRead, k, flagRead, nz⟩ := good
      obtain ⟨a, b, pre, st, post⟩ := atStep run new
      have high := st.scalar rfl
      have valAt := keptAt (st.suffix post new) kval (by omega)
      simp only [applyInstr, evalScalar, valAt, valRead, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, evalPtrtoint] at high
      split at high <;> try contradiction
      simp only [Option.bind_some, Option.some.injEq] at high
      subst b
      have getHi := (kept_sound post khi).trans (Loop.get_set_self ..)
      obtain ⟨a, b, pre, st, post⟩ := atStep run cmp
      have test := st.scalar rfl
      have lowAt := keptAt (st.suffix post cmp) klo (by omega)
      have highAt := keptAt (st.suffix post cmp) khi (by omega)
      simp only [applyInstr, evalScalar, lowAt, highAt, getLo, getHi, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, Option.some.injEq] at test
      subst b
      rw [kept_sound post kflag] at flagRead
      simp [Rt.bindResult, Loop.get_set_self, compareInt, maskU] at flagRead
      have hy := Nat.mod_lt y (Nat.two_pow_pos 64)
      simp only [maskU, Word] at *
      split at flagRead <;> omega

/-- The old value can be tested here or on an earlier edge. Poison has
rank zero and cannot start a new step without passing the test again. -/
def prior (d : Point) (op : BinOp) (c : Int) : Direction :=
  if d.dir.rising then .up else
    .down (match op with
      | .add => 2^d.bits - mask d.bits c
      | .sub => mask d.bits c
      | _ => 1)

def beforeStep (d z : Point) (xs : List Stmt) (s : Signal) : Bool :=
  match xs[d.update]? with
  | some ⟨_, .binop op _ _ (.reg input) (.int _ c)⟩ =>
    let dir := prior d op c
    initialDir z.dir && decide (dir ≠ .down 0) &&
      advances {d with dir} {z with dir} xs &&
      (decide (d.dir = .live) || decide (0 < dir.minimum ∧ dir.minimum ≤ d.dir.minimum) ||
       (copies d.pred d.key input xs && guarded {d with key := input, dir} xs s))
  | _ => false

theorem beforeStep_sound {s : Signal} (run : Run (r.arrive d.pred) xs t)
    (bound : d.allowed r) (seen : Seen t s)
    (ok : beforeStep d z xs s = true) (bits : d.bits = z.bits)
    (same : d.dir.rising = z.dir.rising) :
    z.allowed t ∧ z.rank t < d.rank r := by
  unfold beforeStep at ok
  split at ok <;> try contradiction
  rename_i dst op fl w input lit c _
  let dir := prior d op c
  have eq : dir.rising = d.dir.rising := by
    unfold dir prior
    split <;> simp_all only [Direction.rising, Bool.not_eq_true]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨zero, regular⟩, move⟩, test⟩ := ok
  refine ⟨initial_sound zero, ?_⟩
  have low : dir.minimum ≤ d.value r := by
    rcases test with (live | ⟨_, le⟩) | ⟨cp, guard⟩
    · simp [dir, prior, live, Direction.rising, Direction.minimum]
    · exact Nat.le_trans le bound.1
    · have h := (guarded_sound run seen guard).2
      change dir.minimum ≤ ({d with key := input, dir} : Point).value t at h
      simpa only [Point.value, copies_sound run cp, eq] using h
  by_cases get : ∃ v, t.get z.key = some (.word v)
  · have h := advances_sound (d := {d with dir}) (z := {z with dir}) run
      (by simpa only [Point.value, eq] using low) move get bits rfl regular
    simpa only [Point.rank, Point.value, eq, same] using h
  have zeroRank : z.rank t = 0 := by
    cases h : t.get z.key with
    | none => cases hdir : z.dir.rising <;> simp [Point.rank, Point.value, h, hdir]
    | some v =>
      cases v with
      | word v => exact (get ⟨v, h⟩).elim
      | poison => cases hdir : z.dir.rising <;> simp [Point.rank, Point.value, h, hdir]
  rw [zeroRank]
  unfold Point.rank
  split
  · rename_i up
    rcases test with (live | ⟨h, _⟩) | ⟨cp, guard⟩
    · exact Nat.sub_pos_of_lt (bound.2 (by rw [live]; rfl))
    · simp [prior, up, Direction.minimum] at h
    · obtain ⟨v, read⟩ := (guarded_sound run seen guard).1
      have hx := (copies_sound run cp).symm.trans read
      simp only [Point.value, hx]
      exact Nat.sub_pos_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  · rename_i down
    have p : 0 < dir.minimum := by
      change dir ≠ .down 0 at regular
      rw [← eq] at down
      generalize dir = a at down regular ⊢
      cases a <;> simp [Direction.rising, Direction.minimum] at down regular ⊢
      omega
    exact Nat.lt_of_lt_of_le p low

private theorem castPow (w : Nat) : (2 : Int)^w = ((2^w : Nat) : Int) := by
  rw [Int.natCast_pow]; rfl

private theorem signedRange {w : Nat} (hw : 0 < w) (x : Nat) :
    -(2 : Int)^(w-1) ≤ signedOf w (maskU w x) ∧
    signedOf w (maskU w x) < (2 : Int)^(w-1) := by
  have eq : (2 : Int)^w = 2^(w-1) * 2 := by
    rw [← Int.pow_succ]; congr 1; omega
  have h := Nat.mod_lt x (Nat.two_pow_pos w)
  unfold signedOf
  simp only [castPow] at eq ⊢
  simp only [maskU, Word]
  by_cases low : x % 2^w < 2^(w-1) <;> simp only [low, ↓reduceIte] <;> omega

private theorem signedAdd {w x y v : Nat} {fl : Flags} (hw : 0 < w) (nsw : fl.nsw = true)
    (ok : evalBinary .add fl w (.word x) (.word y) = some (.word v)) :
    signedOf w (maskU w v) = signedOf w (maskU w x) + signedOf w (maskU w y) := by
  simp only [evalBinary, deferred, evalBinop, BitVec.toNat_ofNat, nsw] at ok
  split at ok
  · simp at ok
  split at ok <;> simp at ok
  rename_i fits
  simp at fits
  subst v
  have hx := Nat.mod_lt x (Nat.two_pow_pos w)
  have hy := Nat.mod_lt y (Nat.two_pow_pos w)
  have eq : (2 : Int)^w = 2^(w-1) * 2 := by
    rw [← Int.pow_succ]; congr 1; omega
  simp only [maskU, Word, Nat.mod_mod, signedOf] at fits ⊢
  simp only [castPow] at fits eq ⊢
  by_cases h : x % 2^w + y % 2^w < 2^w
  · rw [Nat.mod_eq_of_lt h]; split at fits <;> split at fits <;> split <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    split at fits <;> split at fits <;> split <;> omega

theorem signed_drop {w x y : Nat} {fl : Flags} {s : Scalar} {up : Bool}
    (hw : 0 < w) (nsw : fl.nsw = true)
    (sign : if up then 0 < signedOf w (maskU w y) else signedOf w (maskU w y) < 0)
    (ok : evalBinary .add fl w (.word x) (.word y) = some s) :
    signedRank w up (some s) < signedRank w up (some (.word x)) := by
  have hx := signedRange hw x
  have eq : (2 : Int)^w = 2^(w-1) * 2 := by
    rw [← Int.pow_succ]; congr 1; omega
  have pos := Nat.two_pow_pos w
  cases s with
  | poison =>
    simp only [signedRank]
    simp only [castPow] at hx eq ⊢
    split <;> omega
  | word v =>
    have hv := signedRange hw v
    have val := signedAdd hw nsw ok
    simp only [signedRank]
    simp only [castPow] at hx hv eq ⊢
    cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at sign ⊢ <;> omega

def signedStep (up : Bool) (d z : Point) (xs : List Stmt) (s : Signal) :=
  match xs[d.update]? with
  | some ⟨some key, .binop .add fl w (.reg src) (.int _ c)⟩ =>
    let step := signedOf d.bits (maskU d.bits (mask d.bits c))
    initialDir z.dir && fl.nsw && width w == d.bits && decide (0 < d.bits) &&
      decide (if up then 0 < step else step < 0) &&
      copies d.pred d.key src (xs.take d.update) && key == z.key &&
      kept key (xs.drop (d.update+1)) &&
      (d.dir.requiresWord || guarded z xs s || (copies d.pred d.key src xs && guarded {d with key := src} xs s))
  | _ => false

theorem signedStep_sound {s : Signal} {up : Bool} (run : Run (r.arrive d.pred) xs t)
    (bound : d.allowed r) (seen : Seen t s) (ok : signedStep up d z xs s = true)
    (bits : d.bits = z.bits) (left : d.dir.bias = .signed up) (right : z.dir.bias = .signed up) :
    z.allowed t ∧ z.weight t < d.weight r := by
  unfold signedStep at ok
  split at ok <;> try contradiction
  rename_i key fl w src lit c hit
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨initial, nsw⟩, size⟩, hw⟩, sign⟩, cp⟩, rfl⟩, keep⟩, guard⟩ := ok
  refine ⟨initial_sound initial, ?_⟩
  obtain ⟨a, b, pre, step, post⟩ := atStep run hit
  have exec := step.scalar rfl
  simp only [applyInstr, ← width.eq_def, size, evalScalar, copies_sound pre cp,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at exec
  obtain ⟨v, read, _, rfl, y, bin, rfl⟩ := exec
  have dst : t.get z.key = some y := (kept_sound post keep).trans (Loop.get_set_self ..)
  simp only [Point.weight, left, right, ← bits, read, dst]
  cases v with
  | word x => exact signed_drop hw nsw sign bin
  | poison =>
    rcases guard with (live | out) | ⟨copy, old⟩
    · have le := bound.2 live
      cases h : d.dir <;> simp [Point.value, h, read, Direction.bias, Direction.rising] at left le
    · obtain ⟨_, get⟩ := (guarded_sound run seen out).1
      simp [evalBinary, deferred] at bin
      subst y; simp [dst] at get
    · obtain ⟨_, get⟩ := (guarded_sound run seen old).1
      simp [copies_sound run copy, read] at get

/-- If the new word has not hit the invariant endpoint, its positive
modular distance is smaller, including the transition from max to zero. -/
theorem distance_drop {x y v c w : Nat} {fl : Flags}
    (one : maskU w c = 1) (ne : maskU w v ≠ maskU w y)
    (run : evalBinary .add fl w (.word x) (.word c) = some (.word v)) :
    distanceRank w (some (.word v)) (some (.word y)) <
      distanceRank w (some (.word x)) (some (.word y)) := by
  simp only [evalBinary, deferred, evalBinop, BitVec.toNat_ofNat, maskU] at run
  split at run
  · simp at run
  split at run <;> simp at run
  subst v
  simp only [distanceRank, maskU, Word, Nat.mod_mod] at ne one ⊢
  rw [Nat.add_mod, one] at ne ⊢
  have hx := Nat.mod_lt x (Nat.two_pow_pos w)
  have hy := Nat.mod_lt y (Nat.two_pow_pos w)
  by_cases h : x % 2^w + 1 < 2^w
  · rw [Nat.mod_eq_of_lt h] at ne ⊢
    by_cases e : x % 2^w < y % 2^w <;> simp only [e, ↓reduceIte] <;> split <;> omega
  · have eq : x % 2^w + 1 = 2^w := by omega
    rw [eq, Nat.mod_self] at ne ⊢
    by_cases e : x % 2^w < y % 2^w <;> simp only [e, ↓reduceIte] <;> split <;> omega

def misses (stop : String) (z : Point) (xs : List Stmt) (s : Signal) :=
  match xs[xs.length-1]?, s with
  | some ⟨some flag, .icmp q (.int w) (.reg key) (.reg rhs)⟩, some (.reg c, side) =>
    flag == c && flag != key && flag != rhs && width w == z.bits &&
      key == z.key && rhs == stop && (match q with | .eq => !side | .ne => side | _ => false)
  | _, _ => false

private theorem misses_sound {s : Signal} {stop : String} (run : Run r xs t)
    (seen : Seen t s) (ok : misses stop z xs s = true) :
    ∃ x y, t.get z.key = some (.word x) ∧ t.get stop = some (.word y) ∧
      maskU z.bits x ≠ maskU z.bits y := by
  unfold misses at ok
  split at ok <;> try contradiction
  rename_i flag q w key rhs c side hit
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, nk⟩, nr⟩, bits⟩, rfl⟩, rfl⟩, cmp⟩ := ok
  obtain ⟨a, b, _, mid, tail⟩ := atStep run hit
  rw [List.drop_eq_nil_of_le (by omega)] at tail
  cases tail
  obtain ⟨v, eval, same⟩ := seen
  have exec := mid.scalar rfl
  simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, evalScalar] at exec
  obtain ⟨x, read, y, arg, result⟩ := exec
  cases x <;> cases y <;> simp at result <;> subst t <;>
    simp [evalVal, evalScalar, Rt.bindResult, Loop.get_set_self, Scalar.concrete] at eval
  subst v
  refine ⟨_, _, (mid.frame _ (by simpa using nk)).trans read,
    (mid.frame _ (by simpa using nr)).trans arg, ?_⟩
  rw [← bits]
  intro eq
  cases q <;> cases side <;> try contradiction
  all_goals simp [width] at eq same <;> simp [eq] at same

def distanceStep (stop : String) (d z : Point) (xs : List Stmt) (s : Signal) :=
  match xs[d.update]? with
  | some ⟨some key, .binop .add _ w (.reg src) (.int _ c)⟩ =>
    width w == d.bits && maskU d.bits (mask d.bits c) == 1 &&
      copies d.pred d.key src (xs.take d.update) && key == z.key &&
      kept key (xs.drop (d.update+1)) && misses stop z xs s
  | _ => false

theorem distanceStep_sound {s : Signal} {stop : String} (run : Run (r.arrive d.pred) xs t)
    (seen : Seen t s) (ok : distanceStep stop d z xs s = true)
    (bits : d.bits = z.bits) (left : d.dir.bias = .distance stop)
    (right : z.dir.bias = .distance stop) (stable : kept stop xs = true) :
    z.allowed t ∧ z.weight t < d.weight r := by
  unfold distanceStep at ok
  split at ok <;> try contradiction
  rename_i key fl w src lit c hit
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨size, one⟩, cp⟩, rfl⟩, keep⟩, guard⟩ := ok
  obtain ⟨v, y, dst, stopVal, ne⟩ := misses_sound run seen guard
  refine ⟨initial_sound (by cases h : z.dir <;> simp [h, Direction.bias, initialDir,
    Direction.minimum, Direction.requiresWord] at right ⊢), ?_⟩
  obtain ⟨a, b, pre, step, post⟩ := atStep run hit
  have exec := step.scalar rfl
  simp only [applyInstr, ← width.eq_def, size, evalScalar, copies_sound pre cp,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at exec
  obtain ⟨x, read, _, rfl, out, bin, rfl⟩ := exec
  have h := (kept_sound post keep).symm.trans dst
  simp only [Rt.bindResult, Loop.get_set_self, Option.some.injEq] at h
  subst out
  have old : r.get stop = some (.word y) := (kept_sound run stable).symm.trans stopVal
  simp only [Point.weight, left, right, ← bits, read, dst, old, stopVal]
  cases x with
  | word x => exact distance_drop one (bits.symm ▸ ne) bin
  | poison => simp [evalBinary, deferred] at bin

def Bias.stable (bias : Bias) (xs : List Stmt) : Bool :=
  match bias with
  | .distance stop => kept stop xs
  | _ => true

private theorem sameWeight (run : Run (r.arrive p) xs t)
    (bits : d.bits = z.bits) (floor : d.dir.rising = z.dir.rising)
    (bias : d.dir.bias = z.dir.bias) (stable : d.dir.bias.stable xs = true)
    (cp : t.get z.key = r.get d.key) : z.weight t = d.weight r := by
  simp only [Point.weight, Point.rank, Point.value, cp, ← bits, ← floor, ← bias]
  cases h : d.dir.bias <;> try rfl
  rw [h] at stable
  have same := kept_sound run stable
  dsimp only
  rw [same]
  rfl

/-- Every edge pays the whole block. A reset pays the worst case of
the next component, a copy spends fixed credit, and a strict step can
recover one scale unit for the next traversal. -/
def pays (d z : Point) (xs : List Stmt) (s : Signal) : Bool :=
  let cost := xs.length + 1
  (decide (cost + z.peak ≤ d.base) && (initialDir z.dir || guarded z xs s)) ||
    (d.bits == z.bits && d.dir.rising == z.dir.rising && d.scale == z.scale &&
      d.dir.bias == z.dir.bias && d.dir.bias.stable xs &&
      ((decide (cost + z.base ≤ d.base) && copies d.pred d.key z.key xs &&
         (decide (z.dir = d.dir) || guarded z xs s)) ||
       (decide (cost + z.base ≤ d.base + d.scale) &&
         match d.dir.bias with
         | .signed up => signedStep up d z xs s
         | .distance stop => distanceStep stop d z xs s
         | .plain => (decide (d.dir = z.dir) &&
           ((decide (d.dir ≠ .down 0) && guarded z xs s && advances d z xs) || pointerStep d z xs s))
           || beforeStep d z xs s || selectedRise d z xs s)))

theorem pays_sound {s : Signal} (run : Run (r.arrive d.pred) xs t)
    (bound : d.allowed r) (seen : Seen t s) (ok : pays d z xs s = true) :
    z.allowed t ∧ xs.length + 1 + z.credit t ≤ d.credit r := by
  simp only [pays, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  rcases ok with ⟨cost, init⟩ | ⟨⟨⟨⟨⟨bits, floor⟩, scale⟩, bias⟩, stable⟩, step⟩
  · refine ⟨?_, ?_⟩
    · rcases init with eq | guard
      · exact initial_sound eq
      · exact allowed_guard run seen guard
    · have le := peak z t
      unfold Point.credit at le ⊢
      omega
  · rcases step with ⟨⟨cost, copy⟩, init⟩ | ⟨cost, move⟩
    · have same : z.value t = d.value r := by
        simp only [Point.value, copies_sound run copy, bits, floor]
      have rank : z.weight t = d.weight r := by
        exact sameWeight run bits floor bias stable (copies_sound run copy)
      refine ⟨?_, by simp only [Point.credit, rank, scale]; omega⟩
      rcases init with le | guard
      · simpa only [Point.allowed, same, le, bits] using bound
      · exact allowed_guard run seen guard
    · have strict : z.allowed t ∧ z.weight t < d.weight r := by
        split at move
        · rename_i up hit
          exact signedStep_sound run bound seen move bits hit (bias.symm.trans hit)
        · rename_i stop hit
          rw [hit] at stable
          exact distanceStep_sound run seen move bits hit (bias.symm.trans hit) stable
        rename_i hit
        simp only [Point.weight, ← bias, hit]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at move
        rcases move with (⟨dir, (⟨⟨regular, guard⟩, adv⟩ | ptr)⟩ | old) | rise
        · exact ⟨allowed_guard run seen guard, advances_sound run bound.1 adv
            (guarded_sound run seen guard).1 bits dir regular⟩
        · exact pointerStep_sound run seen ptr bits dir
        · exact beforeStep_sound run bound seen old bits floor
        · exact selectedRise_sound run bound seen rise bits
      obtain ⟨low, smaller⟩ := strict
      have drop := Nat.mul_le_mul_left d.scale smaller
      rw [Nat.mul_succ] at drop
      refine ⟨low, ?_⟩
      simp only [Point.credit, ← scale]
      omega

/-- Each enclosing axis adds its own scaled rank. Pay on one axis after
preserving a common prefix, reserving all less significant successor
axes at their worst case. -/
def Axis.point (a : Axis) (pred : String) (base : Nat := 0) : Point :=
  ⟨pred, "", base, a.scale, a.key, a.bits, a.dir, a.update, 0, 0, []⟩

def Axis.value (a : Axis) (r : Rt) := (a.point "").credit r

def Axis.cap (a : Axis) := (a.point "").peak

def Axis.valid (a : Axis) (r : Rt) := (a.point "").allowed r

def amount (as : List Axis) (r : Rt) := (as.map (·.value r)).sum
def capacity (as : List Axis) := (as.map Axis.cap).sum
def allowedAll (as : List Axis) (r : Rt) := ∀ a ∈ as, a.valid r

theorem capacity_bound (as : List Axis) (r : Rt) : amount as r ≤ capacity as := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    simp only [amount, capacity, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add (peak (a.point "") r) ih

def Point.axes (d : Point) := d.outer ++ [Axis.mk d.scale d.key d.bits d.dir d.update]
def Point.total (d : Point) (r : Rt) := d.base + amount d.axes r
def Point.maximum (d : Point) := d.base + capacity d.axes
def Point.valid (d : Point) (r : Rt) := allowedAll d.axes r

theorem maximum (d : Point) (r : Rt) : d.total r ≤ d.maximum :=
  Nat.add_le_add_left (capacity_bound ..) _

def payAxes (d z : Point) (xs : List Stmt) (s : Signal) : List Axis → List Axis → Bool
  | a :: as, b :: bs =>
    (decide (a = b) && kept a.key xs && a.dir.bias.stable xs && payAxes d z xs s as bs) ||
    (bs.all (fun c => initialDir c.dir || guarded (c.point "") xs s) &&
      pays (a.point d.pred d.base) (b.point z.pred (z.base + capacity bs)) xs s)
  | _, _ => false

theorem payAxes_sound {s : Signal} (run : Run (r.arrive d.pred) xs t) (seen : Seen t s)
    {as bs : List Axis} (bound : allowedAll as r) (ok : payAxes d z xs s as bs = true) :
    allowedAll bs t ∧ xs.length + 1 + (z.base + amount bs t) ≤ d.base + amount as r := by
  induction as generalizing bs with
  | nil => cases bs <;> contradiction
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [payAxes, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
      have ha := bound a List.mem_cons_self
      simp only [amount, List.map_cons, List.sum_cons] at *
      rcases ok with ⟨⟨⟨rfl, keep⟩, stable⟩, tail⟩ | ⟨init, pay⟩
      · obtain ⟨valid, le⟩ := ih (fun c h => bound c (List.mem_cons_of_mem _ h)) tail
        have same : t.get a.key = r.get a.key := kept_sound (r := r.arrive d.pred) run keep
        have eq : a.value t = a.value r := by
          have w := sameWeight (d := a.point "") (z := a.point "") run rfl rfl rfl stable same
          unfold Axis.value Point.credit
          rw [w]
        refine ⟨?_, by omega⟩
        intro c mem
        rcases List.mem_cons.mp mem with rfl | h
        · simpa only [Axis.valid, Axis.point, Point.allowed, Point.value, same] using ha
        exact valid _ h
      · obtain ⟨low, le⟩ := pays_sound (d := a.point d.pred d.base)
          (z := b.point z.pred (z.base + capacity bs)) run ha seen pay
        refine ⟨?_, ?_⟩
        · intro c mem
          rcases List.mem_cons.mp mem with rfl | h
          · exact low
          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp init _ h) with zero | guard
          · exact initial_sound (d := c.point "") zero
          exact allowed_guard run seen guard
        · have small := capacity_bound bs t
          have payment : xs.length + 1 + (z.base + capacity bs + b.value t) ≤ d.base + a.value r := by
            simp only [Axis.value, Point.credit, Axis.point, Nat.zero_add]
            exact le
          unfold amount at small
          omega

def lexPays (d z : Point) (xs : List Stmt) (s : Signal) := payAxes d z xs s d.axes z.axes

theorem lexPays_sound {s : Signal} (run : Run (r.arrive d.pred) xs t)
    (bound : d.valid r) (seen : Seen t s) (ok : lexPays d z xs s = true) :
    z.valid t ∧ xs.length + 1 + z.total t ≤ d.total r :=
  payAxes_sound run seen bound ok

/-- Switch hints contain one base-size digit per target, including duplicates. -/
def switchEdges (size : Nat) (go : Nat → String → Signal → Bool) :
    Nat → List String → Bool
  | _, [] => true
  | i, l :: ls => go (i % size) l none && switchEdges size go (i / size) ls

private theorem switchEdges_sound {size i : Nat} {go : Nat → String → Signal → Bool}
    {ls : List String} {l : String} (ok : switchEdges size go i ls = true) (mem : l ∈ ls) :
    ∃ j, go j l none = true := by
  induction ls generalizing i with
  | nil => contradiction
  | cons a ls ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_, first⟩
    · exact ih rest tail

def successorsOK (size : Nat) (d : Point) (go : Nat → String → Signal → Bool) (term : Term) :=
  match term with
  | .ret _ | .unreachable => true
  | .br l => go d.yes l none
  | .cbr c y n => go d.yes y (some (c, true)) && go d.no n (some (c, false))
  | .switch .. => switchEdges size go d.yes (SSA.targets term)
  | _ => false

def checkPoint (fn : Fn) (a : Plan) (d : Point) : Bool :=
  (fn.blocks.find? (·.label == d.label)).any fun b =>
    let go (i : Nat) (l : String) (s : Signal) := a[i]?.any fun z =>
      z.pred == b.label && z.label == l && lexPays d z b.body s
    decide (b.body.length < d.base) &&
      successorsOK a.size d go b.term

/-- Split expensive reductions without changing the checked array or
the set of required rows. Both halves refer to the complete plan. -/
theorem joinChecks {a : Plan} {fn : Fn} {lo mid hi : Nat}
    (first : a.all (checkPoint fn a) lo mid = true)
    (rest : a.all (checkPoint fn a) mid hi = true) :
    a.all (checkPoint fn a) lo hi = true := by
  apply Array.all_iff_forall.mpr
  intro i h bounds
  by_cases lt : i < mid
  · exact Array.all_iff_forall.mp first i h ⟨bounds.1, lt⟩
  · exact Array.all_iff_forall.mp rest i h ⟨Nat.le_of_not_gt lt, bounds.2⟩

def tableOK (fn : Fn) (a : Plan) (limit : Nat) :=
  a.all (checkPoint fn a) &&
    a[0]?.any fun e => e.pred == "" && e.label == "entry" &&
      e.axes.all (fun a => initialDir a.dir) && decide (e.maximum ≤ limit)

def check (fn : Fn) (a : Plan) (limit : Nat) :=
  Cutpoint.internalBody fn && tableOK fn a limit

def responding (fn : Fn) (a : Plan) (limit : Nat) :=
  directBody fn && tableOK fn a limit

def checkReturning (fn : Fn) (a : Plan) (limit : Nat) :=
  LoopBound.returningBody fn && tableOK fn a limit

variable {a : Plan}

theorem jump {size : Nat} {term : Term} {ty : Ty} {l : String}
    {go : Nat → String → Signal → Bool}
    (ok : successorsOK size d go term = true)
    (run : finish t ty term = some (.jump l)) :
    ∃ i s, go i l s = true ∧ Seen t s := by
  cases term <;> simp only [successorsOK] at ok <;> try contradiction
  case ret => have := SSA.jump run; contradiction
  case br =>
    simp [finish] at run
    exact ⟨d.yes, none, run ▸ ok, trivial⟩
  case cbr c y n =>
    simp [finish, Option.bind_eq_some_iff] at run
    obtain ⟨x, hx, rfl⟩ := run
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨yes, no⟩ := Bool.and_eq_true_iff.mp ok
    have bit : maskU 1 y = y % 2 := rfl
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · exact ⟨d.no, some (c, false), by simpa [bit, h] using no, y, hy, .inr (by simp [h])⟩
    · exact ⟨d.yes, some (c, true), by simpa [bit, h] using yes, y, hy, .inr (by simp [h])⟩

  case switch =>
    obtain ⟨i, pass⟩ := switchEdges_sound ok (SSA.jump run)
    exact ⟨i, none, pass, trivial⟩

theorem points_sound
    (all : a.all (checkPoint fn a) = true) (mem : d ∈ a)
    (found : fn.blocks.find? (·.label == d.label) = some b)
    (bound : d.valid r) :
    Within (d.total r) (.running ⟨fn, b, r.arrive d.pred⟩) := by
  generalize eq : d.total r = budget
  induction budget using Nat.strongRecOn generalizing d b r with
  | ind budget ih =>
    have ok : checkPoint fn a d = true := by
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
      exact Array.all_eq_true.mp all i hi
    simp only [checkPoint, found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨cost, branches⟩ := ok
    let m := budget - (b.body.length + 1)
    have total : m + b.body.length + 1 = budget := by
      unfold m
      unfold Point.total at eq
      omega
    rw [← total]
    have valid : Valid (r.arrive d.pred) ⟨[], none⟩ := ⟨fun _ => trivial, trivial⟩
    apply block_effects (g := none) valid trivial
    · intro t trace _ _ l run target hit
      obtain ⟨i, s, go, seen⟩ := jump (size := a.size) (d := d)
        (go := fun i l s => a[i]?.any fun z =>
          z.pred == b.label && z.label == l && lexPays d z b.body s) branches run
      cases row : a[i]? with
      | none => simp [row] at go
      | some z =>
        simp only [row, Option.any_some, Bool.and_eq_true, beq_iff_eq] at go
        obtain ⟨⟨pred, label⟩, pay⟩ := go
        obtain ⟨low, le⟩ := lexPays_sound trace bound seen pay
        rw [← pred]
        rw [← label] at hit
        exact (ih (z.total t) (by omega) (Array.mem_of_getElem? row) hit low rfl).mono
          (by unfold m; omega)

theorem tableWithin {limit : Nat} (ok : tableOK fn a limit = true) :
    ∃ b, fn.blocks.find? (·.label == "entry") = some b ∧
      ∀ args rt, Within limit (.running ⟨fn, b, entryState fn args rt⟩) := by
  simp only [tableOK, Bool.and_eq_true] at ok
  obtain ⟨all, start⟩ := ok
  cases row : a[0]? with
  | none => simp [row] at start
  | some d =>
    simp only [row, Option.any_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at start
    obtain ⟨⟨⟨pred, label⟩, low⟩, le⟩ := start
    have mem := Array.mem_of_getElem? row
    have valid : checkPoint fn a d = true := by
      obtain ⟨hi, heq⟩ := Array.getElem?_eq_some_iff.mp row
      rw [← heq]
      exact Array.all_eq_true.mp all 0 hi
    cases found : fn.blocks.find? (·.label == d.label) with
    | none => simp [checkPoint, found] at valid
    | some b =>
      refine ⟨b, label ▸ found, ?_⟩
      intro args rt
      have h := points_sound (r := entryState fn args rt) all mem found
        (fun a ha => initial_sound (d := a.point "") (List.all_eq_true.mp low a ha))
      rw [pred] at h
      exact h.mono (Nat.le_trans (maximum d _) le)

theorem verified {limit : Nat} (ok : check fn a limit = true) :
    LoopBound.Verified fn limit := by
  obtain ⟨inside, table⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, entry, within⟩ := tableWithin table
  exact verified_of_within inside entry within

theorem responding_sound {limit : Nat} (ok : responding fn a limit = true) :
    Responding fn limit := by
  obtain ⟨direct, table⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b, entry, within⟩ := tableWithin table
  exact ⟨direct, caller_of_within entry within,
    fun args rt => ⟨_, by simp [enter, entry], within args rt⟩⟩

theorem verifiedReturning {limit : Nat} (ok : checkReturning fn a limit = true) :
    LoopBound.VerifiedReturning fn limit := by
  obtain ⟨inside, table⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, entry, within⟩ := tableWithin table
  exact LoopBound.verifiedReturning_of_within inside entry within

namespace Offset

/-! A pointer read from the effect interface fits in a single reply word.
The invariant is conditional on concreteness: a poison reply remains possible.
On block zero the evaluator admits only offset-preserving GEPs. We use this
fact only at a demanded operand, never to infer a successful return. -/

abbrev Facts := List ((String × String) × (List String × Option Nat))

def lookup (facts : Facts) (d : Point) :=
  (facts.lookup (d.pred, d.label)).getD ([], none)

def Narrow (r : Rt) (key : String) :=
  ∀ x, r.get key = some (.word x) → blockOf x = 0

def HoldsAt (facts : Facts) (d : Point) (r : Rt) :=
  ∀ k ∈ (lookup facts d).1, Narrow r k

def loaded (key : String) : List Stmt → Bool
  | [] => false
  | st :: rest =>
    (match st.body with
    | .load .ptr .. => st.result == some key && kept key rest
    | _ => false) || loaded key rest

private theorem loaded_sound (run : Run r xs t) (ok : loaded dst xs = true) :
    Narrow t dst := by
  induction run with
  | nil => contradiction
  | @cons r a t st rest move tail ih =>
    rw [loaded, Bool.or_eq_true] at ok
    rcases ok with first | later
    · split at first <;> try contradiction
      rename_i ptr align eq
      obtain ⟨name, keep⟩ := Bool.and_eq_true_iff.mp first
      intro x get
      rw [kept_sound tail keep] at get
      exact move.loaded dst ptr align x (by cases st; simp_all only [beq_iff_eq]) get
    · exact ih later

def narrow (p : String) (keys : List String) (xs : List Stmt) (key : String) :=
  loaded key xs || keys.any fun k => copies p k key xs

private theorem narrow_sound {facts : Facts} (run : Run (r.arrive d.pred) xs t)
    (bound : HoldsAt facts d r) (ok : narrow d.pred (lookup facts d).1 xs dst = true) :
    Narrow t dst := by
  simp only [narrow, Bool.or_eq_true, List.any_eq_true] at ok
  rcases ok with load | ⟨k, mem, cp⟩
  · exact loaded_sound run load
  intro x get
  exact bound k mem x ((copies_sound run cp).symm.trans get)

private theorem fixed {m : Mem} {elem ty : Ty} {x q lit : Nat} {n : Int}
    (addr : gepOf m elem x r [⟨ty, .int lit n⟩] = some q)
    (zero : blockOf x = 0) : (n * (allocSize elem : Int)) % 18446744073709551616 = 0 := by
  obtain ⟨delta, path, eq, valid⟩ := Address.result addr
  rw [Address.path_element] at path
  change some (n * (allocSize elem : Int)) = some delta at path
  have same := (Address.provenance addr).trans zero
  simp only [Address.accept, gepOf.loop, same, beq_self_eq_true, ↓reduceIte] at valid
  split at valid <;> try contradiction
  rename_i off
  have h := beq_iff_eq.mp off
  rw [eq, Address.ofsOf_ptrOf _ (Address.mask_lt _ _)] at h
  change (((ofsOf x : Int) + delta) % 18446744073709551616).toNat = ofsOf x at h
  have he := Option.some.inj path
  rw [he]
  omega

def blocked (facts : Facts) (d : Point) (xs : List Stmt) (s : Signal) :=
  (lookup facts d).2.any fun (i : Nat) =>
    match xs[i]? with
    | some ⟨some _, .gep elem (.reg ptr) [⟨_, .int _ n⟩]⟩ =>
      decide (n * (allocSize elem : Int) % 18446744073709551616 ≠ 0) &&
        narrow d.pred (lookup facts d).1 (xs.take i) ptr &&
        (needs s (xs.drop i)).contains ptr
    | _ => false

private theorem blocked_sound {facts : Facts} {s : Signal} (run : Run (r.arrive d.pred) xs t)
    (bound : HoldsAt facts d r) (seen : Seen t s) (ok : blocked facts d xs s = true) : False := by
  unfold blocked at ok
  simp only [Option.any_eq_true] at ok
  obtain ⟨i, _, ok⟩ := ok
  split at ok <;> try contradiction
  rename_i key elem ptr ty lit n hit
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ok
  obtain ⟨a, b, pre, step, post⟩ := atStep run hit
  obtain ⟨x, get⟩ := needs_sound (step.suffix post hit) seen ok.2
  have zero := narrow_sound pre bound ok.1.2 _ get
  obtain ⟨q, addr, _⟩ := gepStep (y := mask ty.bits n) (step.scalar rfl) get rfl
  exact ok.1.1 (fixed addr zero)

def paysEdge (facts : Facts) (a : Plan) (d : Point) (b : Block)
    (i : Nat) (l : String) (s : Signal) :=
  blocked facts d b.body s || a[i]?.any fun z =>
    z.pred == b.label && z.label == l && lexPays d z b.body s &&
      (lookup facts z).1.all (narrow d.pred (lookup facts d).1 b.body)

def point (facts : Facts) (fn : Fn) (a : Plan) (d : Point) : Bool :=
  (fn.blocks.find? (·.label == d.label)).any fun b =>
    decide (b.body.length < d.base) && successorsOK a.size d (paysEdge facts a d b) b.term

def check (fn : Fn) (a : Plan) (facts : Facts) (limit : Nat) :=
  a.all (point facts fn a) &&
    a[0]?.any fun e => e.pred == "" && e.label == "entry" &&
      e.axes.all (fun a => initialDir a.dir) && decide (e.maximum ≤ limit) &&
      (lookup facts e).1.isEmpty

private theorem boundAt {facts : Facts}
    (all : a.all (point facts fn a) = true) (mem : d ∈ a)
    (found : fn.blocks.find? (·.label == d.label) = some b)
    (bound : d.valid r) (flow : HoldsAt facts d r) :
    Within (d.total r) (.running ⟨fn, b, r.arrive d.pred⟩) := by
  generalize eq : d.total r = budget
  induction budget using Nat.strongRecOn generalizing d b r with
  | ind budget ih =>
    have ok : point facts fn a d = true := by
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
      exact Array.all_eq_true.mp all i hi
    simp only [point, found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨cost, branches⟩ := ok
    let m := budget - (b.body.length + 1)
    have total : m + b.body.length + 1 = budget := by
      unfold m
      unfold Point.total at eq
      omega
    rw [← total]
    have valid : Valid (r.arrive d.pred) ⟨[], none⟩ := ⟨fun _ => trivial, trivial⟩
    apply block_effects (g := none) valid trivial
    · intro t trace _ _ l run target hit
      obtain ⟨i, s, go, seen⟩ := jump (size := a.size) (d := d)
        (go := paysEdge facts a d b) branches run
      rw [paysEdge, Bool.or_eq_true] at go
      rcases go with impossible | go
      · exact (blocked_sound trace flow seen impossible).elim
      cases row : a[i]? with
      | none => simp [row] at go
      | some z =>
        simp only [row, Option.any_some, Bool.and_eq_true, beq_iff_eq] at go
        obtain ⟨⟨⟨pred, label⟩, pay⟩, out⟩ := go
        obtain ⟨low, le⟩ := lexPays_sound trace bound seen pay
        rw [← pred]
        rw [← label] at hit
        exact (ih (z.total t) (by omega) (Array.mem_of_getElem? row) hit low
          (fun _ hk => narrow_sound trace flow (List.all_eq_true.mp out _ hk)) rfl).mono
          (by unfold m; omega)

private theorem within {facts : Facts} {limit : Nat} (ok : check fn a facts limit = true) :
    ∃ b, fn.blocks.find? (·.label == "entry") = some b ∧
      ∀ args rt, Within limit (.running ⟨fn, b, entryState fn args rt⟩) := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨all, start⟩ := ok
  cases row : a[0]? with
  | none => simp [row] at start
  | some d =>
    simp only [row, Option.any_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at start
    obtain ⟨⟨⟨⟨pred, label⟩, low⟩, le⟩, empty⟩ := start
    have mem := Array.mem_of_getElem? row
    have valid : point facts fn a d = true := by
      obtain ⟨hi, heq⟩ := Array.getElem?_eq_some_iff.mp row
      rw [← heq]
      exact Array.all_eq_true.mp all 0 hi
    cases found : fn.blocks.find? (·.label == d.label) with
    | none => simp [point, found] at valid
    | some b =>
      refine ⟨b, label ▸ found, ?_⟩
      intro args rt
      have h := boundAt (r := entryState fn args rt) all mem found
        (fun a ha => initial_sound (d := a.point "") (List.all_eq_true.mp low a ha))
      have nil : (lookup facts d).1 = [] := List.isEmpty_iff.mp empty
      specialize h (by simp [HoldsAt, nil])
      rw [pred] at h
      exact h.mono (Nat.le_trans (maximum d _) le)

theorem verified {facts : Facts} {limit : Nat}
    (inside : Cutpoint.internalBody fn = true) (table : check fn a facts limit = true) :
    LoopBound.Verified fn limit := by
  obtain ⟨_, entry, within⟩ := within table
  exact verified_of_within inside entry within

theorem responding {facts : Facts} {limit : Nat}
    (inside : directBody fn = true) (table : check fn a facts limit = true) :
    Responding fn limit := by
  obtain ⟨b, entry, within⟩ := within table
  exact ⟨inside, caller_of_within entry within,
    fun args rt => ⟨_, by simp [enter, entry], within args rt⟩⟩

theorem returning {facts : Facts} {limit : Nat}
    (inside : LoopBound.returningBody fn = true) (table : check fn a facts limit = true) :
    LoopBound.VerifiedReturning fn limit := by
  obtain ⟨_, entry, within⟩ := within table
  exact LoopBound.verifiedReturning_of_within inside entry within

end Offset

namespace Walk

/-- Forward distance on a single allocation's ring of byte offsets.
A unit step cannot skip the end, even at the last representable offset. -/
def distance (x y : Word) :=
  if ofsOf x ≤ ofsOf y then ofsOf y - ofsOf x else 2^64 - ofsOf x + ofsOf y

theorem distance_lt (x y : Word) : distance x y < 2^64 := by
  have := Address.ofsOf_lt y
  unfold distance
  split <;> omega

theorem unit_drop {x y q : Word} {m : Mem} {elem ty : Ty} {lit : Nat} {n : Int}
    (addr : gepOf m elem x r [⟨ty, .int lit n⟩] = some q)
    (unit : n * (allocSize elem : Int) = 1) (same : blockOf x = blockOf y)
    (ne : x ≠ y) : distance q y < distance x y := by
  have diff : ofsOf x ≠ ofsOf y := by
    intro h
    apply ne
    calc
      x = ptrOf (blockOf x) (ofsOf x) := (Address.ptrOf_eta _).symm
      _ = y := by rw [same, h, Address.ptrOf_eta]
  obtain ⟨delta, path, eq, _⟩ := Address.result addr
  rw [Address.path_element] at path
  change some (n * (allocSize elem : Int)) = some delta at path
  rw [← Option.some.inj path, unit] at eq
  have hx := Address.ofsOf_lt x
  have hy := Address.ofsOf_lt y
  have off : ofsOf q = mask 64 (ofsOf x + 1) := by
    rw [eq, Address.ofsOf_ptrOf _ (Address.mask_lt _ _)]
  by_cases fits : ofsOf x + 1 < 2^64
  · rw [← Int.natCast_add_one, Address.mask_of_lt fits] at off
    unfold distance
    split <;> split <;> omega
  · have top : (ofsOf x : Int) + 1 = 2^64 := by omega
    rw [top, show mask 64 (2^64) = 0 by decide] at off
    unfold distance
    split <;> split <;> omega

/-- The initial GEP ties the sentinel to the starting allocation. Only
concrete operands need a provenance fact, since poison cannot branch. -/
def origin (base stop : String) (i : Nat) (xs : List Stmt) :=
  match xs[i]? with
  | some ⟨some dst, .gep _ (.reg src) _⟩ =>
    src == base && dst == stop && kept base (xs.drop i) && kept stop (xs.drop (i+1))
  | _ => false

theorem origin_sound {base stop : String} {i x y : Nat} (run : Run r xs t)
    (ok : origin base stop i xs = true) (start : t.get base = some (.word x))
    (last : t.get stop = some (.word y)) : blockOf x = blockOf y := by
  unfold origin at ok
  split at ok <;> try contradiction
  rename_i dst elem src steps hit
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨rfl, rfl⟩, keep⟩, stable⟩ := ok
  obtain ⟨a, b, _, step, post⟩ := atStep run hit
  rw [kept_sound post stable] at last
  rw [List.drop_eq_getElem_cons (by exact (List.getElem?_eq_some_iff.mp hit).choose)] at keep
  have read : a.get src = some (.word x) := by
    simp only [kept, List.all_cons, Bool.and_eq_true, bne_iff_ne] at keep
    rw [kept_sound post keep.2, step.frame _ (by
      obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp hit
      simpa [h] using keep.1)] at start
    exact start
  have exec := step.scalar rfl
  simp only [applyInstr, evalScalar, read, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at exec
  obtain ⟨_, rfl, vals, _, res⟩ := exec
  split at res
  · cases res
    simp [Rt.bindResult, Loop.get_set_self] at last
  · simp [Scalar.concrete, Option.bind_eq_some_iff] at res
    obtain ⟨v, addr, rfl⟩ := res
    simp [Rt.bindResult, Loop.get_set_self] at last
    subst v
    exact (Address.provenance addr).symm

structure Plan where
  head : String
  body : String
  exit : String
  base : String
  stop : String
  cur : String
  next : String
  init : Nat
  step : Nat

variable {w : Plan} {head body exit entry : Block}

def Plan.test (w : Plan) (b : Block) : Bool :=
  match b.body[b.body.length - 1]?, b.term with
  | some ⟨some flag, .icmp pred .ptr (.reg x) (.reg y)⟩, .cbr (.reg c) yes no =>
    x == w.cur && y == w.stop && flag == c && flag != x && flag != y &&
      match pred with
      | .eq => yes == w.exit && no == w.body
      | .ne => no == w.exit && yes == w.body
      | _ => false
  | _, _ => false

theorem test_sound {ty : Ty} {l : String}
    (ok : w.test b = true) (run : Run r b.body t)
    (jump : finish t ty b.term = some (.jump l)) :
    l = w.exit ∨ (l = w.body ∧ ∃ x y, t.get w.cur = some (.word x) ∧
      t.get w.stop = some (.word y) ∧ x ≠ y) := by
  unfold Plan.test at ok
  split at ok <;> try contradiction
  rename_i flag pred src dst c yes no hit term
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, left⟩, right⟩, arms⟩ := ok
  obtain ⟨a, u, _, mid, tail⟩ := atStep run hit
  rw [List.drop_eq_nil_of_le (by omega)] at tail
  cases tail
  have exec := mid.scalar rfl
  simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, evalScalar] at exec
  obtain ⟨x, hx, y, hy, out⟩ := exec
  have gx := (mid.frame w.cur (by simpa using left)).trans hx
  have gy := (mid.frame w.stop (by simpa using right)).trans hy
  rw [term] at jump
  cases x <;> cases y <;> simp at out <;> subst t <;>
    simp [finish, controlWord, maskU, evalVal, evalScalar, Rt.bindResult, Loop.get_set_self, Scalar.concrete] at jump
  rename_i x y
  cases pred <;> simp [comparePtr, bne_iff_ne] at arms jump <;>
    obtain ⟨rfl, rfl⟩ := arms <;> by_cases h : x = y <;> simp [h] at jump
  all_goals first | exact .inl jump.symm | exact .inr ⟨jump.symm, x, y, gx, gy, h⟩

def Plan.stride (w : Plan) (xs : List Stmt) : Bool :=
  match xs[w.step]? with
  | some ⟨some out, .gep elem (.reg src) [⟨_, .int _ n⟩]⟩ =>
    decide (n * (allocSize elem : Int) = 1) && src == w.cur && out == w.next &&
      kept src (xs.take w.step) && kept out (xs.drop (w.step+1)) && kept w.stop xs
  | _ => false

theorem stride_sound {x y : Word} (ok : w.stride xs = true) (run : Run r xs t)
    (get : r.get w.cur = some (.word x)) (stop : r.get w.stop = some (.word y))
    (same : blockOf x = blockOf y) (ne : x ≠ y) :
    ∃ q, t.get w.next = some (.word q) ∧ t.get w.stop = some (.word y) ∧
      blockOf q = blockOf y ∧ distance q y < distance x y := by
  unfold Plan.stride at ok
  split at ok <;> try contradiction
  rename_i out elem src ty lit n hit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨unit, rfl⟩, rfl⟩, cp⟩, keep⟩, last⟩ := ok
  obtain ⟨a, u, pre, mid, post⟩ := atStep run hit
  obtain ⟨q, addr, val⟩ := gepStep (y := mask ty.bits n) (mid.scalar rfl)
    ((kept_sound pre cp).trans get) rfl
  exact ⟨q, (kept_sound post keep).trans val, (kept_sound run last).trans stop,
    (Address.provenance addr).trans same, unit_drop addr unit same ne⟩

def goes (dst : String) : Term → Bool
  | .br label => label == dst
  | _ => false

theorem goes_sound {l dst : String} {term : Term} {ty : Ty}
    (ok : goes dst term = true) (run : finish r ty term = some (.jump l)) :
    l = dst := by
  cases term <;> simp [goes, finish] at ok run
  exact run.symm.trans ok

def budget (head body exit : Block) (n : Nat) :=
  exit.body.length + 1 + (head.body.length + body.body.length + 2) * (n+1)

def atLabel (fn : Fn) (l : String) (b : Block) :=
  fn.blocks.find? (·.label == l) = some b

def Compatible (r : Rt) (src stop : String) (n : Nat) :=
  ∀ x y, r.get src = some (.word x) → r.get stop = some (.word y) →
    blockOf x = blockOf y ∧ distance x y ≤ n

theorem traverse {n : Nat} {src p : String}
    (hh : atLabel fn w.head head) (hb : atLabel fn w.body body) (he : atLabel fn w.exit exit)
    (test : w.test head = true) (stable : kept w.stop head.body = true)
    (step : w.stride body.body = true) (back : goes w.head body.term = true)
    (copy : copies body.label w.next w.cur head.body = true)
    (done : SSA.targets exit.term = [])
    (initial : copies p src w.cur head.body = true)
    (bound : Compatible r src w.stop n) :
    Within (budget head body exit n) (.running ⟨fn, head, r.arrive p⟩) := by
  induction n using Nat.strongRecOn generalizing p src r with
  | ind n ih =>
    have cost : budget head body exit n =
        exit.body.length + 1 + (head.body.length + body.body.length + 2) * n +
          (head.body.length + body.body.length + 2) := by
      simp [budget, Nat.mul_succ, Nat.add_assoc]
    apply within_block (by omega)
    intro t trace l jump target hit
    rcases test_sound test trace jump with rfl | ⟨rfl, x, y, get, last, ne⟩
    · cases Option.some.inj (hit.symm.trans he)
      apply within_block (by omega)
      intro u _ l run
      have mem := SSA.jump run
      simp [done] at mem
    · cases Option.some.inj (hit.symm.trans hb)
      have start := (copies_sound trace initial).symm.trans get
      have stop : r.get w.stop = some (.word y) := (kept_sound trace stable).symm.trans last
      obtain ⟨same, le⟩ := bound x y start stop
      apply within_block (by omega)
      intro u steps dst out next found
      rw [goes_sound back out] at found
      cases Option.some.inj (found.symm.trans hh)
      obtain ⟨q, val, keptEnd, block, drop⟩ := stride_sound step steps get last same ne
      have h : Compatible u w.next w.stop (n-1) := by
        intro i j a b
        rw [val] at a
        rw [keptEnd] at b
        cases a
        cases b
        exact ⟨block, by omega⟩
      apply (ih (n-1) (by omega) copy h).mono
      have eq : n - 1 + 1 = n := by omega
      rw [cost]
      unfold budget
      rw [eq]
      omega

def check (fn : Fn) (w : Plan) (limit : Nat) : Bool :=
  Cutpoint.internalBody fn &&
  (fn.blocks.find? (·.label == "entry")).any fun entry =>
  (fn.blocks.find? (·.label == w.head)).any fun head =>
  (fn.blocks.find? (·.label == w.body)).any fun body =>
  (fn.blocks.find? (·.label == w.exit)).any fun exit =>
    origin w.base w.stop w.init entry.body && goes w.head entry.term &&
    w.test head && kept w.stop head.body && w.stride body.body && goes w.head body.term &&
    copies body.label w.next w.cur head.body && (SSA.targets exit.term).isEmpty &&
    copies entry.label w.base w.cur head.body &&
    decide (budget head body exit (2^64) + entry.body.length + 1 ≤ limit)

theorem verified {limit : Nat} (ok : check fn w limit = true) :
    LoopBound.Verified fn limit := by
  unfold check at ok
  obtain ⟨inside, ok⟩ := Bool.and_eq_true_iff.mp ok
  cases start : fn.blocks.find? (·.label == "entry") with
  | none => simp [start] at ok
  | some entry =>
    cases h : fn.blocks.find? (·.label == w.head) with
    | none => simp [start, h] at ok
    | some head =>
      cases b : fn.blocks.find? (·.label == w.body) with
      | none => simp [start, h, b] at ok
      | some body =>
        cases e : fn.blocks.find? (·.label == w.exit) with
        | none => simp [start, h, b, e] at ok
        | some exit =>
          simp only [start, h, b, e, Option.any_some, Bool.and_eq_true, List.isEmpty_iff,
            decide_eq_true_eq] at ok
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨init, first⟩, test⟩, keep⟩, step⟩, back⟩, copy⟩, done⟩, beginCopy⟩, le⟩ := ok
          apply verified_of_within inside start
          intro args rt
          apply within_block (by omega)
          intro t run l jump dst found
          rw [goes_sound first jump] at found
          cases Option.some.inj (found.symm.trans h)
          have inv : Compatible t w.base w.stop (2^64) :=
            fun x y a b => ⟨origin_sound run init a b, Nat.le_of_lt (distance_lt x y)⟩
          exact (traverse h b e test keep step back copy done beginCopy inv).mono (by omega)

end Walk

end Linear

namespace Sentinel

/-- A private byte span with its first zero at displacement n. The GEP
executes even on exit, so its destination must also be admitted. -/
def successor (x : Word) := ptrOf (blockOf x) (ofsOf x + 1)

def byte (m : Mem) (priv : List Nat) (x : Word) : Option Nat :=
  if (blockOf x != 0 && priv.contains (blockOf x)) ∧ ofsOf x + 1 < 2^64 ∧
      gepOf m (.i 8) x { mem := m } [⟨.i 64, .int 64 1⟩] = some (successor x) ∧
      m.hasPoison (blockOf x) (ofsOf x) 1 = false
  then (m.loadLE (blockOf x) (ofsOf x) 1).map (maskU 8) else none

def terminated (m : Mem) (priv : List Nat) (x : Word) : Nat → Bool
  | 0 => byte m priv x == some 0
  | n+1 => (byte m priv x).any (· != 0) && terminated m priv (successor x) n

structure Plan where
  head : String
  exit : String
  base : String
  cur : String
  val : String
  test : String
  inc : String

def Plan.block (w : Plan) : Block :=
  ⟨w.head, [
    ⟨some w.cur, .phi .ptr [(.reg w.base, "entry"), (.reg w.inc, w.head)]⟩,
    ⟨some w.val, .load (.i 8) (.reg w.cur) 0⟩,
    ⟨some w.test, .icmp .eq 8 (.reg w.val) (.int 8 0)⟩,
    ⟨some w.inc, .gep (.i 8) (.reg w.cur) [⟨.i 64, .int 64 1⟩]⟩],
    .cbr (.reg w.test) w.exit w.head⟩

variable {fn : Fn} {w : Plan} {x v : Word} {r : Rt}

private theorem readByte (h : byte r.mem r.privateBlocks x = some v) :
    (blockOf x != 0 && r.privateBlocks.contains (blockOf x)) = true ∧
    (∃ a, r.mem.loadLE (blockOf x) (ofsOf x) 1 = some a ∧
      r.mem.hasPoison (blockOf x) (ofsOf x) 1 = false ∧ maskU 8 a = v) ∧
    ∀ t : Rt, gepOf r.mem (.i 8) x t [⟨.i 64, .int 64 1⟩] = some (successor x) := by
  unfold byte at h
  split at h <;> try contradiction
  rename_i valid
  obtain ⟨priv, lt, ok, clean⟩ := valid
  obtain ⟨a, get, eq⟩ := Option.map_eq_some_iff.mp h
  refine ⟨priv, ⟨a, get, clean, eq⟩, fun t => ?_⟩
  rw [Address.gepOf_eq] at ok ⊢
  exact ok

def Incoming (w : Plan) (r : Rt) (x : Word) : Prop :=
  (r.pred = "entry" ∧ r.phiSource.get w.base = some (.word x)) ∨
  (r.pred = w.head ∧ r.phiSource.get w.inc = some (.word x))

def Plan.fresh (w : Plan) :=
  w.head ≠ "entry" ∧ w.cur ≠ w.val ∧ w.cur ≠ w.test ∧ w.test ≠ w.inc

private theorem advanceByte {src dst : String} {q y : Word} {steps : List GepStep}
    (addr : r.get src = some (.word x))
    (indices : (steps.mapM fun i => evalScalar r i.ty.bits i.value) = some [.word y])
    (step : gepOf r.mem (.i 8) x r steps = some q) :
    applyInstr r (some dst) (.gep (.i 8) (.reg src) steps) =
      some (r.set dst (.word q)) := by
  simp only [applyInstr, show evalScalar r 64 (.reg src) = some (.word x) from addr,
    indices, Option.bind_eq_bind, Option.bind_some]
  have good : ([Scalar.word y].contains .poison) = false := rfl
  simp [good, show (Scalar.word x == Scalar.poison) = false from rfl, Scalar.concrete, step, Rt.bindResult]

private theorem iteration
    (lookup : fn.blocks.find? (·.label == w.head) = some w.block)
    (fresh : w.fresh) (input : Incoming w r x)
    (h : byte r.mem r.privateBlocks x = some v) :
    ∃ t, Loop.visit fn w.head r = some (.goto (if v = 0 then w.exit else w.head) t) ∧
      Incoming w t (successor x) ∧ t.mem = r.mem ∧ t.privateBlocks = r.privateBlocks := by
  obtain ⟨priv, ⟨a, get, clean, rfl⟩, gep⟩ := readByte h
  obtain ⟨ne, cv, ct, ti⟩ := fresh
  let u := { r.set w.cur (.word x) with phiRegs := some r.phiSource.regs }
  let b := u.set w.val (.word (maskU 8 a))
  let c := b.set w.test (.word (if maskU 8 a = 0 then 1 else 0))
  let d := c.set w.inc (.word (successor x))
  have phi : applyInstr r (some w.cur)
      (.phi .ptr [(.reg w.base, "entry"), (.reg w.inc, w.head)]) = some u := by
    rcases input with ⟨p, val⟩ | ⟨p, val⟩ <;>
      simp [applyInstr, p, Ne.symm ne, evalScalar, val, u, Rt.bindResult]
  have cur : u.get w.cur = some (.word x) := Loop.get_set_self r w.cur (.word x)
  have localPtr : privatePtr u (.reg w.cur) = true := by
    simp only [privatePtr, evalVal, evalScalar, cur, Option.bind_some, Scalar.concrete]
    exact priv
  have load : applyInstr u (some w.val) (.load (.i 8) (.reg w.cur) 0) = some b := by
    change u.mem.loadLE (blockOf x) (ofsOf x) (typeSize (.i 8)) = some a at get
    change u.mem.hasPoison (blockOf x) (ofsOf x) (typeSize (.i 8)) = false at clean
    simp only [applyInstr, evalVal, evalScalar, cur, Scalar.concrete, Option.bind_eq_bind,
      Option.bind_some, get, clean, Bool.false_eq_true, ↓reduceIte]
    rfl
  have cmp : applyInstr b (some w.test) (.icmp .eq 8 (.reg w.val) (.int 8 0)) = some c := by
    have value : b.get w.val = some (.word (maskU 8 a)) := Loop.get_set_self ..
    simp only [applyInstr, evalScalar, value, Option.bind_eq_bind, Option.bind_some]
    change some (b.set w.test (.word (if (maskU 8 (maskU 8 a) == 0) then 1 else 0))) = _
    simp [c, maskU]
    rfl
  have addr : c.get w.cur = some (.word x) := by
    exact (Loop.get_set_ne _ _ ct).trans ((Loop.get_set_ne _ _ cv).trans cur)
  have inc : applyInstr c (some w.inc) (.gep (.i 8) (.reg w.cur) [⟨.i 64, .int 64 1⟩]) =
      some d := by
    apply advanceByte (q := successor x) (y := mask 64 1) addr rfl
    rw [show c.mem = r.mem from rfl]
    exact gep c
  have run : runInternal r w.block.body = some d := by
    simp only [Plan.block, runInternal, internal, localPtr, guard, phi, load, cmp, inc,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, ↓reduceIte]
  refine ⟨d.arrive w.head, ?_, Or.inr ⟨rfl, Loop.get_set_self c w.inc (.word (successor x))⟩, rfl, rfl⟩
  rw [Loop.visit_body lookup rfl run]
  have cond : d.get w.test = some (.word (if maskU 8 a = 0 then 1 else 0)) :=
    (Loop.get_set_ne c (.word (successor x)) ti).trans (Loop.get_set_self ..)
  have read : controlWord d 1 (.reg w.test) = some (if maskU 8 a = 0 then 1 else 0) :=
    controlWord_of_lt (by simp [evalVal, evalScalar, cond, Scalar.concrete])
      (by split <;> decide)
  by_cases zero : maskU 8 a = 0 <;>
    simp [Plan.block, finish, read, zero]

private theorem walk {n : Nat}
    (lookup : fn.blocks.find? (·.label == w.head) = some w.block)
    (fresh : w.fresh) (input : Incoming w r x)
    (layout : terminated r.mem r.privateBlocks x n = true) :
    ∃ t, Loop.Reaches fn w.head r w.exit t ∧
      ∀ fuel, runLocalFrame fn (fuel + n + 1) r w.head = runLocalFrame fn fuel t w.exit := by
  induction n generalizing r x with
  | zero =>
    have z := beq_iff_eq.mp (show (byte r.mem r.privateBlocks x == some 0) = true from layout)
    obtain ⟨t, visit, _⟩ := iteration lookup fresh input z
    rw [ite_eq_left rfl] at visit
    exact ⟨t, .edge visit, fun fuel => by rw [Loop.run_succ, visit]; rfl⟩
  | succ n ih =>
    simp only [terminated, Bool.and_eq_true, Option.any_eq_true, bne_iff_ne] at layout
    obtain ⟨⟨v, read, ne⟩, rest⟩ := layout
    obtain ⟨t, visit, next, mem, priv⟩ := iteration lookup fresh input read
    rw [ite_eq_right ne] at visit
    rw [← mem, ← priv] at rest
    obtain ⟨u, path, replay⟩ := ih next rest
    exact ⟨u, .step visit path, fun fuel => by rw [Loop.run_succ, visit]; exact replay fuel⟩

/-- The private evaluator actually reaches the exit. Exactly one entry
visit and n+1 loop visits precede the arbitrary exit continuation. -/
def Verified (fn : Fn) (head exit : String) :=
  head ≠ exit ∧ ∀ x r n, terminated r.mem r.privateBlocks x n = true →
    ∃ t, Loop.Reaches fn "entry" (entryState fn [x] r) exit t ∧
      ∀ fuel, runLocalFrame fn (fuel + n + 2) (entryState fn [x] r) "entry" =
        runLocalFrame fn fuel t exit

theorem verified
    (arg : fn.params = [(w.base, .ptr)])
    (entry : fn.blocks.find? (·.label == "entry") = some ⟨"entry", [], .br w.head⟩)
    (lookup : fn.blocks.find? (·.label == w.head) = some w.block)
    (fresh : w.fresh) (distinct : w.head ≠ w.exit) : Verified fn w.head w.exit := by
  refine ⟨distinct, fun x r n layout => ?_⟩
  let a := entryState fn [x] r
  have visit : Loop.visit fn "entry" a = some (.goto w.head (a.arrive "entry")) := by
    rw [Loop.visit_body entry rfl (show runInternal a [] = some a from rfl)]
    rfl
  have input : Incoming w (a.arrive "entry") x := by
    left
    simp [a, entryState, Rt.arrive, Rt.phiSource, Rt.get, arg]
  obtain ⟨t, path, replay⟩ := walk lookup fresh input (n := n) layout
  refine ⟨t, .step visit path, fun fuel => ?_⟩
  rw [Loop.run_succ, visit]
  exact replay fuel

/-- Two comparisons (NUL or a requested byte) followed by a pointer return.
For a zero needle both comparisons observe exactly the same byte. -/
structure Search where
  scan : Plan
  arg : String
  needle : String
  second : String
  both : String

def Search.entry (s : Search) : Block :=
  ⟨"entry", [⟨some s.needle, .trunc 32 8 (.reg s.arg)⟩], .br s.scan.head⟩

def Search.body (s : Search) : Block :=
  let w := s.scan
  ⟨w.head, [
    ⟨some w.cur, .phi .ptr [(.reg w.base, "entry"), (.reg w.inc, w.head)]⟩,
    ⟨some w.val, .load (.i 8) (.reg w.cur) 0⟩,
    ⟨some w.test, .icmp .eq 8 (.reg w.val) (.int 8 0)⟩,
    ⟨some s.second, .icmp .eq 8 (.reg w.val) (.reg s.needle)⟩,
    ⟨some s.both, .binop .or {} 1 (.reg w.test) (.reg s.second)⟩,
    ⟨some w.inc, .gep (.i 8) (.reg w.cur) [⟨.i 64, .int 64 1⟩]⟩],
    .cbr (.reg s.both) w.exit w.head⟩

def Search.fresh (s : Search) : Prop :=
  let w := s.scan
  w.head ≠ "entry" ∧ w.base ≠ s.arg ∧
    [s.needle, w.base, w.cur, w.val, w.test, s.second, s.both, w.inc].Nodup

instance (s : Search) : Decidable s.fresh := by unfold Search.fresh; dsimp; infer_instance

def endPtr (x : Word) : Nat → Word
  | 0 => x
  | n+1 => endPtr (successor x) n

variable {s : Search}

private theorem findStep
    (lookup : fn.blocks.find? (·.label == s.scan.head) = some s.body)
    (fresh : s.fresh) (input : Incoming s.scan r x)
    (needle : r.get s.needle = some (.word 0))
    (h : byte r.mem r.privateBlocks x = some v) :
    ∃ t, Loop.visit fn s.scan.head r =
        some (.goto (if v = 0 then s.scan.exit else s.scan.head) t) ∧
      Incoming s.scan t (successor x) ∧ t.mem = r.mem ∧ t.privateBlocks = r.privateBlocks ∧
      t.get s.needle = some (.word 0) ∧ t.get s.scan.cur = some (.word x) := by
  let w := s.scan
  simp only [Search.fresh, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, and_true] at fresh
  obtain ⟨ne, _, ⟨_, nc, nv, nt, ns, nb, ni⟩, _, ⟨cv, ct, cs, cb, ci⟩,
    ⟨vt, _⟩, ⟨ts, _⟩, ⟨sb, _⟩, bi⟩ := fresh
  obtain ⟨priv, ⟨a, get, clean, rfl⟩, gep⟩ := readByte h
  let u := { r.set w.cur (.word x) with phiRegs := some r.phiSource.regs }
  let b := u.set w.val (.word (maskU 8 a))
  let c := b.set w.test (.word (if maskU 8 a = 0 then 1 else 0))
  have phi : applyInstr r (some w.cur)
      (.phi .ptr [(.reg w.base, "entry"), (.reg w.inc, w.head)]) = some u := by
    rcases input with ⟨p, val⟩ | ⟨p, val⟩ <;>
      simp [applyInstr, p, Ne.symm ne, evalScalar, val, w, u, Rt.bindResult]
  have cur : u.get w.cur = some (.word x) := Loop.get_set_self r w.cur (.word x)
  have localPtr : privatePtr u (.reg w.cur) = true := by
    simp only [privatePtr, evalVal, evalScalar, cur, Option.bind_some, Scalar.concrete]
    exact priv
  have load : applyInstr u (some w.val) (.load (.i 8) (.reg w.cur) 0) = some b := by
    change u.mem.loadLE (blockOf x) (ofsOf x) (typeSize (.i 8)) = some a at get
    change u.mem.hasPoison (blockOf x) (ofsOf x) (typeSize (.i 8)) = false at clean
    simp only [applyInstr, evalVal, evalScalar, cur, Scalar.concrete, Option.bind_eq_bind,
      Option.bind_some, get, clean, Bool.false_eq_true, ↓reduceIte]
    rfl
  have cmp : applyInstr b (some w.test) (.icmp .eq 8 (.reg w.val) (.int 8 0)) = some c := by
    have value : b.get w.val = some (.word (maskU 8 a)) := Loop.get_set_self ..
    simp only [applyInstr, evalScalar, value, Option.bind_eq_bind, Option.bind_some]
    change some (b.set w.test (.word (if (maskU 8 (maskU 8 a) == 0) then 1 else 0))) = _
    simp [c, maskU]
    rfl
  let flag := Scalar.word (if maskU 8 a = 0 then 1 else 0)
  let e := c.set s.second flag
  let o := e.set s.both flag
  let d := o.set w.inc (.word (successor x))
  have nc' : c.get s.needle = some (.word 0) :=
    (Loop.get_set_ne _ _ nt).trans ((Loop.get_set_ne _ _ nv).trans
      ((Loop.get_set_ne _ _ nc).trans needle))
  have cmp2 : applyInstr c (some s.second) (.icmp .eq 8 (.reg w.val) (.reg s.needle)) = some e := by
    have value : c.get w.val = some (.word (maskU 8 a)) :=
      (Loop.get_set_ne _ _ vt).trans (Loop.get_set_self ..)
    simp only [applyInstr, evalScalar, value, nc', Option.bind_eq_bind, Option.bind_some]
    change some (c.set s.second (.word (if (maskU 8 (maskU 8 a) == 0) then 1 else 0))) = _
    simp [e, flag, maskU]
    rfl
  have combine : applyInstr e (some s.both) (.binop .or {} 1 (.reg w.test) (.reg s.second)) =
      some o := by
    have one : e.get w.test = some flag := (Loop.get_set_ne _ _ ts).trans (Loop.get_set_self ..)
    have two : e.get s.second = some flag := Loop.get_set_self ..
    simp only [applyInstr, evalScalar, one, two, Option.bind_eq_bind, Option.bind_some]
    unfold o flag
    by_cases h : maskU 8 a = 0 <;> simp only [h, ↓reduceIte] <;> rfl
  have addr : o.get w.cur = some (.word x) :=
    (Loop.get_set_ne _ _ cb).trans ((Loop.get_set_ne _ _ cs).trans
      ((Loop.get_set_ne _ _ ct).trans ((Loop.get_set_ne _ _ cv).trans cur)))
  have inc : applyInstr o (some w.inc) (.gep (.i 8) (.reg w.cur) [⟨.i 64, .int 64 1⟩]) =
      some d := by
    apply advanceByte (q := successor x) (y := mask 64 1) addr rfl
    exact gep o
  have run : runInternal r s.body.body = some d := by
    dsimp only [Search.body]
    change runInternal r [⟨some w.cur, .phi .ptr [(.reg w.base, "entry"), (.reg w.inc, w.head)]⟩,
      ⟨some w.val, .load (.i 8) (.reg w.cur) 0⟩, ⟨some w.test, .icmp .eq 8 (.reg w.val) (.int 8 0)⟩,
      ⟨some s.second, .icmp .eq 8 (.reg w.val) (.reg s.needle)⟩,
      ⟨some s.both, .binop .or {} 1 (.reg w.test) (.reg s.second)⟩,
      ⟨some w.inc, .gep (.i 8) (.reg w.cur) [⟨.i 64, .int 64 1⟩]⟩] = _
    simp only [runInternal, internal, localPtr, guard, phi, load, cmp, cmp2, combine, inc,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, ↓reduceIte]
  refine ⟨d.arrive w.head, ?_, Or.inr ⟨rfl, Loop.get_set_self o w.inc (.word (successor x))⟩,
    rfl, rfl, ?_, (Loop.get_set_ne _ _ ci).trans addr⟩
  · rw [Loop.visit_body lookup rfl run]
    have cond : d.get s.both = some flag :=
      (Loop.get_set_ne o (.word (successor x)) bi.1).trans (Loop.get_set_self ..)
    by_cases zero : maskU 8 a = 0 <;>
      simp [Search.body, finish, controlWord, show maskU 1 0 = 0 from rfl,
        show maskU 1 1 = 1 from rfl, evalVal, evalScalar, cond, zero, Scalar.concrete, flag, w]
  · exact (Loop.get_set_ne _ _ ni).trans ((Loop.get_set_ne _ _ nb).trans
      ((Loop.get_set_ne _ _ ns).trans nc'))

private theorem findTail {n : Nat}
    (lookup : fn.blocks.find? (·.label == s.scan.head) = some s.body)
    (exit : fn.blocks.find? (·.label == s.scan.exit) =
      some ⟨s.scan.exit, [], .ret (some (.reg s.scan.cur))⟩)
    (fresh : s.fresh) (input : Incoming s.scan r x)
    (needle : r.get s.needle = some (.word 0))
    (layout : terminated r.mem r.privateBlocks x n = true) :
    runLocal fn (n+2) r s.scan.head = some (.word (endPtr x n)) := by
  induction n generalizing r x with
  | zero =>
    have z := beq_iff_eq.mp (show (byte r.mem r.privateBlocks x == some 0) = true from layout)
    obtain ⟨t, visit, _, _, _, _, get⟩ := findStep lookup fresh input needle z
    rw [ite_eq_left rfl] at visit
    unfold runLocal
    rw [Loop.run_succ, visit]
    change runLocal fn 1 t s.scan.exit = _
    simp [runLocal, runLocalFrame, exit, localTerm, runInternal, finish, evalScalar, get, endPtr, guard]
  | succ n ih =>
    simp only [terminated, Bool.and_eq_true, Option.any_eq_true, bne_iff_ne] at layout
    obtain ⟨⟨v, read, ne⟩, rest⟩ := layout
    obtain ⟨t, visit, more, mem, priv, keep, _⟩ := findStep lookup fresh input needle read
    rw [ite_eq_right ne] at visit
    rw [← mem, ← priv] at rest
    unfold runLocal
    rw [Loop.run_succ, visit]
    exact ih more keep rest

/-- Successful private completion at the first NUL, including the return
instruction. No assumption about a successful execution is needed. -/
theorem complete
    (args : fn.params = [(s.scan.base, .ptr), (s.arg, .i 32)])
    (entry : fn.blocks.find? (·.label == "entry") = some s.entry)
    (lookup : fn.blocks.find? (·.label == s.scan.head) = some s.body)
    (exit : fn.blocks.find? (·.label == s.scan.exit) =
      some ⟨s.scan.exit, [], .ret (some (.reg s.scan.cur))⟩)
    (fresh : s.fresh) (n : Nat) (layout : terminated r.mem r.privateBlocks x n = true) :
    runLocal fn (n+3) (entryState fn [x, 0] r) "entry" = some (.word (endPtr x n)) := by
  let a := entryState fn [x, 0] r
  let b := a.set s.needle (.word 0)
  have base : a.get s.scan.base = some (.word x) := by
    simp [a, entryState, Rt.arrive, Rt.get, args]
  have param : a.get s.arg = some (.word 0) := by
    simp [a, entryState, Rt.arrive, Rt.get, args, fresh.2.1]
  have visit : Loop.visit fn "entry" a = some (.goto s.scan.head (b.arrive "entry")) := by
    have run : runInternal a s.entry.body = some b := by
      simp only [Search.entry, runInternal, internal, guard, applyInstr, evalScalar,
        param, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ↓reduceIte]
      rfl
    rw [Loop.visit_body entry rfl run]
    rfl
  have diff : s.scan.base ≠ s.needle := by
    have h := fresh.2.2
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    exact Ne.symm h.1.1
  have input : Incoming s.scan (b.arrive "entry") x :=
    Or.inl ⟨rfl, (Loop.get_set_ne _ _ diff).trans base⟩
  unfold runLocal
  rw [Loop.run_succ, visit]
  exact findTail lookup exit fresh input (Loop.get_set_self ..) layout

end Sentinel

theorem Linear.directEntry {fn : Fn} {a : Linear.Plan} {limit : Nat}
    (ok : Linear.tableOK fn a limit = true) : LoopBound.Direct.Entry fn limit := by
  obtain ⟨b, hit, init⟩ := Linear.tableWithin ok
  exact fun args rt => ⟨_, by simp [enter, hit], init args rt⟩

end Solver.Certificate.InductiveBound
