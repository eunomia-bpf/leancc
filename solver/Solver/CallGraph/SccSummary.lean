import Solver.Llvm.Semantics
import Solver.CallGraph.Match
import Solver.CallGraph.IndirectTarget

namespace Solver.CallGraph
open Solver.Core

/-- Ranks increase from callees to callers. Within a rank only strictly
shorter prefixes may be used, even for a singleton self-loop. -/
theorem bottomUp {I : Type} (rank : I → Nat) (claim : I → Nat → Prop)
    (step : ∀ i n, (∀ j, rank j < rank i → ∀ m, claim j m) →
      (∀ j, rank j = rank i → ∀ m, m < n → claim j m) → claim i n) :
    ∀ i n, claim i n := by
  suffices ∀ r n i, rank i = r → claim i n from fun i n => this _ n i rfl
  intro r
  induction r using Nat.strongRecOn with
  | ind r lower =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n shorter =>
      intro i hi
      exact step i n (fun j h m => lower _ (hi ▸ h : rank j < r) m j rfl)
        (fun j h m hm => shorter m hm j (h.trans hi))

variable {P : Platform} {Input I : Type} {M : MachineSemantics P}

/-- All finite prefixes through n transitions. The last guarantee is
checked only if its destination is also in the prefix. -/
def Summary.Through (s : Summary P Input) (M : MachineSemantics P) (n : Nat) : Prop :=
  ∀ x init, (s.contract x init).pre init → s.rely x init →
    ∀ t u, Steps M init t u → t.length ≤ n →
      (s.contract x init).post u ∧ (s.contract x init).traceSafe t ∧
      (t.length < n → ∀ l v, M.step u l v → (s.contract x init).guarantee u v)

theorem Summary.complete {s : Summary P Input} (all : ∀ n, s.Through M n) :
    s.Valid M := by
  intro x init pre rely
  refine ⟨pre, ?_, ?_, ?_⟩
  · rintro u l v ⟨t, h⟩ edge
    exact (all (t.length + 1) x init pre rely t u h (by omega)).2.2 (by omega) l v edge
  · rintro u ⟨t, h⟩
    exact (all _ x init pre rely t u h (Nat.le_refl _)).1
  · intro t u h
    exact (all _ x init pre rely t u h (Nat.le_refl _)).2.1

/-- One unfolding of the body transformer must refine the proposed
summary. Lower components supply complete implementation proofs. -/
theorem close (rank : I → Nat) (spec : I → Summary P Input) (machine : I → MachineSemantics P)
    (unfoldBody : ∀ i n, (∀ j, rank j < rank i → (spec j).Valid (machine j)) →
      (∀ j, rank j = rank i → ∀ m, m < n → (spec j).Through (machine j) m) →
      (spec i).Through (machine i) n) : ∀ i, (spec i).Valid (machine i) :=
  fun i => Summary.complete (bottomUp rank (fun j => (spec j).Through (machine j))
    (fun j n prior => unfoldBody j n (fun k h => Summary.complete (prior k h))) i)

/-! Reflective instance for projected effects. An arbitrary return does
not imply a change to memory or a resource. An unresolved call still
needs a binding for every excluded effect. -/

inductive Effect where
  | result | write | resource
  deriving DecidableEq, Repr

inductive Site where
  | known (abi : Nat) (table : Table)
  | unknown (mayWrite mayChangeResource : Bool)

def Site.fallback (write resource : Bool) : List Effect :=
  [.result] ++ (if write then [.write] else []) ++ (if resource then [.resource] else [])

structure Row where
  /-- Digest of the unit and definition. The binding premise connects it
  to execution, independently of any source name. -/
  implementation : Nat
  rank : Nat
  abi : Nat
  direct : List Effect
  sites : List Site
  effects : List Effect

/-- Balanced by the producer. Each leaf checks its own key, so a bad pivot
can only cause a failed lookup. Subtrees can be replayed separately. -/
inductive Graph where
  | leaf (key : Nat) (row : Row)
  | fork (pivot : Nat) (left right : Graph)

def Graph.toList : Graph → List Row
  | .leaf _ r => [r]
  | .fork _ a b => a.toList ++ b.toList

def Graph.lookup (i : Nat) : Graph → Option Row
  | .leaf key r => if i == key then some r else none
  | .fork k a b => if i < k then a.lookup i else b.lookup i

theorem Graph.member {g : Graph} {i : Nat} {r : Row} (found : g.lookup i = some r) :
    r ∈ g.toList := by
  induction g with
  | leaf key row => simp [lookup] at found; simp [toList, found.2]
  | fork k a b left right =>
    simp only [lookup] at found
    simp only [toList, List.mem_append]
    split at found
    · exact .inl (left found)
    · exact .inr (right found)

def covers (xs ys : List Effect) : Bool := xs.all fun e => decide (e ∈ ys)

def checkSite (g : Graph) (r : Row) : Site → Bool
  | .unknown w c => covers (Site.fallback w c) r.effects
  | .known abi t => t.check && t.targets.all fun j =>
    match g.lookup j with
    | none => false
    | some b => (b.abi == abi && decide (b.rank ≤ r.rank)) && covers b.effects r.effects

def checkPart (g : Graph) (part : Graph) : Bool :=
  part.toList.all fun r => covers r.direct r.effects && r.sites.all (checkSite g r)

theorem combine {g a b : Graph} (k : Nat) (left : checkPart g a = true)
    (right : checkPart g b = true) : checkPart g (.fork k a b) = true := by
  simp only [checkPart, Graph.toList, List.all_append, Bool.and_eq_true]
  exact ⟨left, right⟩

def check (g : Graph) : Bool := checkPart g g

structure Observations where
  hit : Row → Table → Nat → Prop
  external : Row → Bool → Bool → Effect → Prop

def ExternalsBound (g : Graph) (obs : Observations) : Prop :=
  ∀ r ∈ g.toList, ∀ w c, Site.unknown w c ∈ r.sites →
    ∀ e, obs.external r w c e → e ∈ Site.fallback w c

/-- A finite call prefix ending at an observable effect. The local projection
overapproximates all control paths and can include any number of prior returns. -/
inductive Emits (g : Graph) (obs : Observations) : Row → Nat → Effect → Prop where
  | here {r e} : e ∈ r.direct → Emits g obs r 0 e
  | external {r w c e} : Site.unknown w c ∈ r.sites → obs.external r w c e → Emits g obs r 0 e
  | call {r abi t j b n e} : Site.known abi t ∈ r.sites → obs.hit r t j →
      g.lookup j = some b → Emits g obs b n e → Emits g obs r (n + 1) e

variable {g : Graph}

private theorem covered {xs ys : List Effect} (h : covers xs ys = true) :
    ∀ e ∈ xs, e ∈ ys :=
  fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)

theorem sound (ok : check g = true) {obs : Observations}
    (external : ExternalsBound g obs)
    (targets : ∀ r ∈ g.toList, ∀ abi t, Site.known abi t ∈ r.sites → t.check = true →
      ∀ j, obs.hit r t j → j ∈ t.targets) :
    ∀ r n, r ∈ g.toList → ∀ e, Emits g obs r n e → e ∈ r.effects := by
  apply bottomUp Row.rank
  intro r n prior shorter mem e run
  obtain ⟨own, calls⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r mem)
  cases run with
  | here h => exact covered own e h
  | external site h => exact covered (List.all_eq_true.mp calls _ site) e (external r mem _ _ site e h)
  | @call _ abi t j b m _ site target found nested =>
    have good := List.all_eq_true.mp calls _ site
    unfold checkSite at good
    obtain ⟨table, edges⟩ := Bool.and_eq_true_iff.mp good
    have edge := List.all_eq_true.mp edges j (targets r mem abi t site table j target)
    simp only [found, Bool.and_eq_true, decide_eq_true_eq] at edge
    have inGraph := Graph.member found
    apply covered edge.2
    rcases Nat.lt_or_eq_of_le edge.1.2 with lt | eq
    · exact prior b lt m inGraph e nested
    exact shorter b eq m (Nat.lt_succ_self _) inGraph e nested

/-- The observation can select an arbitrary region or resource. Its entry
value is universally quantified and no return value is constrained. -/
def frame {R : Type} (read : MachineState P → R) (value : R) : Contract P where
  pre s := read s = value
  post s := read s = value
  rely _ _ := True
  guarantee u v := read v = read u
  traceSafe _ := True

/-- The projection records actual calls independently of the proposed sets.
Each table can have its own selector, memory projection and ownership token. -/
def TablesBound (g : Graph) (M : MachineSemantics P) (init : MachineState P)
    (obs : Observations) : Prop :=
  ∀ r ∈ g.toList, ∀ abi t, Site.known abi t ∈ r.sites →
    ∃ read owns, ∃ actual : MachineState P → Option Nat, Binding M init t read owns ∧
      (∀ s j, Reachable M init s → actual s = some j →
        ∃ i, i < t.initial.length ∧ read s i = j) ∧
      ∀ j, obs.hit r t j → ∃ s, Reachable M init s ∧ actual s = some j

def Verified (g : Graph) : Prop :=
  ∀ {P : Platform} {R : Type} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → R) (obs : Observations) (r : Row) (e : Effect), r ∈ g.toList → e ∉ r.effects →
    AllAssumptionsHold [⟨"initializer, ownership and dispatch binding", .binaryBinding,
      TablesBound g M init obs⟩, ⟨"unresolved call effects", .softwareContract,
      ExternalsBound g obs⟩, ⟨"implementation and effect projection", .binaryBinding,
      ∀ s l u, Reachable M init s → M.step s l u → read u ≠ read s → ∃ n, Emits g obs r n e⟩] →
    ContractSatisfied M init (frame read (read init))

theorem verified (ok : check g = true) : Verified g := by
  intro P R M init read obs r e mem absent ledger
  have safe := sound ok (obs := obs) ledger.2.1 (by
    intro b hb abi t site table j taken
    obtain ⟨readSlot, owns, actual, bound, dispatch, occurs⟩ := ledger.1 b hb abi t site
    obtain ⟨s, hr, called⟩ := occurs j taken
    exact included table bound dispatch s j hr called)
  have same : ∀ s l u, Reachable M init s → M.step s l u → read u = read s := by
    intro s l u hr edge
    apply Classical.byContradiction
    intro h
    obtain ⟨n, emitted⟩ := ledger.2.2.1 s l u hr edge h
    exact absent (safe r n mem e emitted)
  refine ⟨rfl, same, ?_, fun _ _ _ => trivial⟩
  suffices ∀ s, Reachable M init s → Reachable M init s ∧ read s = read init from
    fun s h => (this s h).2
  apply Reachable.invariant_induction
  · exact ⟨.refl _, rfl⟩
  rintro s l u ⟨hr, ih⟩ edge
  exact ⟨hr.step edge, (same s l u hr edge).trans ih⟩


/-! Recursive control projection of a well-formed SSA definition. Other
functions are atomic imports. Unknown branches are nondeterministic. A block
has at most one self call and a continuation, both charged in the bound. -/
namespace Ranked
open Klean.Llvm

/-- The projected input n is the unsigned value, the nonnegative distance
to the first signed value above last, or the indicator of a null argument.
Global values use symbolic non-null addresses. -/
inductive Measure where
  | unsigned
  | distance (last : Nat)
  | isNull
  | nonNull
  | fieldGap
  | guardedGap
  | fieldArgument (baseArg : Nat)
  deriving BEq

structure Spec where
  arg : Nat
  measure : Measure

structure Arc where
  dst : String
  positive : Bool := false
  back : Bool := false

inductive Update where
  | dec
  | shift (bits : Nat)
  | clear

def Update.apply (n : Nat) : Update → Nat
  | .dec => n - 1
  | .shift k => n / 2 ^ k
  | .clear => 0

structure Node where
  label : String
  call : Option Update
  edges : List Arc

structure Loop where
  header : String
  latch : String
  count : Nat

structure Code where
  nodes : List Node
  ticks : Nat

private def rhs (f : Fn) (v : Val) : Option Instr := do
  let .reg r := v | none
  f.blocks.findSome? fun b => (b.body.find? (·.result == some r)).map Stmt.body

-- An entry guard can bypass the field comparison. In that case require
-- a single predecessor for the comparison as well as the reset.
private def resetGuard (f : Fn) (s : Spec) : Option (Block × Block) := do
  let some entry := f.blocks.head? | none
  guard (entry.label == "entry")
  if s.measure == .guardedGap then
    let .cbr _ skip label := entry.term | none
    guard (skip != label && label != "entry")
    let b ← f.blocks.find? (·.label == label)
    return (entry, b)
  return (entry, entry)

private def resetting : Measure → Bool
  | .fieldGap | .guardedGap | .fieldArgument _ => true
  | _ => false

-- A one-bit measure on two pointer fields of the same argument. On the
-- unequal arm the caller copies the second field into the first, then
-- immediately re-enters on the same base. As with a counted phi, this is
-- a projection of sequential execution: the two fields must be stable
-- between the reads, the reset, and the child entry reads.
private def fieldPair (f : Fn) (s : Spec) : Option (Val × Val × Val × String) := do
  let (base, .ptr) ← f.params[s.arg]? | none
  let (entry, b) ← resetGuard f s
  let .cbr cond equal different := b.term | none
  guard (equal != different && different != "entry")
  let .icmp .eq .ptr left right ← rhs f cond | none
  let .load .ptr dst _ ← rhs f left | none
  let parent ← match s.measure with
    | .fieldArgument j => do
      let (p, .ptr) ← f.params[j]? | none
      guard (right == .reg base)
      pure p
    | _ => pure base
  let offset := fun v => do
    let .gep (.i 8) (.reg x) [⟨.i 64, .int 64 k⟩] ← rhs f v | none
    guard (x == parent && 0 ≤ k && k < 2^63)
    return k
  let i ← offset dst
  unless s.measure matches .fieldArgument _ do
    let .load .ptr src _ ← rhs f right | none
    let j ← offset src
    guard (i + 8 ≤ j || j + 8 ≤ i)
  for st in entry.body ++ b.body do
    match st.body with
    | .call .. | .extram .. => none
    | .store _ ptr _ _ =>
      let .alloca .. ← rhs f ptr | none
    | _ => pure ()
  if s.measure matches .fieldArgument _ then return (cond, dst, left, different)
  return (cond, dst, right, different)

-- Match the branch and the actual argument against the same typed parameter.
private def guardArm (f : Fn) (s : Spec) (v : Val) : Option Bool := do
  let (x, ty) ← f.params[s.arg]?
  if resetting s.measure then
    let (cond, _, _, _) ← fieldPair f s
    guard (v == cond)
    return false
  let .icmp p t (.reg y) k ← rhs f v | none
  guard (x == y)
  match s.measure, ty, t, p, k with
  | .unsigned, .i w, .int u, .eq, .int _ 0 => guard (w == u); return false
  | .unsigned, .i w, .int u, .ne, .int _ 0 => guard (w == u); return true
  | .unsigned, .i w, .int u, .ugt, .int _ a => guard (w == u && a ≥ 0); return true
  | .unsigned, .i w, .int u, .slt, .int _ 1 => guard (w == u && 1 < w); return false
  | .nonNull, .ptr, .ptr, .eq, .null => return false
  | .distance d, .i w, .int u, .sgt, .int _ a =>
    guard (w == u && a == d && d + 1 < 2 ^ (w - 1)); return false
  | .isNull, .ptr, .ptr, .eq, .null => return true
  | _, _, _, _, _ => none

private def update (f : Fn) (s : Spec) (a : Val) : Option Update := do
  let (x, ty) ← f.params[s.arg]?
  if let .null := a then
    let .ptr := ty | none
    guard (s.measure == .nonNull)
    return .clear
  if let .glob _ := a then
    let .ptr := ty | none
    guard (s.measure == .isNull)
    return .clear
  let .binop op _ w (.reg y) (.int _ k) ← rhs f a | none
  let .i t := ty | none
  guard (t == w && x == y)
  match s.measure, op with
  | .unsigned, .add => guard (k == -1); return .dec
  | .unsigned, .sub => guard (k == 1); return .dec
  | .unsigned, .lshr => guard (0 < k && k < w); return .shift k.toNat
  | .distance _, .add => guard (k == 1); return .dec
  | _, _ => none

-- A zero-start phi and a unit increment tested on the latch. The forward
-- order check below also prevents reinitializing the phi inside the loop.
private def counted (f : Fn) (l : Loop) : Bool := Option.isSome do
  let h ← f.blocks.find? (·.label == l.header)
  let b ← f.blocks.find? (·.label == l.latch)
  let .cbr v exit dst := b.term | none
  guard (exit != dst && l.header != "entry")
  let .icmp pred (.int w) (.reg inc) bound ← rhs f v | none
  match pred, bound with
  | .eq, .int _ n =>
    guard (dst == l.header && n == l.count && 0 < l.count && l.count < 2 ^ w)
  | .ult, _ =>
    -- Even a changing unsigned limit is at most 2^w - 1. From zero the
    -- increment cannot wrap before that value fails the strict test.
    guard (exit == l.header && 0 < w && w ≤ 64 && l.count + 1 == 2 ^ w)
  | _, _ => none
  let .binop .add _ u (.reg idx) (.int _ 1) ← rhs f (.reg inc) | none
  let .phi (.i t) pairs ← rhs f (.reg idx) | none
  guard (w == u && w == t && h.body.any (·.result == some idx) &&
    b.body.any (·.result == some inc) && pairs.length == 2 &&
    pairs.contains (.reg inc, l.latch) &&
    pairs.any (fun (a, pred) => (a == .int w 0 || a == .int 64 0) && pred != l.latch))
  return ()

def project (f : Fn) (s : Spec) (loop : Option Loop) : Option Code := do
  guard (f.blocks.any (·.label == "entry"))
  if let some l := loop then guard (counted f l)
  let reset ← if resetting s.measure then (fieldPair f s).map some else some none
  let nodes ← f.blocks.mapM fun b => do
    let mut call := none
    let mut prev := none
    for st in b.body do
      if let .call c := st.body then
        if !(c.callee matches .fn _) then
          guard (s.measure == .guardedGap && (c.callee matches .indirect _))
        if c.callee == .fn f.name then
          guard call.isNone
          let arg ← c.args[s.arg]?
          if let some (_, dst, val, target) := reset then
            let (base, _) ← f.params[s.arg]?
            guard (b.label == target)
            if let .fieldArgument j := s.measure then
              let (p, _) ← f.params[j]?
              guard (arg == val && c.args[j]? == some (.reg p))
            else
              let some (.store .ptr ptr v _) := prev | none
              guard (arg == .reg base && ptr == dst && v == val)
            call := some .clear
          else
            call := some (← update f s arg)
      if let some (_, dst, val, target) := reset then
        if b.label == target && call.isNone then
          match st.body with
          | .call .. | .extram .. => none
          | .store .ptr ptr v _ =>
            guard (!(s.measure matches .fieldArgument _) && ptr == dst && v == val)
          | .store .. => none
          | _ => pure ()
      prev := some st.body
    let edges ← match b.term with
      | .br dst => pure [Arc.mk dst false false]
      | .cbr v yes no =>
        let arm := guardArm f s v
        let back := fun dst => loop.any fun l => l.latch == b.label && l.header == dst
        pure [⟨yes, arm == some true, back yes⟩, ⟨no, arm == some false, back no⟩]
      | .switch _ d cases => pure ((d :: cases.map Case.target).map (⟨·, false, false⟩))
      | .ret _ | .unreachable => pure []
      | _ => none
    if let some (_, _, _, target) := reset then
      let (_, test) ← resetGuard f s
      guard (edges.all (·.dst != "entry"))
      guard (b.label == "entry" || edges.all (·.dst != test.label))
      guard (b.label == test.label || edges.all (·.dst != target))
    return Node.mk b.label call edges
  return ⟨nodes, (loop.map (·.count - 1)).getD 0⟩

structure Cert where
  positive : List String
  order : List String

def Cert.pos (c : Cert) (b : String) := c.positive.contains b
def Cert.index (c : Cert) (b : String) := c.order.idxOf b

def check (p : Code) (c : Cert) (steps : Bool) : Bool :=
  !c.pos "entry" && p.nodes.any (·.call.isSome) && p.nodes.all fun b =>
    (match b.call with
     | none => true
     | some (.shift k) => c.pos b.label && 0 < k
     | some _ => c.pos b.label) &&
    b.edges.all fun e =>
      decide (c.pos e.dst = true → (c.pos b.label || e.positive) = true) &&
      (!steps || e.back || c.index e.dst < c.index b.label)

structure Frame where
  label : String
  n : Nat
  ticks : Nat

def entry (p : Code) (n : Nat) : Frame := ⟨"entry", n, p.ticks⟩

/-- A projected block can spawn a child and then resume along one CFG edge.
The edge predicate does not consult the certificate. -/
inductive Edge (p : Code) : Frame → Bool → Frame → Prop where
  | cfg {b : Node} {e : Arc} {n k} : b ∈ p.nodes → e ∈ b.edges →
      (e.positive → 0 < n) → (e.back → 0 < k) →
      Edge p ⟨b.label, n, k⟩ false ⟨e.dst, n, if e.back then k - 1 else k⟩
  | call {b : Node} {op : Update} {n k} : b ∈ p.nodes → b.call = some op →
      Edge p ⟨b.label, n, k⟩ true (entry p (op.apply n))

def Valid (p : Code) (c : Cert) (x : Frame) : Prop :=
  (c.pos x.label → 0 < x.n) ∧ x.ticks ≤ p.ticks

def rank (p : Code) (c : Cert) (x : Frame) : Nat :=
  (x.n * (p.ticks + 1) + x.ticks) * (c.order.length + 1) + c.index x.label

variable {p : Code} {c : Cert} {steps : Bool}

theorem decrease (ok : check p c steps = true) {x y : Frame} {nested}
    (hx : Valid p c x) (edge : Edge p x nested y) :
    Valid p c y ∧ y.n + nested.toNat ≤ x.n ∧ (steps → rank p c y < rank p c x) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at ok
  have lex {a b i j w : Nat} (h : a < b) (hi : i ≤ w) :
      a * (w + 1) + i < b * (w + 1) + j := by
    have h' := Nat.mul_le_mul_right (w + 1) h
    rw [Nat.succ_mul] at h'
    omega
  cases edge with
  | @cfg b e n k mem hit guardOK tick =>
    have he := (ok.2 b mem).2 e hit
    have pos := of_decide_eq_true he.1
    simp only [Valid, rank, show false.toNat = 0 from rfl] at hx ⊢
    refine ⟨⟨fun h => ?_, by split <;> omega⟩, by omega, fun hs => ?_⟩
    · rcases Bool.or_eq_true_iff.mp (pos h) with h' | h'
      · exact hx.1 h'
      · exact guardOK h'
    · split
      · apply lex _ (List.idxOf_le_length ..)
        have := tick (by assumption)
        omega
      · have hi := he.2
        simp_all only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.false_eq_true,
          Bool.true_eq_false, false_or]
        omega
  | @call b op n k mem hit =>
    have good := (ok.2 b mem).1
    rw [hit] at good
    have lt : op.apply n < n := by
      cases op with
      | shift q =>
        obtain ⟨h, hq⟩ := Bool.and_eq_true_iff.mp good
        exact Nat.div_lt_self (hx.1 h) (Nat.one_lt_two_pow (Nat.ne_of_gt (of_decide_eq_true hq)))
      | dec =>
        have : 0 < n := hx.1 good
        simp only [Update.apply]; omega
      | clear => exact hx.1 good
    refine ⟨⟨fun h => ?_, Nat.le_refl _⟩, lt, fun _ => ?_⟩
    · exact absurd h (by simp [entry, ok.1.1])
    · apply lex _ (List.idxOf_le_length ..)
      exact lex lt (Nat.le_refl _)

inductive Path (p : Code) (x : Frame) : Nat → Frame → Prop where
  | start : Path p x 0 x
  | step {n y z b} : Path p x n y → Edge p y b z → Path p x (n + b.toNat) z

theorem depth (ok : check p c steps = true) (n m : Nat) (z : Frame)
    (path : Path p (entry p n) m z) : m + z.n ≤ n := by
  suffices Valid p c z ∧ m + z.n ≤ n from this.2
  induction path with
  | start =>
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    simp [Valid, entry, show c.pos "entry" = false by simpa using h]
  | step _ e ih =>
    obtain ⟨v, le, _⟩ := decrease ok ih.1 e
    exact ⟨v, by omega⟩

/-- Prefix size of the unfolded execution tree, including both the recursive
subtree and its continuation. A cut permits any unfinished prefix. -/
inductive Prefix (p : Code) : Frame → Nat → Prop where
  | cut {x} : Prefix p x 0
  | stop {x} : Prefix p x 1
  | one {x y a flag} : Edge p x flag y → Prefix p y a → Prefix p x (a + 1)
  | both {x y z a b} : Edge p x true y → Prefix p y a →
      Edge p x false z → Prefix p z b → Prefix p x (a + b + 1)

theorem bound (ok : check p c true = true) (n m : Nat)
    (run : Prefix p (entry p n) m) : m < 2 ^ (rank p c (entry p n) + 1) := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have sub {x y : Frame} {flag k} (vx : Valid p c x) (e : Edge p x flag y)
      (ih : Valid p c y → k < 2 ^ (rank p c y + 1)) : k < 2 ^ rank p c x := by
    obtain ⟨v, _, decrease⟩ := decrease ok vx e
    exact Nat.lt_of_lt_of_le (ih v) (Nat.pow_le_pow_right (by decide) (decrease rfl))
  suffices ∀ x k, Prefix p x k → Valid p c x → k < 2 ^ (rank p c x + 1) from
    this _ _ run (by simp [Valid, entry, show c.pos "entry" = false by simpa using h])
  intro x k path
  induction path with
  | cut => exact fun _ => Nat.two_pow_pos _
  | stop => exact fun _ => Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  | one e _ ih =>
    intro vx
    have := sub vx e ih
    rw [Nat.pow_succ]
    omega
  | both left _ right _ ih jh =>
    intro vx
    have := sub vx left ih
    have := sub vx right jh
    rw [Nat.pow_succ]
    omega

/-- Collapse arbitrary intra-activation paths between recursive entries.
Well-foundedness excludes an infinite chain even when the control graph
contains local cycles for which no iteration bound was found. -/
def Nested (p : Code) (child parent : Nat) : Prop :=
  ∃ k, Path p (entry p parent) (k + 1) (entry p child)

theorem wellFounded (ok : check p c steps = true) : WellFounded (Nested p) := by
  apply Subrelation.wf _ Nat.lt_wfRel.wf
  rintro child parent ⟨k, path⟩
  have h := depth ok _ _ _ path
  change k + 1 + child ≤ parent at h
  change child < parent
  omega

def Verified (f : Fn) (s : Spec) (l : Option Loop) (c : Cert) (steps : Bool) : Prop :=
  ∃ p, project f s l = some p ∧ WellFounded (Nested p) ∧
    (∀ n m z, Path p (entry p n) m z → m + z.n ≤ n) ∧
    (steps → ∀ n m, Prefix p (entry p n) m → m < 2 ^ (rank p c (entry p n) + 1))

theorem verified {f s l} (ok : ((project f s l).any fun q => check q c steps) = true) :
    Verified f s l c steps := by
  cases h : project f s l with
  | none => simp [h] at ok
  | some q =>
    simp only [h, Option.any_some] at ok
    exact ⟨q, h, wellFounded ok, depth ok, fun hs => bound (hs ▸ ok)⟩

/-! Binding premise for execution. The projection treats every `@symbol`
argument as non-null. A real resolver may send an unresolved weak symbol to
zero, so the `isNull` rank applies to an execution only under `Bound`. -/

/-- The symbols passed to self calls in the ranked position. The `isNull`
measure is the only one whose reset depends on a symbol address. -/
def resetNames (f : Fn) (s : Spec) : List String :=
  if s.measure == .isNull then
    f.blocks.flatMap fun b => b.body.filterMap fun st => do
      let .call c := st.body | none
      guard (c.callee == .fn f.name)
      let .glob name ← c.args[s.arg]? | none
      some name
  else []

/-- Every required symbol is non-null under the resolver used by `evalVal`. -/
def Bound (globalAddr : String → Word) (f : Fn) (s : Spec) : Prop :=
  ∀ name ∈ resetNames f s, globalAddr name ≠ 0

instance (globalAddr f s) : Decidable (Bound globalAddr f s) :=
  inferInstanceAs (Decidable (∀ name ∈ resetNames f s, globalAddr name ≠ 0))

theorem symbolic_bound (f : Fn) (s : Spec) : Bound symbolicGlobal f s :=
  fun name _ => symbolicGlobal_ne_null name

/-- Under `Bound`, a self call that resets on a symbol passes a non-null word. -/
theorem reset_ne_null {f : Fn} {s : Spec} {b : Block} {st : Stmt} {c : Call} {name : String}
    (measure : s.measure = .isNull) (hb : b ∈ f.blocks) (hst : st ∈ b.body)
    (call : st.body = .call c) (self : (c.callee == .fn f.name) = true)
    (arg : c.args[s.arg]? = some (.glob name))
    {r : Rt} (bound : Bound r.globalAddr f s) {bits : Nat} {w : Word}
    (value : evalVal r bits (.glob name) = some w) : w ≠ 0 := by
  have mem : name ∈ resetNames f s := by
    have isNull : (s.measure == .isNull) = true := by rw [measure]; rfl
    simp only [resetNames, isNull, ite_true, List.mem_flatMap, List.mem_filterMap]
    exact ⟨b, hb, st, hst, by simp [call, self, arg, guard]⟩
  have same : r.globalAddr name = w := by
    simpa [evalVal, evalScalar, Scalar.concrete] using value
  exact same ▸ bound name mem

end Ranked

/-! Structural descent on a finite field graph. The graph is input data,
not a claim that arbitrary memory is acyclic. Its edges must cover the
loads at recursive arguments throughout execution, including across atomic
imports. A topological numbering is checked independently of the CFG. -/
namespace Structural
open Klean.Llvm

structure Node where
  label : String
  fields : List Nat
  successors : List String

abbrev Heap := List (Nat × Nat × Nat)

def ordered (heap : Heap) (keys : List Nat) : Bool :=
  heap.all fun (base, _, child) =>
    keys.contains base && decide (keys.idxOf child < keys.idxOf base)

-- Only direct loads at fixed byte offsets of the same formal parameter.
-- Reject ambiguous register definitions and unrepresented transfers.
private def field (f : Fn) (base : String) (arg : Val) : Option Nat := do
  let lookup := fun v => do
    let .reg r := v | none
    let [st] := (f.blocks.flatMap Block.body).filter (·.result == some r) | none
    return st.body
  let .load .ptr ptr _ ← lookup arg | none
  if ptr == .reg base then return 0
  let .gep (.i 8) (.reg x) [⟨.i 64, .int 64 k⟩] ← lookup ptr | none
  guard (x == base && 0 ≤ k && k < 2^63)
  return k.toNat

def project (f : Fn) (arg : Nat) : Option (List Node) := do
  let (base, .ptr) ← f.params[arg]? | none
  guard (f.blocks.any (·.label == "entry") &&
    !(f.blocks.flatMap Block.body).any (·.result == some base))
  f.blocks.mapM fun b => do
    let mut fields := []
    for st in b.body do
      match st.body with
      | .call a =>
        if a.callee == .fn f.name then
          fields := (← field f base (← a.args[arg]?)) :: fields
      | .store .. | .extram .. => none
      | _ => pure ()
    let ds ← match b.term with
      | .br d => pure [d]
      | .cbr _ t e => pure [t, e]
      | .switch _ d cs => pure (d :: cs.map Case.target)
      | .ret _ | .unreachable => pure []
      | _ => none
    return Node.mk b.label fields.reverse ds

def check (p : List Node) (order : List String) : Bool :=
  p.any (!·.fields.isEmpty) && p.all fun b =>
    decide (b.fields.length ≤ 2) &&
    b.successors.all fun d => decide (order.idxOf d < order.idxOf b.label)

abbrev Point := Nat × String

def Nested (p : List Node) (heap : Heap) (child parent : Nat) : Prop :=
  ∃ b ∈ p, ∃ k ∈ b.fields, (parent, k, child) ∈ heap

inductive Edge (p : List Node) (heap : Heap) : Point → Point → Prop where
  | cfg {a b d} : b ∈ p → d ∈ b.successors → Edge p heap (a, b.label) (a, d)
  | call {a b k x} : b ∈ p → k ∈ b.fields → (a, k, x) ∈ heap →
      Edge p heap (a, b.label) (x, "entry")

-- At most two nested subtrees and one continuation. Allow arbitrary
-- order and early cuts, overapproximating every such block execution.
inductive Prefix (p : List Node) (h : Heap) : Point → Nat → Prop where
  | cut {x} : Prefix p h x 0
  | stop {x} : Prefix p h x 1
  | one {x y a} : Edge p h x y → Prefix p h y a → Prefix p h x (a+1)
  | two {x y z a b} : Edge p h x y → Prefix p h y a → Edge p h x z → Prefix p h z b →
      Prefix p h x (a+b+1)
  | three {x y z w a b c} : Edge p h x y → Prefix p h y a → Edge p h x z → Prefix p h z b →
      Edge p h x w → Prefix p h w c → Prefix p h x (a+b+c+1)

def rank (keys : List Nat) (order : List String) (x : Point) :=
  keys.idxOf x.1 * (order.length + 1) + order.idxOf x.2

variable {p : List Node} {h : Heap} {keys : List Nat} {order : List String}

theorem wellFounded (ok : ordered h keys = true) : WellFounded (Nested p h) := by
  apply Subrelation.wf _ (measure (fun a => keys.idxOf a)).wf
  rintro x y ⟨_, _, _, _, edge⟩
  change keys.idxOf x < keys.idxOf y
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ edge)).2

theorem decrease (ok : ordered h keys = true) (cfg : check p order = true)
    {x y} (edge : Edge p h x y) : rank keys order y < rank keys order x := by
  cases edge with
  | cfg mem dst =>
    have good := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp cfg).2 _ mem)).2
    exact Nat.add_lt_add_left (of_decide_eq_true (List.all_eq_true.mp good _ dst)) _
  | @call a b k x _ _ hit =>
    have lt : keys.idxOf x < keys.idxOf a :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hit)).2
    have le := Nat.mul_le_mul_right (order.length + 1) lt
    rw [Nat.succ_mul] at le
    have : order.idxOf "entry" ≤ order.length := List.idxOf_le_length
    simp only [rank]
    omega

theorem bound (ok : ordered h keys = true) (cfg : check p order = true)
    {x m} (run : Prefix p h x m) : m < 3 ^ (rank keys order x + 1) := by
  have sub {a b n} (e : Edge p h a b) (ih : n < 3 ^ (rank keys order b + 1)) :
      n < 3 ^ rank keys order a :=
    Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (decrease ok cfg e))
  induction run with
  | cut => exact Nat.pow_pos (by decide)
  | stop => exact Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)
  | one e _ ih =>
    have := sub e ih
    rw [Nat.pow_succ]
    omega
  | two e _ f _ ih jh =>
    have := sub e ih
    have := sub f jh
    rw [Nat.pow_succ]
    omega
  | three e _ f _ g _ ih jh kh =>
    have := sub e ih
    have := sub f jh
    have := sub g kh
    rw [Nat.pow_succ]
    omega

def Verified (f : Fn) (arg : Nat) (order : List String) : Prop :=
  ∃ p, project f arg = some p ∧ check p order = true ∧
    ∀ h keys, ordered h keys = true → WellFounded (Nested p h) ∧
      ∀ x m, Prefix p h x m → m < 3 ^ (rank keys order x + 1)

theorem verified {f arg} (ok : ((project f arg).any fun p => check p order) = true) :
    Verified f arg order := by
  obtain ⟨p, projected, cfg⟩ := (Option.any_eq_true _ _).mp ok
  exact ⟨p, projected, cfg, fun _ _ ord => ⟨wellFounded ord, fun _ _ => bound ord cfg⟩⟩

/-- Cyclic local control does not rule out a bound on nested calls. -/
def DepthVerified (f : Fn) (arg : Nat) : Prop :=
  ∃ p, project f arg = some p ∧ p.any (!·.fields.isEmpty) = true ∧
    ∀ h keys, ordered h keys = true → WellFounded (Nested p h)

theorem depthVerified {f arg}
    (ok : ((project f arg).any fun p => p.any (!·.fields.isEmpty)) = true) :
    DepthVerified f arg := by
  obtain ⟨p, projected, calls⟩ := (Option.any_eq_true _ _).mp ok
  exact ⟨p, projected, calls, fun _ _ => wellFounded⟩

end Structural

end Solver.CallGraph
