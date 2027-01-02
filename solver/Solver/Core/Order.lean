import Solver.Core.Projection

/-! Reflective precedence certificates. Every machine step must have a
label-preserving representative. Histories are proof data only. -/
namespace Solver.EndToEnd.Order
open Solver.Core

variable {X A : Type} {P : Platform}
  (next : X → List (A × X)) (prior : A → List A) (required : X → List A)

/-- Check all prefixes, including terminal states. The history is stored
newest first. Exhaustion never counts as a successful leaf. -/
def check [BEq A] : Nat → X → List A → Bool
  | 0, _, _ => false
  | n+1, x, hist =>
    (required x).reverse.isSublist hist && (next x).all fun (a, y) =>
      (prior a).reverse.isSublist hist && check n y (a :: hist)

variable (M : MachineSemantics P) (init : MachineState P)
  (read : MachineState P → X) (start : X) (label : A → Label)

/-- The abstraction must cover every possible label between the same
endpoints, even when two actions have the same visible effect. -/
def coverage : Contract P where
  pre s := read s = start
  post _ := True
  rely _ _ := True
  guarantee s t := ∀ l, M.step s l t →
    ∃ a, (a, read t) ∈ next (read s) ∧ label a = l
  traceSafe _ := True

/-- Keep the action witnesses even for silent or indistinguishable labels. -/
inductive Walk (next : X → List (A × X)) (start : X) : List A → X → Prop where
  | nil : Walk next start [] start
  | snoc {xs x a y} : Walk next start xs x → (a, y) ∈ next x →
      Walk next start (xs ++ [a]) y

def contains (tr : Trace) (x : X) (events : List A) : Prop :=
  ∃ acts, Walk next start acts x ∧ acts.map label = tr ∧ events.Sublist acts

/-- The required events occur in order in the actual Core trace. The
prerequisites of the next event must already occur in its strict prefix. -/
def ordering : Contract P where
  pre s := read s = start
  post s := ∀ tr, Steps M init tr s → contains next start label tr (read s) (required (read s))
  rely _ _ := True
  guarantee _ _ := True
  traceSafe tr := ∀ s, Steps M init tr s → ∀ l t, M.step s l t →
    ∃ a, (a, read t) ∈ next (read s) ∧ label a = l ∧ contains next start label tr (read s) (prior a)

variable [BEq A] [LawfulBEq A]

theorem satisfied {n : Nat} (ok : check next prior required n start [] = true)
    (impl : ContractSatisfied M init (coverage next M read start label)) :
    ContractSatisfied M init (ordering next prior required M init read start label) := by
  have lift : ∀ {s tr t}, Reachable M init s → Steps M s tr t →
      ∀ k hist, check next prior required k (read s) hist = true →
      Walk next start hist.reverse (read s) →
      ∃ j ys, check next prior required j (read t) ys = true ∧
        Walk next start ys.reverse (read t) ∧
        ys.reverse.map label = hist.reverse.map label ++ tr := by
    intro s tr t hr path
    induction path with
    | refl => exact fun k hist h w => ⟨k, hist, h, w, by simp⟩
    | @step s u t l tr hs _ ih =>
      rintro (_ | k) hist pass walk
      · contradiction
      obtain ⟨a, mem, rfl⟩ := impl.stepGuar s l u hr hs l hs
      have edge := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 (a, read u) mem
      obtain ⟨j, ys, good, last, eq⟩ :=
        ih (hr.step hs) k (a :: hist) (Bool.and_eq_true_iff.mp edge).2
          (by simpa using walk.snoc mem)
      exact ⟨j, ys, good, last, by simpa using eq⟩
  have initial : check next prior required n (read init) [] = true := by
    rw [show read init = start from impl.initPre]
    exact ok
  have history : ∀ {tr s}, Steps M init tr s →
      ∃ k ys, check next prior required (k+1) (read s) ys = true ∧
        Walk next start ys.reverse (read s) ∧ ys.reverse.map label = tr := by
    intro tr s path
    have walk : Walk next start [] (read init) := by
      rw [show read init = start from impl.initPre]
      exact .nil
    obtain ⟨_|k, ys, pass, last, eq⟩ := lift (.refl _) path n [] initial walk
    · contradiction
    exact ⟨k, ys, pass, last, by simpa using eq⟩
  have priorEvents {xs ys : List A} (h : xs.reverse.isSublist ys = true) :
      xs.Sublist ys.reverse := by
    simpa using (List.isSublist_iff_sublist.mp h).reverse
  refine ⟨impl.initPre, fun _ _ _ _ _ => trivial, ?_, ?_⟩
  · intro s _ tr path
    obtain ⟨_, ys, pass, last, eqs⟩ := history path
    exact ⟨_, last, eqs, priorEvents (Bool.and_eq_true_iff.mp pass).1⟩
  · intro tr _ _ s path l t hs
    obtain ⟨_, ys, pass, last, eqs⟩ := history path
    obtain ⟨a, mem, eq⟩ := impl.stepGuar s l t ⟨_, path⟩ hs l hs
    have edge := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 (a, read t) mem
    exact ⟨a, mem, eq, _, last, eqs, priorEvents (Bool.and_eq_true_iff.mp edge).1⟩

end Solver.EndToEnd.Order

namespace Solver.EndToEnd
open Solver.Core

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}

/-- Intersection on a shared execution. The caller must respect both
rely relations. Neither trace obligation is lost during composition. -/
def joint (a b : Contract P) : Contract P where
  pre s := a.pre s ∧ b.pre s
  post s := a.post s ∧ b.post s
  rely s t := a.rely s t ∧ b.rely s t
  guarantee s t := a.guarantee s t ∧ b.guarantee s t
  traceSafe tr := a.traceSafe tr ∧ b.traceSafe tr

theorem joint_satisfied {a b : Contract P} :
    ContractSatisfied M init (joint a b) ↔
      ContractSatisfied M init a ∧ ContractSatisfied M init b := by
  constructor
  · intro h
    exact ⟨⟨h.initPre.1, fun s l t r e => (h.stepGuar s l t r e).1,
              fun s r => (h.reachPost s r).1, fun tr s path => (h.traceOk tr s path).1⟩,
           ⟨h.initPre.2, fun s l t r e => (h.stepGuar s l t r e).2,
              fun s r => (h.reachPost s r).2, fun tr s path => (h.traceOk tr s path).2⟩⟩
  · rintro ⟨x, y⟩
    exact ⟨⟨x.initPre, y.initPre⟩,
           fun s l t r e => ⟨x.stepGuar s l t r e, y.stepGuar s l t r e⟩,
           fun s r => ⟨x.reachPost s r, y.reachPost s r⟩,
           fun tr s path => ⟨x.traceOk tr s path, y.traceOk tr s path⟩⟩

/-- A caller expecting the combined contract can use separate proofs.
Dependencies are explicit, including any external device specification. -/
theorem dischargeJoint {a b : Contract P} {name : String} {deps rest : List Assumption}
    {goal : Prop}
    (caller : AllAssumptionsHold (requiresContract M init name (joint a b) :: rest) → goal)
    (left : AllAssumptionsHold deps → ContractSatisfied M init a)
    (right : AllAssumptionsHold deps → ContractSatisfied M init b) :
    AllAssumptionsHold (deps ++ rest) → goal :=
  dischargeWith caller (fun h => joint_satisfied.mpr ⟨left h, right h⟩)

end Solver.EndToEnd

/-! A label-preserving projection transports the entire contract, including
trace obligations. All implementation dependencies stay in the ledger. -/
namespace Solver.EndToEnd
open Solver.Core

variable {P Q : Platform} {M : MachineSemantics P} {N : MachineSemantics Q}
  {init : MachineState P} (f : MachineState P → MachineState Q)

def pullback (c : Contract Q) : Contract P where
  pre s := c.pre (f s)
  post s := c.post (f s)
  rely s t := c.rely (f s) (f t)
  guarantee s t := c.guarantee (f s) (f t)
  traceSafe := c.traceSafe

def PreservesSteps (M : MachineSemantics P) (N : MachineSemantics Q) : Prop :=
  ∀ ⦃s l t⦄, M.step s l t → N.step (f s) l (f t)

variable {f}

theorem PreservesSteps.trace (h : PreservesSteps f M N) {tr s}
    (run : Steps M init tr s) : Steps N (f init) tr (f s) := by
  induction run with
  | refl => exact .refl _
  | step first _ ih => exact .step (h first) ih

theorem PreservesSteps.reaches (h : PreservesSteps f M N) {s}
    (hr : Reachable M init s) : Reachable N (f init) (f s) :=
  hr.imp fun _ run => h.trace run

theorem PreservesSteps.satisfied (h : PreservesSteps f M N) {c : Contract Q}
    (impl : ContractSatisfied N (f init) c) : ContractSatisfied M init (pullback f c) where
  initPre := impl.initPre
  stepGuar _ _ _ hr step := impl.stepGuar _ _ _ (h.reaches hr) (h step)
  reachPost _ hr := impl.reachPost _ (h.reaches hr)
  traceOk _ _ run := impl.traceOk _ _ (h.trace run)

theorem PreservesSteps.discharge {name : String} {goal : Prop} {c : Contract Q}
    {deps rest : List Assumption} (h : PreservesSteps f M N)
    (caller : AllAssumptionsHold (requiresContract M init name (pullback f c) :: rest) → goal)
    (callee : AllAssumptionsHold deps → ContractSatisfied N (f init) c)
    (ledger : AllAssumptionsHold (deps ++ rest)) : goal :=
  dischargeWith caller (fun a => h.satisfied (callee a)) ledger

/-- Discharge an intersection across a projection. The local implementation
can observe information erased by the projection. Neither dependency list
is allowed to justify the other implementation. -/
theorem PreservesSteps.dischargeJoint {name : String} {goal : Prop}
    {outer : Contract Q} {inner : Contract P} {left right rest : List Assumption}
    (h : PreservesSteps f M N)
    (caller : AllAssumptionsHold
      (requiresContract M init name (joint (pullback f outer) inner) :: rest) → goal)
    (projected : AllAssumptionsHold left → ContractSatisfied N (f init) outer)
    (concrete : AllAssumptionsHold right → ContractSatisfied M init inner)
    (ledger : AllAssumptionsHold (left ++ (right ++ rest))) : goal := by
  refine h.discharge (name := name) (rest := right ++ rest) ?_ projected ledger
  intro a
  refine dischargeWith (name := name) (rest := rest) ?_ concrete a.2
  intro b
  exact caller ⟨joint_satisfied.mpr ⟨a.1, b.1⟩, b.2⟩

end Solver.EndToEnd


/-! Modular proofs for interleaved executions. A component is a thread, handler,
device or any group of these. It is verified against its own rely relation,
without inspecting the code of the others. Parallel composition needs only that
each guarantee is within every other rely, and composites compose again.
Closure needs one more fact: the composite accounts for every machine step.

`ContractSatisfied` quantifies over all steps of one machine and never consults
`rely`. The obligations here are the local ones from which it follows. -/
namespace Solver.EndToEnd.RelyGuarantee
open Solver.Core

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}

/-- `owns` selects the machine steps the component performs. Neither local
obligation may assume that a state is reachable by the whole system. -/
structure Component (M : MachineSemantics P) (init : MachineState P) where
  inv : MachineState P → Prop
  owns : MachineState P → Label → MachineState P → Prop
  rely : MachineState P → MachineState P → Prop
  guarantee : MachineState P → MachineState P → Prop
  start : inv init
  local_step : ∀ s l t, inv s → M.step s l t → owns s l t → guarantee s t ∧ inv t
  stable : ∀ s t, inv s → rely s t → inv t

/-- Noninterference between distinct members. The guarantor's invariant is
available, so a guarantee need only be tolerated from states it can act in. -/
def Compatible {ι : Type} (C : ι → Component M init) : Prop :=
  ∀ i j, i ≠ j → ∀ s t, (C i).inv s → (C j).inv s → (C j).guarantee s t → (C i).rely s t

/-- The members may be infinitely many. A step claimed by several members
must satisfy the obligations of each claimant; one of them is used. -/
def par {ι : Type} (C : ι → Component M init) (compatible : Compatible C) :
    Component M init where
  inv s := ∀ i, (C i).inv s
  owns s l t := ∃ i, (C i).owns s l t
  rely s t := ∀ i, (C i).rely s t
  guarantee s t := ∃ i, (C i).guarantee s t
  start i := (C i).start
  local_step s l t held step mine := by
    obtain ⟨j, own⟩ := mine
    have done := (C j).local_step s l t (held j) step own
    refine ⟨⟨j, done.1⟩, fun i => ?_⟩
    by_cases same : i = j
    · exact same ▸ done.2
    exact (C i).stable s t (held i) (compatible i j same s t (held i) (held j) done.1)
  stable s t held rely i := (C i).stable s t (held i) (rely i)

/-- Every step taken from a reachable state belongs to the component.
This is where an omitted handler, device or hardware agent would surface. -/
def Closed (C : Component M init) : Prop :=
  ∀ s l t, Reachable M init s → C.inv s → M.step s l t → C.owns s l t

namespace Component
variable (C : Component M init)

theorem reachable (closed : Closed C) : ∀ s, Reachable M init s → C.inv s := by
  intro s reach
  suffices both : ∀ t, Reachable M init t → Reachable M init t ∧ C.inv t from
    (both s reach).2
  apply Reachable.invariant_induction
  · exact ⟨.refl _, C.start⟩
  rintro a l b ⟨hr, held⟩ step
  exact ⟨hr.step step, (C.local_step a l b held step (closed a l b hr held step)).2⟩

/-- The whole-system contract of a closed component. Its precondition names
the initial state, and it imposes no obligation on traces. -/
def contract : Contract P where
  pre s := s = init
  post := C.inv
  rely := C.rely
  guarantee := C.guarantee
  traceSafe _ := True

theorem satisfied (closed : Closed C) : ContractSatisfied M init C.contract where
  initPre := rfl
  stepGuar s l t reach step :=
    have held := C.reachable closed s reach
    (C.local_step s l t held step (closed s l t reach held step)).1
  reachPost := C.reachable closed
  traceOk _ _ _ := trivial

/-- Reuse a proof about a projected machine on the concrete one. Steps that
the projection cannot express must be covered by another proof. -/
def pullback {Q : Platform} {N : MachineSemantics Q} (f : MachineState P → MachineState Q)
    (preserves : PreservesSteps f M N) (C : Component N (f init)) : Component M init where
  inv s := C.inv (f s)
  owns s l t := C.owns (f s) l (f t)
  rely s t := C.rely (f s) (f t)
  guarantee s t := C.guarantee (f s) (f t)
  start := C.start
  local_step _ _ _ held step own := C.local_step _ _ _ held (preserves step) own
  stable _ _ := C.stable _ _

end Component

/-- Close a family directly. The only global premises are pairwise
compatibility and an owner for every reachable step. -/
theorem family_satisfied {ι : Type} (C : ι → Component M init) (compatible : Compatible C)
    (covered : ∀ s l t, Reachable M init s → (∀ i, (C i).inv s) → M.step s l t →
      ∃ i, (C i).owns s l t) :
    ContractSatisfied M init (par C compatible).contract :=
  (par C compatible).satisfied covered

/-- Remove a software premise from a conditional result. -/
theorem discharge_family {ι : Type} (C : ι → Component M init) (compatible : Compatible C)
    (covered : ∀ s l t, Reachable M init s → (∀ i, (C i).inv s) → M.step s l t →
      ∃ i, (C i).owns s l t)
    {name : String} {rest : List Assumption} {goal : Prop}
    (proof : AllAssumptionsHold
      (requiresContract M init name (par C compatible).contract :: rest) → goal) :
    AllAssumptionsHold rest → goal :=
  discharge (name := name) proof (family_satisfied C compatible covered)

/-! Move a component proof down one layer. A component proved on an abstract
machine becomes a component of a concrete machine, where it composes with
components proved on other machines or directly on the concrete one.

Only the steps the component owns are simulated. Other steps need only respect
its concrete rely relation, so no simulation of the whole concrete machine is
required. The abstract machine may have a different platform. The result is
again a component, so the construction repeats for each further layer. -/

/-- Finite reflexive-transitive closure of a state relation. -/
inductive Star {α : Type} (r : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Star r a a
  | head {a b c : α} : r a b → Star r b c → Star r a c

variable {Q : Platform} {N : MachineSemantics Q} {abstractInit : MachineState Q}

/-- A finite abstract execution in which every step belongs to `C`. It may be
empty, which is how a hidden concrete instruction is matched. -/
inductive Run (C : Component N abstractInit) : MachineState Q → MachineState Q → Prop where
  | refl (u : MachineState Q) : Run C u u
  | head {u v w : MachineState Q} {l : Label} :
      N.step u l v → C.owns u l v → Run C v w → Run C u w

theorem Run.single {C : Component N abstractInit} {u v : MachineState Q} {l : Label}
    (step : N.step u l v) (own : C.owns u l v) : Run C u v :=
  .head step own (.refl v)

/-- The abstract obligations hold along an owned run. -/
theorem Run.sound {C : Component N abstractInit} {u v : MachineState Q}
    (run : Run C u v) (held : C.inv u) : C.inv v ∧ Star C.guarantee u v := by
  induction run with
  | refl u => exact ⟨held, .refl u⟩
  | head step own _ ih =>
    have done := C.local_step _ _ _ held step own
    have rest := ih done.2
    exact ⟨rest.1, .head done.1 rest.2⟩

theorem Component.stable_star (C : Component N abstractInit) {u v : MachineState Q}
    (moves : Star C.rely u v) (held : C.inv u) : C.inv v := by
  induction moves with
  | refl => exact held
  | head move _ ih => exact ih (C.stable _ _ held move)

/-- What relates a concrete implementation to the abstract component `C`. -/
structure Refines (M : MachineSemantics P) (init : MachineState P)
    (C : Component N abstractInit) where
  rel : MachineState P → MachineState Q → Prop
  owns : MachineState P → Label → MachineState P → Prop
  rely : MachineState P → MachineState P → Prop
  guarantee : MachineState P → MachineState P → Prop
  start : rel init abstractInit
  /-- Each owned concrete step is matched by owned abstract steps. The concrete
  guarantee is established here, where both ends of the match are known. -/
  sim : ∀ s l t u, rel s u → C.inv u → M.step s l t → owns s l t →
    guarantee s t ∧ ∃ v, Run C u v ∧ rel t v
  /-- Interference tolerated concretely looks like tolerated abstract interference. -/
  env : ∀ s t u, rel s u → C.inv u → rely s t → ∃ v, Star C.rely u v ∧ rel t v

namespace Refines
variable {M : MachineSemantics P} {init : MachineState P} {C : Component N abstractInit}

/-- The concrete component. Its invariant states that some abstract state
satisfying the abstract invariant is represented. -/
def component (R : Refines M init C) : Component M init where
  inv s := ∃ u, R.rel s u ∧ C.inv u
  owns := R.owns
  rely := R.rely
  guarantee := R.guarantee
  start := ⟨abstractInit, R.start, C.start⟩
  local_step s l t held step own := by
    obtain ⟨u, related, inv⟩ := held
    obtain ⟨guar, v, run, after⟩ := R.sim s l t u related inv step own
    exact ⟨guar, v, after, (run.sound inv).1⟩
  stable s t held rely := by
    obtain ⟨u, related, inv⟩ := held
    obtain ⟨v, moves, after⟩ := R.env s t u related inv rely
    exact ⟨v, after, C.stable_star moves inv⟩

/-- Read an abstract invariant consequence on the concrete machine. -/
theorem project (R : Refines M init C) {s : MachineState P} {Safe : MachineState P → Prop}
    (reflect : ∀ u, R.rel s u → C.inv u → Safe s) (held : R.component.inv s) : Safe s := by
  obtain ⟨u, related, inv⟩ := held
  exact reflect u related inv

end Refines
end Solver.EndToEnd.RelyGuarantee
