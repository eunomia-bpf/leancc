import Solver.Certificate.Transaction
import Solver.Certificate.Execution

/-! Replay selected walks over an extracted effect graph. The graph records all
successors, including those outside the witness. Branch feasibility and the
correspondence of annotations to instructions remain separate obligations. -/
namespace Solver.Certificate.Path
open Solver.Machine.Transaction

inductive Action where
  | emit (op : Op)
  | acquire (ptr flags : Nat)
  | release (ptr flags : Nat)
  | call (callee : Nat)

structure Block where
  actions : List Action
  /-- Only a return has no terminator targets. An unreachable exit has an empty list. -/
  targets : Option (List Nat)

/-- Blocks are indexed in extraction order, starting at entry. -/
structure Route where
  blocks : List Block
  path : List Nat

inductive Returns (blocks : List Block) : Nat → List Nat → List Action → Prop where
  | done {i b} : blocks[i]? = some b → b.targets = none → Returns blocks i [] b.actions
  | edge {i j b js dests tail} : blocks[i]? = some b → b.targets = some dests →
      j ∈ dests → Returns blocks j js tail → Returns blocks i (j :: js) (b.actions ++ tail)

def follow (blocks : List Block) (i : Nat) : List Nat → Option (List Action)
  | [] => do
    let b ← blocks[i]?
    guard b.targets.isNone
    return b.actions
  | j :: js => do
    let b ← blocks[i]?
    let dests ← b.targets
    guard (j ∈ dests)
    return b.actions ++ (← follow blocks j js)

theorem follow_sound {blocks : List Block} {i : Nat} {path : List Nat} {xs : List Action}
    (h : follow blocks i path = some xs) : Returns blocks i path xs := by
  induction path generalizing i xs with
  | nil =>
    simp [follow, Option.bind_eq_some_iff, guard] at h
    obtain ⟨b, hb, ht, rfl⟩ := h
    exact .done hb ht
  | cons j js ih =>
    simp [follow, Option.bind_eq_some_iff, guard] at h
    obtain ⟨b, hb, ds, ht, mem, tail, hw, rfl⟩ := h
    exact .edge hb ht mem (ih hw)

def ordinary : Op → Bool
  | .mask | .lock | .unlock | .restore => false
  | _ => true

/-- A call has its own local SSA namespace and must return with an empty
save stack. Across the call the caller retains its entire stack. -/
def lower (callee : Nat → Option (List Op)) :
    List (Nat × Nat) → List Action → Option (List Op)
  | [], [] => some []
  | _ :: _, [] => none
  | stack, .emit op :: xs => do
    guard (ordinary op)
    return op :: (← lower callee stack xs)
  | stack, .acquire ptr flags :: xs => do
    return .mask :: .lock :: (← lower callee ((ptr, flags) :: stack) xs)
  | [], .release .. :: _ => none
  | top :: stack, .release ptr flags :: xs => do
    guard (top = (ptr, flags))
    return .unlock :: .restore :: (← lower callee stack xs)
  | stack, .call id :: xs => do
    return (← callee id) ++ (← lower callee stack xs)

def expand (routes : List Route) : Nat → Nat → Option (List Op)
  | 0, _ => none
  | fuel + 1, id => do
    let r ← routes[id]?
    lower (expand routes fuel) [] (← follow r.blocks 0 r.path)

/-- Independent derivation of the flattened stream. Each call has to
exhibit an entry-to-return walk and a balanced nested derivation. -/
inductive Emits (routes : List Route) : List (Nat × Nat) → List Action → List Op → Prop where
  | done : Emits routes [] [] []
  | emit {st op xs tail} : ordinary op = true → Emits routes st xs tail →
      Emits routes st (.emit op :: xs) (op :: tail)
  | acquire {st ptr flags xs tail} : Emits routes ((ptr, flags) :: st) xs tail →
      Emits routes st (.acquire ptr flags :: xs) (.mask :: .lock :: tail)
  | release {st ptr flags xs tail} : Emits routes st xs tail →
      Emits routes ((ptr, flags) :: st) (.release ptr flags :: xs) (.unlock :: .restore :: tail)
  | call {st id r ys body xs tail} : routes[id]? = some r → Returns r.blocks 0 r.path ys →
      Emits routes [] ys body → Emits routes st xs tail →
      Emits routes st (.call id :: xs) (body ++ tail)

theorem lower_sound {routes : List Route} {fuel : Nat} {st : List (Nat × Nat)}
    {xs : List Action} {ops : List Op}
    (h : lower (expand routes fuel) st xs = some ops) : Emits routes st xs ops := by
  induction fuel generalizing st xs ops with
  | _ =>
    induction xs generalizing st ops with
    | nil =>
      cases st <;> simp [lower] at h
      subst ops
      exact .done
    | cons x xs ih =>
      cases x with
      | emit op =>
        simp [lower, Option.bind_eq_some_iff, guard] at h
        obtain ⟨ok, tail, rest, rfl⟩ := h
        exact .emit ok (ih rest)
      | acquire ptr flags =>
        simp [lower, Option.bind_eq_some_iff] at h
        obtain ⟨tail, rest, rfl⟩ := h
        exact .acquire (ih rest)
      | release ptr flags =>
        cases st <;> simp [lower, Option.bind_eq_some_iff, guard] at h
        obtain ⟨rfl, tail, rest, rfl⟩ := h
        exact .release (ih rest)
      | call id =>
        simp [lower, expand, Option.bind_eq_some_iff] at h <;>
          obtain ⟨body, ⟨r, hr, ys, walk, nested⟩, tail, rest, rfl⟩ := h <;>
          exact .call hr (follow_sound walk) (by apply_assumption; exact nested) (ih rest)

structure Slice where
  routes : List Route
  foreground : List Nat
  handler : Nat

def Slice.run (s : Slice) (roots : List Nat) : Option (List Op) :=
  lower (expand s.routes s.routes.length) [] (roots.map .call)

def linked (s : Slice) (p : Program) : Bool :=
  s.run s.foreground == some p.foreground && s.run [s.handler] == some p.handler

def Realizes (s : Slice) (p : Program) : Prop :=
  Emits s.routes [] (s.foreground.map .call) p.foreground ∧
  Emits s.routes [] [.call s.handler] p.handler

theorem linked_sound {s : Slice} {p : Program} (h : linked s p = true) : Realizes s p := by
  simp only [linked, Bool.and_eq_true_iff, beq_iff_eq, Slice.run] at h
  exact ⟨lower_sound h.1, lower_sound h.2⟩

theorem Returns.unique {blocks : List Block} {i : Nat} {path : List Nat} {xs ys : List Action}
    (h : Returns blocks i path xs) (other : Returns blocks i path ys) : xs = ys := by
  induction h generalizing ys with
  | done => cases other; grind
  | edge _ _ _ _ ih =>
    cases other with
    | edge _ _ _ next =>
      have eq := ih next
      grind

theorem Emits.unique {routes : List Route} {st : List (Nat × Nat)} {xs : List Action}
    {ops other : List Op} (h : Emits routes st xs ops) (k : Emits routes st xs other) :
    ops = other := by
  induction h generalizing other with
  | done => cases k; rfl
  | emit _ _ ih => cases k; grind
  | acquire _ ih => cases k; grind
  | release _ ih => cases k; grind
  | call hr hw _ _ nested rest =>
    cases k with
    | call hr' hw' child tail =>
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      obtain rfl := hw.unique hw'
      rw [nested child, rest tail]

theorem Realizes.unique {s : Slice} {p q : Program} (hp : Realizes s p) (hq : Realizes s q)
    (release : p.releaseOrders = q.releaseOrders) (reset : p.resetDrains = q.resetDrains) :
    p = q := by
  have fg := hp.1.unique hq.1
  have irq := hp.2.unique hq.2
  cases p
  cases q
  simp_all

end Solver.Certificate.Path


/-! Transfer an implementation proof along a simulation. Hidden instructions
may stutter but may not touch the tracked allocation. Hardware behavior on the
concrete machine remains a separate premise. -/
namespace Solver.EndToEnd
open Solver.Core Solver.Machine.Transaction Solver.Certificate.Path

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}
  {read : MachineState P → State} {a : Allocation P}
  {b : Binding} {regs : Registers} {p : Program}

/-- State and label obligations of a translation to a projected transaction.
The projection may rename addresses and forget unrelated instructions. -/
structure TransactionRefinement (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → State) (a : Allocation P)
    (b : Binding) (regs : Registers) (p : Program) where
  project : Label → Option Label
  simulation : ForwardSim M (execution b regs p) project
  start : simulation.rel init (encode (initial p))
  states : ∀ s u, simulation.rel s u →
    read s = decode b u ∧ (a.reclaimed s ↔ (region b).reclaimed u)
  effects : ∀ l, autonomous l = false →
    match project l with
    | none => ¬ touches a l
    | some e => autonomous e = false ∧ (touches a l → touches (region b) e)

theorem TransactionRefinement.satisfied
    (r : TransactionRefinement M init read a b regs p) :
    ContractSatisfied M init (software M read p a) := by
  have impl := implementation b regs p
  have lift : ∀ s, Reachable M init s → ∃ u,
      Reachable (execution b regs p) (encode (initial p)) u ∧ r.simulation.rel s u := by
    rintro s ⟨tr, steps⟩
    obtain ⟨u, trace, rel⟩ := r.simulation.sound_steps steps r.start
    exact ⟨u, ⟨_, trace⟩, rel⟩
  constructor
  · exact (r.states _ _ r.start).1.trans impl.initPre
  · intro s _ t hr _ l step source
    obtain ⟨u, hu, rel⟩ := lift s hr
    obtain ⟨v, trace, after⟩ := r.simulation.sim _ _ _ _ rel step
    have labels := r.effects l source
    change (read t = read s ∨ read t ∈ cpu p (read s)) ∧ _
    rw [(r.states _ _ rel).1, (r.states _ _ after).1]
    cases he : r.project l with
    | none =>
      simp only [mapTrace, he] at trace labels
      cases trace
      exact ⟨Or.inl rfl, fun access => False.elim (labels access)⟩
    | some e =>
      simp only [mapTrace, he] at trace labels
      cases trace with
      | step edge rest =>
        cases rest
        have ok := impl.stepGuar _ _ _ hu edge e edge labels.1
        exact ⟨ok.1, fun access => ok.2 (labels.2 access)⟩
  · intro s hr
    obtain ⟨u, hu, rel⟩ := lift s hr
    obtain ⟨eq, freed⟩ := r.states _ _ rel
    exact freed.trans ((impl.reachPost u hu).trans (by rw [eq]))
  · exact fun _ _ _ => trivial

def translation (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → State) (a : Allocation P)
    (b : Binding) (regs : Registers) (p : Program) : Assumption :=
  ⟨"transaction simulation and physical footprint", .binaryBinding,
    Nonempty (TransactionRefinement M init read a b regs p)⟩

/-- Transfer the checked witness to any derivation of these paths under
the same ordering and drain settings. The remaining obligations concern
the actual translation and device, independently of the search procedure. -/
theorem linked_transaction {s : Slice} {q : Program} {n : Nat}
    (witness : Realizes s p) (ok : check p n = true) (derived : Realizes s q)
    (release : p.releaseOrders = q.releaseOrders) (reset : p.resetDrains = q.resetDrains)
    (h : AllAssumptionsHold [translation M init read a b regs q, hardware M init read q a]) :
    noAccessAfterFree M init a := by
  obtain rfl := witness.unique derived release reset
  obtain ⟨r⟩ := h.1
  exact discharge (name := "projected software effects")
    (driver_no_access_after_free M init read p a ok) r.satisfied h.2

end Solver.EndToEnd
