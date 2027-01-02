import Solver.CallGraph.SccSummary
import Solver.Flow.ReadOnly

/-! Interprocedural write exclusion for emitted SSA. The input is a linked
SSA program with symbolic imports. The machine executes the bodies, never
the proposed summaries. A table dispatch may choose any initial slot.
Binding symbolic imports to physical pointers is outside this property. -/
namespace Solver.CallGraph.ReadOnly
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware
open Solver.EndToEnd.SSA

structure Body where
  implementation : Nat
  fn : Fn
  imports : List (String × List Nat)

inductive Image where
  | leaf (index : Nat) (body : Body)
  | fork (pivot : Nat) (left right : Image)

def Image.lookup (i : Nat) : Image → Option Body
  | .leaf j b => if i == j then some b else none
  | .fork k a b => if i < k then a.lookup i else b.lookup i

/-- Direct symbols and SSA registers have disjoint, caller-local namespaces.
An absent binding permits arbitrary effects, including writes. -/
def Body.targets (b : Body) (a : Call) : List Nat :=
  let links := b.imports
  match a.callee with
  | .fn name => (links.lookup ("@" ++ name)).getD []
  | .indirect (.reg name) => (links.lookup ("%" ++ name)).getD []
  | _ => []

def choices (img : Image) (i : Nat) (a : Call) : List Nat :=
  ((img.lookup i).map fun b => b.targets a).getD []

def matchesSite (js : List Nat) : Site → Bool
  | .unknown .. => false
  | .known _ t => t.updates.isEmpty && t.initial == js

def accepts (img : Image) (i : Nat) (r : Row) (st : Stmt) : Bool :=
  match st.body with
  | .call a =>
    localCall a || (memCall a).isNone &&
    let js := choices img i a
    r.sites.any (matchesSite js) && js.all fun j =>
      (img.lookup j).any fun b => match a.callee with
        | .fn name => b.fn.name == name && js.length == 1
        | .indirect (.reg _) => true
        | _ => false
  | _ => Solver.EndToEnd.ReadOnly.accepts st

def blockOK (img : Image) (i : Nat) (r : Row) (b : Block) : Bool :=
  localTerm b.term && b.body.all (accepts img i r)

def checkPart (g : Graph) (img : Image) : Image → Bool
  | .fork _ a b => checkPart g img a && checkPart g img b
  | .leaf i b => (g.lookup i).any fun r =>
    r.implementation == b.implementation &&
    (b.fn.blocks.find? (fun blk => blk.label == "entry")).isSome &&
    b.fn.blocks.all (blockOK img i r)

variable {g : Graph} {img part : Image} {i j : Nat} {r : Row} {body : Body}

theorem combine {a b : Image} (k : Nat) (left : checkPart g img a = true)
    (right : checkPart g img b = true) : checkPart g img (.fork k a b) = true :=
  Bool.and_eq_true_iff.mpr ⟨left, right⟩

private theorem checked (ok : checkPart g img part = true) (found : part.lookup i = some body)
    (row : g.lookup i = some r) :
    (r.implementation == body.implementation) = true ∧
    (body.fn.blocks.find? (fun blk => blk.label == "entry")).isSome = true ∧
    body.fn.blocks.all (blockOK img i r) = true := by
  induction part with
  | leaf k b =>
    simp [Image.lookup] at found
    obtain ⟨rfl, rfl⟩ := found
    simpa only [checkPart, row, Option.any_some, Bool.and_eq_true, and_assoc] using ok
  | fork k a b left right =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Image.lookup] at found
    split at found
    · exact left ha found
    exact right hb found

/-- A concrete import must be covered by the checked SCC edge. The callee's
write exclusion follows from the post-fixpoint, including on back edges. -/
theorem resolveCall (graph : check g = true) (row : g.lookup i = some r)
    (quiet : .write ∉ r.effects) {a : Call} {name}
    (external : localCall a = false)
    (site : accepts img i r ⟨name, .call a⟩ = true) :
    choices img i a ≠ [] ∧ ∀ j ∈ choices img i a,
      ∃ b target, img.lookup j = some b ∧ g.lookup j = some target ∧ .write ∉ target.effects := by
  simp only [accepts, external, Bool.false_or] at site
  obtain ⟨existsSite, bodies⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp site).2
  obtain ⟨s, mem, eq⟩ := List.any_eq_true.mp existsSite
  cases s with
  | unknown => contradiction
  | known abi t =>
    have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp eq).2
    have calls := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp graph r (Graph.member row))).2
    obtain ⟨table, edges⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp calls _ mem)
    obtain ⟨nonempty, subset⟩ := Bool.and_eq_true_iff.mp table
    refine ⟨by simpa [same] using nonempty, ?_⟩
    intro j hj
    have initial : j ∈ t.initial := same.symm ▸ hj
    have hit := of_decide_eq_true (List.all_eq_true.mp subset j (List.mem_append_left _ initial))
    have edge := List.all_eq_true.mp edges j hit
    obtain ⟨b, found, _⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp bodies j hj)
    cases h : g.lookup j with
    | none => simp [h] at edge
    | some target =>
      simp only [h, Bool.and_eq_true] at edge
      exact ⟨b, target, found, rfl, fun hw =>
        quiet (of_decide_eq_true (List.all_eq_true.mp edge.2 _ hw))⟩

/-- The selected CPU saves its caller's continuation on entry. Arguments
and the resumed scalar state are arbitrary, so no return-value or alias
contract is needed. Each nested activation shares the same hardware. -/
structure Stack where
  current : Nat
  saved : List (Nat × Control)

abbrev stacked (p : Platform) : Platform := { p with ArchState := p.ArchState × Stack }
abbrev State (p : Platform) (d : DeviceSpec) := System (stacked p) d

variable {p : Platform} {d : DeviceSpec} {bind : Hardware.Binding} {c : CpuId}
  {s t : State p d} {l : Label}

def switch (s : State p d) (c : CpuId) (stk : Stack) (x : Control) : State p d :=
  { s with cpus := DMA.update s.cpus c { s.cpus c with
      arch := ((s.cpus c).arch.1, stk), control := x } }

inductive Transfer (img : Image) (c : CpuId) : State p d → Label → State p d → Prop where
  | invoke {s : State p d} {f name a rest j b args rt x} (after : Rt)
      (pc : (s.cpus c).control = .running f)
      (call : f.block.body = ⟨name, .call a⟩ :: rest)
      (external : localCall a = false)
      (target : j ∈ choices img (s.cpus c).arch.2.current a)
      (found : img.lookup j = some b) (entry : enter b.fn args rt = some x)
      (ordinary : memCall a = none) :
      Transfer img c s .tau (switch s c ⟨j, ((s.cpus c).arch.2.current, resume f rest after) ::
        (s.cpus c).arch.2.saved⟩ x)
  | pop {s : State p d} {v i x tail} (pc : (s.cpus c).control = .halted v)
      (saved : (s.cpus c).arch.2.saved = (i, x) :: tail) :
      Transfer img c s .tau (switch s c ⟨i, tail⟩ x)
  | external {s t : State p d} {l f name a rest}
      (pc : (s.cpus c).control = .running f)
      (call : f.block.body = ⟨name, .call a⟩ :: rest)
      (external : localCall a = false)
      (missing : choices img (s.cpus c).arch.2.current a = [])
      (ordinary : memCall a = none) :
      Transfer img c s l t

def machine (img : Image) (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId) :
    MachineSemantics (DMA.platform (platform (stacked p)) d) where
  step s l t := Interleave (stacked p) d bind s l t ∨ Transfer img c s l t

/-- The control state of body `i` runs only statements admitted by `A`. -/
def valid (g : Graph) (A : Nat → Row → Stmt → Bool) (i : Nat) : Control → Prop
  | .running f => ∃ r, g.lookup i = some r ∧ .write ∉ r.effects ∧
      f.fn.blocks.all (fun b => localTerm b.term && b.body.all (A i r)) = true ∧
      (localTerm f.block.term && f.block.body.all (A i r)) = true
  | _ => True

/-- The active body and every saved caller are admitted. -/
def inv (g : Graph) (A : Nat → Row → Stmt → Bool) (c : CpuId) (s : State p d) : Prop :=
  valid g A (s.cpus c).arch.2.current (s.cpus c).control ∧
    ∀ k x, (k, x) ∈ (s.cpus c).arch.2.saved → valid g A k x

private theorem start (ok : checkPart g img img = true) (found : img.lookup i = some body)
    (row : g.lookup i = some r) (quiet : .write ∉ r.effects) (args : List Word) (rt : Rt) :
    ∃ x, enter body.fn args rt = some x ∧ valid g (accepts img) i x := by
  obtain ⟨_, entry, all⟩ := checked ok found row
  obtain ⟨blk, h⟩ := Option.isSome_iff_exists.mp entry
  exact ⟨.running ⟨body.fn, blk, entryState body.fn args rt⟩, by simp [enter, h],
    r, row, quiet, all, List.all_eq_true.mp all _ (List.mem_of_find?_eq_some h)⟩

/-- A call request has no hardware handler, so it performs no write. -/
def allowed : EffectRequest → Prop
  | .load .. | .fault .. | .call .. => True
  | _ => False

def safe (g : Graph) (A : Nat → Row → Stmt → Bool) (i : Nat) : Outcome → Prop
  | .tau x => valid g A i x
  | .ret _ => True
  | .vis req k => allowed req ∧ ∀ res, valid g A i (k res)

variable {A : Nat → Row → Stmt → Bool}

/-- An admitted statement is a call, which the local machine cannot turn into
a write, or one the leaf exclusion already accepts. -/
def Quiet (A : Nat → Row → Stmt → Bool) : Prop :=
  ∀ i r st, A i r st = true → (∃ a, st.body = .call a) ∨ Solver.EndToEnd.ReadOnly.accepts st = true

theorem accepts_quiet (img : Image) : Quiet (accepts img) := by
  intro i r st h
  cases body : st.body <;> simp_all [accepts]

theorem safe_next {f : Frame} (addr : Resolve) (quietA : Quiet A) (ok : valid g A i (.running f)) :
    safe g A i (next addr f) := by
  obtain ⟨r, row, quiet, all, here⟩ := ok
  obtain ⟨term, body⟩ := Bool.and_eq_true_iff.mp here
  unfold next
  split
  · simp only [term, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨trivial, fun _ => trivial⟩
    · trivial
    · split
      · exact ⟨trivial, fun _ => trivial⟩
      · rename_i b found
        exact ⟨r, row, quiet, all, List.all_eq_true.mp all b (List.mem_of_find?_eq_some found)⟩
  · rename_i st rest eq
    rw [eq, List.all_cons, Bool.and_eq_true] at body
    have tail (t : Rt) : valid g A i (resume f rest t) :=
      ⟨r, row, quiet, all, Bool.and_eq_true_iff.mpr ⟨term, body.2⟩⟩
    dsimp only
    split
    · split
      · exact tail _
      · exact ⟨trivial, fun _ => trivial⟩
    · rename_i ext
      have shape := quietA i r st body.1
      cases ins : st.body <;> simp [Solver.EndToEnd.ReadOnly.accepts, internal, ins] at shape ext
      all_goals
        dsimp only
        split
        · split
          all_goals
            refine ⟨trivial, ?_⟩
            intro res
            cases res <;> dsimp only <;> repeat' first | exact tail _ | trivial | split
        all_goals exact ⟨trivial, fun _ => trivial⟩

/-- No memory change and no write label. -/
def preserved (s : State p d) (l : Label) (t : State p d) : Prop :=
  t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ Solver.EndToEnd.ReadOnly.readLabel l

theorem handler {req res} (h : Handle (stacked p) d bind s c req res l t)
    (ok : allowed req) : preserved s l t := by
  cases h with
  | read | fault => exact ⟨rfl, rfl, trivial⟩
  | io =>
    rename_i dev a bank queue space route issue
    cases w : a.write <;> simp [request, w, allowed] at ok
    exact ⟨rfl, rfl, by simp [Bus.Access.event, space, w, Solver.EndToEnd.ReadOnly.readLabel]⟩
  | _ => exact False.elim ok

theorem cpu (step : selected (p := stacked p) (d := d) bind c s l t) (quietA : Quiet A)
    (h : valid g A i (s.cpus c).control) :
    valid g A i (t.cpus c).control ∧ preserved s l t := by
  cases step with
  | tau f x pc nextEq =>
    rw [pc] at h
    have ok := safe_next (Hardware.resolve bind s c) quietA h
    rw [nextEq] at ok
    exact ⟨by simpa [setControl] using (show valid g A i x from ok), rfl, rfl, trivial⟩
  | ret => exact ⟨by simp [setControl, valid], rfl, rfl, trivial⟩
  | vis u f req k res l pc nextEq handled =>
    rw [pc] at h
    have ok := safe_next (Hardware.resolve bind s c) quietA h
    rw [nextEq] at ok
    exact ⟨by simpa [setControl] using ok.2 res, handler (t := u) handled ok.1⟩

private theorem dma_arch {s t : DMA.State p d} (step : DMA.Step p d s l t) (c : CpuId) :
    (t.cpus c).arch = (s.cpus c).arch := by
  cases step <;> try rfl
  all_goals simp only [DMA.update]; split <;> simp_all

theorem arch {s t : System p d} (step : Interleave p d bind s l t) (c : CpuId) :
    (t.cpus c).arch = (s.cpus c).arch := by
  cases step with
  | hardware h => exact dma_arch h c
  | cpu j _ h =>
    cases h with
    | tau | ret => simp [setControl]; split <;> simp_all
    | vis u _ _ _ _ _ _ _ handled =>
      have eq : (u.cpus c).arch = (s.cpus c).arch := by
        rcases Handle.refines handled with hw | ⟨same, _⟩
        · exact dma_arch hw c
        rw [same]
      simp only [setControl]; split <;> exact eq

private theorem transfer (graph : check g = true) (ok : checkPart g img img = true)
    (h : inv g (accepts img) c s) (step : Transfer img c s l t) :
    inv g (accepts img) c t ∧ preserved s l t := by
  obtain ⟨cur, stack⟩ := h
  cases step with
  | pop pc saved =>
    refine ⟨?_, rfl, rfl, trivial⟩
    rw [saved] at stack
    simp only [inv, switch, DMA.update, ↓reduceIte]
    exact ⟨stack _ _ List.mem_cons_self, fun k x mem => stack k x (List.mem_cons_of_mem _ mem)⟩
  | invoke after pc call ext target found entry =>
    rw [pc] at cur
    obtain ⟨r, row, quiet, all, here⟩ := cur
    simp only [call, List.all_cons, Bool.and_eq_true] at here
    obtain ⟨b, dest, eq, lookup, absent⟩ := (resolveCall graph row quiet ext here.2.1).2 _ target
    cases Option.some.inj (found.symm.trans eq)
    obtain ⟨x, entered, initial⟩ := start ok found lookup absent _ _
    cases Option.some.inj (entry.symm.trans entered)
    refine ⟨?_, rfl, rfl, trivial⟩
    simp only [inv, switch, DMA.update, ↓reduceIte]
    refine ⟨initial, fun k u mem => ?_⟩
    rcases List.mem_cons.mp mem with eq | rest
    · cases eq
      exact ⟨r, row, quiet, all, Bool.and_eq_true_iff.mpr ⟨here.1, here.2.2⟩⟩
    exact stack k u rest
  | external pc call ext missing =>
    rw [pc] at cur
    obtain ⟨r, row, quiet, _, here⟩ := cur
    simp only [call, List.all_cons, Bool.and_eq_true] at here
    exact False.elim ((resolveCall graph row quiet ext here.2.1).1 missing)

/-- Same per-CPU observations as the leaf contract, including transfers.
A device read need not preserve device state. -/
def contract (img : Image) (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId) :
    Contract (DMA.platform (platform (stacked p)) d) where
  pre _ := True
  post s := ∀ l t, selected (p := stacked p) (d := d) bind c s l t ∨ Transfer img c s l t →
    preserved s l t
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

def Verified (img : Image) : Prop :=
  ∀ i body, img.lookup i = some body →
    ∀ (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId)
      (s : State p d) (args : List Word) (rt : Rt),
      ∃ x, enter body.fn args rt = some x ∧
        ContractSatisfied (machine img p d bind c) (switch s c ⟨i, []⟩ x) (contract img p d bind c)

def roots (g : Graph) : Image → Bool
  | .fork _ a b => roots g a && roots g b
  | .leaf i _ => (g.lookup i).any fun r => decide (.write ∉ r.effects)

theorem root (h : roots g part = true) (found : part.lookup i = some body) :
    ∃ r, g.lookup i = some r ∧ .write ∉ r.effects := by
  induction part with
  | leaf k b =>
    simp [Image.lookup] at found
    obtain ⟨rfl, rfl⟩ := found
    simpa only [roots, Option.any_eq_true, decide_eq_true_eq] using h
  | fork k a b left right =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Image.lookup] at found
    split at found
    · exact left ha found
    exact right hb found

theorem verified (graph : check g = true) (ok : checkPart g img img = true)
    (quiet : roots g img = true) : Verified img := by
  intro i b found p d bind c s args rt
  obtain ⟨r, row, absent⟩ := root quiet found
  obtain ⟨x, entry, init⟩ := start ok found row absent args rt
  have initial : inv g (accepts img) c (switch s c ⟨i, []⟩ x) := by
    simpa [inv, switch, DMA.update] using init
  have step : ∀ u l v, inv g (accepts img) c u → (machine img p d bind c).step u l v →
      inv g (accepts img) c v := by
    rintro u l v hu (hw | call)
    · unfold inv
      rw [arch hw c]
      rcases Solver.EndToEnd.SSA.frame hw c with same | exec
      · rwa [same]
      exact ⟨(cpu exec (accepts_quiet img) hu.1).1, hu.2⟩
    exact (transfer graph ok hu call).1
  refine ⟨x, entry, trivial, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  intro u hr l v run
  have hu := Reachable.invariant_induction initial step u hr
  rcases run with exec | call
  · exact (cpu exec (accepts_quiet img) hu.1).2
  exact (transfer graph ok hu call).2

/-- A caller may have unrelated open effects. Its read-only call sites
can still consume the implementations of every possible callee. -/
structure Use where
  caller : Nat
  slots : List Nat

def ready (g : Graph) (img : Image) (u : Use) : Bool :=
  ((g.lookup u.caller).any fun caller => caller.sites.any (matchesSite u.slots)) &&
    (!u.slots.isEmpty && u.slots.all fun j => (img.lookup j).isSome)

def Discharged (img : Image) (uses : List Use) : Prop :=
  ∀ u ∈ uses, u.slots ≠ [] ∧ ∀ j ∈ u.slots, ∃ b, img.lookup j = some b ∧
    ∀ (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId)
      (s : State p d) (args : List Word) (rt : Rt), ∃ x, enter b.fn args rt = some x ∧
      ∀ (name : String) (rest : List Assumption) (goal : Prop),
        (AllAssumptionsHold (Solver.EndToEnd.requiresContract (machine img p d bind c)
          (switch s c ⟨j, []⟩ x) name (contract img p d bind c) :: rest) → goal) →
        AllAssumptionsHold rest → goal

theorem discharge {uses : List Use} (proof : Verified img)
    (ok : uses.all (ready g img) = true) : Discharged img uses := by
  intro u mem
  obtain ⟨nonempty, all⟩ := Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok u mem)).2
  refine ⟨by simpa using nonempty, fun j h => ?_⟩
  obtain ⟨b, found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all j h)
  refine ⟨b, found, ?_⟩
  intro p d bind c s args rt
  obtain ⟨x, entry, sat⟩ := proof j b found p d bind c s args rt
  exact ⟨x, entry, fun _ _ _ caller => Solver.EndToEnd.discharge caller sat⟩

end Solver.CallGraph.ReadOnly
