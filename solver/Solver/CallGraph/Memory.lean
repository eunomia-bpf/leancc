import Solver.CallGraph.ReadOnly
import Solver.Flow.AccessOrder
import Solver.Flow.DefinedStores

/-! Memory properties on the same symbolic call stack as write exclusion.
A call checks every possible entry phase and reserves the union of its
write effects for the continuation. No ranking or return assumption is
needed. A leaf can additionally use register facts for store payloads. -/
namespace Solver.CallGraph.Memory
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware Solver.EndToEnd.SSA
open Solver.EndToEnd.AccessOrder (reads writes)
open ReadOnly (stacked State Transfer)
open ReadOnly (switch)

inductive Goal where
  | order | defined
  deriving DecidableEq

structure Entry extends ReadOnly.Body where
  mayWrite : Bool
  marked : List String
  sources : Option (List String)

inductive Code where
  | leaf (key : Nat) (entry : Entry)
  | fork (pivot : Nat) (left right : Code)

def Code.lookup (i : Nat) : Code → Option Entry
  | .leaf j b => if i == j then some b else none
  | .fork k a b => if i < k then a.lookup i else b.lookup i

def Code.image : Code → ReadOnly.Image
  | .leaf i b => .leaf i b.toBody
  | .fork k a b => .fork k a.image b.image

theorem Code.lookup_image (code : Code) (i : Nat) :
    code.image.lookup i = (code.lookup i).map Entry.toBody := by
  induction code with
  | leaf => simp [image, ReadOnly.Image.lookup, lookup]
  | fork _ _ _ left right =>
    simp [image, ReadOnly.Image.lookup, lookup, left, right]; split <;> rfl

def changes (code : Code) (js : List Nat) : Bool :=
  js.any fun j => (code.lookup j).any Entry.mayWrite

def importOK (g : Graph) (code : Code) (r : Row) (b : Entry) (late : Bool) (a : Call) : Bool :=
  let js := b.targets a
  !js.isEmpty &&
    (r.sites.any fun site => ReadOnly.matchesSite js site && checkSite g r site) &&
    js.all fun j => (code.lookup j).any fun dest =>
      (!late || dest.marked.contains "entry") && (!dest.mayWrite || b.mayWrite) &&
      match a.callee with
      | .fn n => dest.fn.name == n && js.length == 1
      | .indirect (.reg _) => true
      | _ => false

def accepts (g : Graph) (code : Code) (r : Row) (b : Entry) (late : Bool) (a : Call) : Bool :=
  b.sources.isNone && importOK g code r b late a

def scan (goal : Goal) (g : Graph) (code : Code) (r : Row) (b : Entry) (term : Term) :
    Bool → List Stmt → Bool
  | late, [] => !late || (targets term).all b.marked.contains
  | late, st :: rest =>
    match st.body with
    | .load .. => (decide (goal = .defined) || !late) && scan goal g code r b term late rest
    | .store _ _ v _ =>
      b.mayWrite && (decide (goal = .order) || b.sources.isSome ||
        Solver.EndToEnd.DefinedStores.source ⟨[], false⟩ v) &&
      scan goal g code r b term true rest
    | .call a =>
      if Effect.localCall a then scan goal g code r b term late rest
      else (memCall a).isNone && accepts g code r b late a &&
        scan goal g code r b term (late || changes code (b.targets a)) rest
    | .extram .. => false
    | _ => scan goal g code r b term late rest

def blockOK (goal : Goal) (g : Graph) (code : Code) (r : Row) (b : Entry) (blk : Block) :=
  localTerm blk.term && scan goal g code r b blk.term (b.marked.contains blk.label) blk.body

def checkPart (goal : Goal) (g : Graph) (code : Code) : Code → Bool
  | .fork _ a b => checkPart goal g code a && checkPart goal g code b
  | .leaf i b => (g.lookup i).any fun r =>
    (r.implementation == b.implementation &&
      (b.fn.blocks.find? fun x => x.label == "entry").isSome) &&
    b.fn.blocks.all (blockOK goal g code r b) &&
    match b.sources with
    | none => true
    | some keys => Solver.EndToEnd.DefinedStores.check b.fn ⟨keys, false⟩

variable {goal : Goal} {g : Graph} {code part : Code} {i : Nat} {b : Entry} {late : Bool}

theorem combine {a b : Code} (k : Nat) (left : checkPart goal g code a = true)
    (right : checkPart goal g code b = true) : checkPart goal g code (.fork k a b) = true :=
  Bool.and_eq_true_iff.mpr ⟨left, right⟩

private def valid (goal : Goal) (g : Graph) (code : Code) (b : Entry) (late : Bool) : Control → Prop
  | .running f => ∃ r phase, f.fn.blocks.all (blockOK goal g code r b) = true ∧
      (late = true → phase = true) ∧ scan goal g code r b f.block.term phase f.block.body = true
  | _ => True

private theorem weaken {x : Control} {early : Bool} (h : valid goal g code b late x)
    (le : early = true → late = true) : valid goal g code b early x := by
  cases x <;> try trivial
  obtain ⟨r, phase, all, after, tail⟩ := h
  exact ⟨r, phase, all, after ∘ le, tail⟩

private def safe (goal : Goal) (g : Graph) (code : Code) (b : Entry) (late : Bool) : Outcome → Prop
  | .ret _ => True
  | .tau x => valid goal g code b late x
  | .vis req k =>
    match req with
    | .load .. => (goal = .order → late = false) ∧ ∀ res, valid goal g code b late (k res)
    | .store .. => b.mayWrite = true ∧ ∀ res, valid goal g code b true (k res)
    | .storePoison .. => (goal = .defined → b.sources ≠ none) ∧ b.mayWrite = true ∧
        ∀ res, valid goal g code b true (k res)
    | .fault .. => ∀ res, valid goal g code b late (k res)
    | .call .. => True
    | _ => False

private theorem progress {f : Frame} (addr : Resolve) (ok : valid goal g code b late (.running f)) :
    safe goal g code b late (next addr f) := by
  obtain ⟨r, phase, all, after, suffix⟩ := ok
  have bad (why : String) : safe goal g code b late (fault why) := fun _ => trivial
  unfold next
  cases body : f.block.body with
  | nil =>
    simp only
    split
    · exact bad _
    split
    · exact bad _
    · trivial
    rename_i dest dispatch
    split
    · exact bad _
    rename_i a found
    refine ⟨r, _, all, ?_, (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp all a (List.mem_of_find?_eq_some found))).2⟩
    intro h
    rw [body, after h] at suffix
    have label := List.find?_some found
    simp only [beq_iff_eq] at label
    rw [label]
    exact List.all_eq_true.mp (by simpa [scan] using suffix :
      (targets f.block.term).all b.marked.contains = true) dest (jump dispatch)
  | cons st rest =>
    rw [body] at suffix
    have cont {ph : Bool} (tail : scan goal g code r b f.block.term ph rest = true)
        {mode : Bool} (order : mode = true → ph = true) (t : Rt) :
        valid goal g code b mode (resume f rest t) := ⟨r, ph, all, order, tail⟩
    obtain ⟨name, i⟩ := st
    simp only
    split
    · rename_i localStep
      split
      · cases i <;> simp only [scan, Bool.and_eq_true] at suffix
        case call =>
          cases known : Effect.localCall ‹Call› with
          | true =>
            rw [ite_eq_left known] at suffix
            exact cont suffix after _
          | false =>
            cases bytes : memCall ‹Call› <;>
              simp [internal, privateMem, known, bytes] at localStep suffix
        all_goals first
          | contradiction
          | exact cont suffix after _
          | exact cont suffix.2 after _
          | exact cont suffix.2 (fun _ => rfl) _
      · exact bad _
    cases i <;> try exact bad _
    case call a =>
      simp only
      split
      · split <;> trivial
      · exact bad _
    case load =>
      simp only [scan, Bool.and_eq_true] at suffix
      simp only
      split
      · refine ⟨fun eq => ?_, ?_⟩
        · subst goal
          cases late <;> simp_all
        intro res
        cases res <;> first | trivial | exact cont suffix.2 after _
      · exact bad _
    case store ty ptr v align _ =>
      simp only [scan, Bool.and_eq_true] at suffix
      simp only
      split
      · refine ⟨suffix.1.1, ?_⟩
        intro res; cases res <;> first | trivial | exact cont suffix.2 id _
      · rename_i _ poison
        refine ⟨?_, suffix.1.1, ?_⟩
        · intro eq none
          have src := suffix.1.2
          cases v <;> simp [eq, none, Solver.EndToEnd.DefinedStores.source, evalScalar] at src poison
        intro res; cases res <;> first | trivial | exact cont suffix.2 id _
      · exact bad _

variable {p : Platform} {d : DeviceSpec} {bind : Hardware.Binding} {c : CpuId}
  {s t : State p d} {l : Label}

private def Transition (goal : Goal) (g : Graph) (code : Code) (b : Entry) (late : Bool)
    (l : Label) (x : Control) : Prop :=
  valid goal g code b late x ∧
  (writes l = true → b.mayWrite = true ∧ valid goal g code b true x) ∧
  (goal = .order → late = true → reads l = false)

private theorem handled {req : EffectRequest} {res : EffectResponse} {k : EffectResponse → Control}
    (ok : safe goal g code b late (.vis req k)) (h : Handle (stacked p) d bind s c req res l t) :
    Transition goal g code b late l (k res) := by
  cases h with
  | read => exact ⟨ok.2 _, by simp [writes], fun eq => by simp [ok.1 eq]⟩
  | write => exact ⟨weaken (ok.2 _) (fun _ => rfl), fun _ => ⟨ok.1, ok.2 _⟩, fun _ _ => rfl⟩
  | writePoison | ioPoison =>
    exact ⟨weaken (ok.2.2 _) (fun _ => rfl), fun _ => ⟨ok.2.1, ok.2.2 _⟩, fun _ _ => rfl⟩
  | fault => exact ⟨ok _, by simp [writes], fun _ _ => rfl⟩
  | io =>
    rename_i dev a bank q space issue route
    simp only [Bus.Access.event, space]
    cases w : a.write <;> simp only [request, w, Bool.false_eq_true, ↓reduceIte] at ok
    · exact ⟨ok.2 _, by simp [writes], fun eq => by simp [ok.1 eq]⟩
    · exact ⟨weaken (ok.2 _) (fun _ => rfl), fun _ => ⟨ok.1, ok.2 _⟩, fun _ _ => rfl⟩

private theorem cpu (h : selected (p := stacked p) (d := d) bind c s l t)
    (ok : valid goal g code b late (s.cpus c).control) :
    Transition goal g code b late l (t.cpus c).control := by
  cases h with
  | tau f x pc edge =>
    rw [pc] at ok
    have good := progress (Hardware.resolve bind s c) ok
    rw [edge] at good
    simp only [setControl, ↓reduceIte]
    exact ⟨good, by simp [writes], fun _ _ => rfl⟩
  | ret => simp [Transition, valid, setControl, reads, writes]
  | vis u f req k res label pc edge run =>
    rw [pc] at ok
    have good := progress (Hardware.resolve bind s c) ok
    rw [edge] at good
    simp only [setControl, ↓reduceIte]
    exact handled good run

/-- Every saved continuation has already accounted for a possible write
by the entire subtree executing above it. -/
private def saved (goal : Goal) (g : Graph) (code : Code) :
    Bool → List (Nat × Control) → Prop
  | _, [] => True
  | late, (i, x) :: xs => ∃ b, code.lookup i = some b ∧ b.sources = none ∧
      valid goal g code b late x ∧ saved goal g code (late || b.mayWrite) xs

private theorem earlier {xs : List (Nat × Control)} {early : Bool}
    (h : saved goal g code late xs) (le : early = true → late = true) :
    saved goal g code early xs := by
  induction xs generalizing early late with
  | nil => trivial
  | cons pair xs ih =>
    obtain ⟨i, x⟩ := pair
    obtain ⟨b, found, empty, cur, tail⟩ := h
    exact ⟨b, found, empty, weaken cur le, ih tail (by simp only [Bool.or_eq_true]; exact Or.imp le id)⟩

/-- A register-dependent proof starts at an actual function entry and
survives arbitrary hardware interleavings until the leaf returns. -/
private def payload (goal : Goal) (bind : Hardware.Binding) (c : CpuId) (b : Entry)
    (s : State p d) : Prop :=
  goal = .defined → b.sources ≠ none → ∀ u,
    Reachable (Hardware.machine (stacked p) d bind) s u →
      Solver.EndToEnd.DefinedStores.NoPoison (u.cpus c).control

private def inv (goal : Goal) (g : Graph) (code : Code) (bind : Hardware.Binding) (c : CpuId)
    (late : Bool) (s : State p d) : Prop :=
  ∃ b, code.lookup (s.cpus c).arch.2.current = some b ∧
    valid goal g code b late (s.cpus c).control ∧ payload goal bind c b s ∧
    saved goal g code (late || b.mayWrite) (s.cpus c).arch.2.saved

private theorem start (ok : checkPart goal g code part = true) (found : part.lookup i = some b)
    (same : code.lookup i = some b) (ready : late = true → b.marked.contains "entry" = true)
    (args : List Word) (rt : Rt) (s : State p d) (c : CpuId) (bind : Hardware.Binding)
    (xs : List (Nat × Control)) (tail : saved goal g code (late || b.mayWrite) xs) :
    ∃ x, enter b.fn args rt = some x ∧ inv goal g code bind c late (switch s c ⟨i, xs⟩ x) := by
  induction part with
  | fork k a b left right =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Code.lookup] at found
    split at found
    · exact left ha found
    exact right hb found
  | leaf k e =>
    simp [Code.lookup] at found
    obtain ⟨rfl, rfl⟩ := found
    simp only [checkPart, Option.any_eq_true, Bool.and_eq_true, Option.isSome_iff_exists] at ok
    obtain ⟨r, _, ⟨⟨_, blk, entry⟩, all⟩, stores⟩ := ok
    let x := Control.running ⟨e.fn, blk, entryState e.fn args rt⟩
    have run : enter e.fn args rt = some x := by simp [enter, entry, x]
    refine ⟨x, run, e, by simpa [switch, DMA.update] using same, ?_, ?_, ?_⟩
    · simp only [switch, DMA.update, ↓reduceIte, x]
      have label := List.find?_some entry
      simp only [beq_iff_eq] at label
      refine ⟨r, _, all, ?_, (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp all blk (List.mem_of_find?_eq_some entry))).2⟩
      rwa [label]
    · intro _ present
      cases keys : e.sources with
      | none => exact (present keys).elim
      | some ns =>
        rw [keys] at stores
        exact (Solver.EndToEnd.DefinedStores.verified (ns := ⟨ns, false⟩) stores (stacked p)
          d bind c (switch s c ⟨i, xs⟩ x)
          ⟨args, rt, by simpa [switch, DMA.update] using run⟩ trivial).reachPost
    · simpa [switch, DMA.update] using tail

private theorem transfer (ok : checkPart goal g code code = true)
    (h : inv goal g code bind c late s) (step : Transfer code.image c s l t) :
    inv goal g code bind c late t := by
  obtain ⟨b, found, cur, _, tail⟩ := h
  cases step with
  | pop pc top =>
    rw [top] at tail
    obtain ⟨caller, hit, empty, resumed, rest⟩ :=
      earlier (early := late) tail (fun le => by simp [le])
    simp only [inv, switch, DMA.update, ↓reduceIte]
    exact ⟨caller, hit, resumed, fun _ ne => (ne empty).elim, rest⟩
  | external pc call ext missing =>
    rw [pc] at cur
    obtain ⟨r, phase, _, _, here⟩ := cur
    simp [ReadOnly.choices, Code.lookup_image, found] at missing
    simp [scan, call, ext, accepts, importOK, missing] at here
  | @invoke f name a rest j body args rt u after pc call ext target callee entry =>
    rw [pc] at cur
    obtain ⟨r, phase, all, prior, here⟩ := cur
    simp [ReadOnly.choices, Code.lookup_image, found] at target
    rw [Code.lookup_image, Option.map_eq_some_iff] at callee
    obtain ⟨dest, hit, rfl⟩ := callee
    simp only [call, scan, ext, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at here
    have allowed := here.1.2
    simp only [accepts, importOK, Bool.and_eq_true] at allowed
    obtain ⟨empty, ⟨_, _⟩, every⟩ := allowed
    have slot := List.all_eq_true.mp every _ target
    simp only [hit, Option.any_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at slot
    have ready : late = true → dest.marked.contains "entry" = true := by
      intro hl
      exact slot.1.1.resolve_left (by simp [prior hl])
    have changed : dest.mayWrite = true → changes code (b.targets a) = true := by
      intro w
      exact List.any_eq_true.mpr ⟨_, target, by simp [hit, w]⟩
    have sub : dest.mayWrite = true → b.mayWrite = true := by
      intro w; exact slot.1.2.resolve_left (by simp [w])
    obtain ⟨x, entered, initial⟩ := start ok hit hit ready args rt s c bind
      (((s.cpus c).arch.2.current, resume f rest after) :: (s.cpus c).arch.2.saved)
      ⟨b, found, by simpa using empty,
        ⟨r, _, all, by simp only [Bool.or_eq_true]; exact Or.imp prior changed, here.2⟩,
        earlier tail (by simp only [Bool.or_eq_true]; exact fun h => h.elim (Or.imp id sub) Or.inr)⟩
    cases Option.some.inj (entry.symm.trans entered)
    exact initial

private theorem lift (ok : checkPart goal g code code = true)
    (h : inv goal g code bind c late s)
    (path : Reachable (ReadOnly.machine code.image p d bind c) s t) :
    inv goal g code bind c late t := by
  refine Reachable.invariant_induction h ?_ t path
  rintro u label v hu (hw | call)
  · obtain ⟨b, found, cur, leaf, tail⟩ := hu
    unfold inv
    rw [ReadOnly.arch hw c]
    refine ⟨b, found, ?_, ?_, tail⟩
    · rcases Solver.EndToEnd.SSA.frame hw c with same | run
      · rwa [same]
      exact (cpu run cur).1
    · rintro eq ne w ⟨tr, steps⟩
      exact leaf eq ne w ⟨label :: tr, .step hw steps⟩
  exact transfer ok hu call

/-- A write by the selected CPU forbids all subsequent reads by that
CPU in this invocation, including those executed by nested calls. -/
def order (img : ReadOnly.Image) (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding)
    (c : CpuId) : Contract (DMA.platform (platform (stacked p)) d) where
  pre _ := True
  post s := ∀ l t, selected bind c s l t → writes l = true →
    ∀ u, Reachable (ReadOnly.machine img p d bind c) t u →
      ∀ label v, selected bind c u label v → reads label = false
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

/-- Exclude poison requests even when a handler would fault. A selected
CPU step cannot introduce a new poison mark in RAM. -/
def defined (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding)
    (c : CpuId) : Contract (DMA.platform (platform (stacked p)) d) where
  pre _ := True
  post s := Solver.EndToEnd.DefinedStores.NoPoison (s.cpus c).control
  rely _ _ := True
  guarantee s t := ∀ l, selected bind c s l t → ∀ a,
    t.memorySys.poison a = true → s.memorySys.poison a = true
  traceSafe _ := True

def contract (goal : Goal) (img : ReadOnly.Image) (p : Platform) (d : DeviceSpec)
    (bind : Hardware.Binding) (c : CpuId) : Contract (DMA.platform (platform (stacked p)) d) :=
  match goal with
  | .order => order img p d bind c
  | .defined => defined p d bind c

private theorem ordered (ok : checkPart .order g code code = true)
    (h : inv .order g code bind c false s) :
    (order code.image p d bind c).post s := by
  intro label u issue write v path nextLabel w read
  obtain ⟨b, found, cur, _, tail⟩ := h
  obtain ⟨changed, after⟩ := (cpu issue cur).2.1 write
  have arch : (u.cpus c).arch = (s.cpus c).arch := by
    cases issue with
    | tau | ret => simp [setControl]
    | vis _ _ _ _ _ _ _ _ run =>
      cases run <;> simp [setControl, DMA.store]
  have initial : inv .order g code bind c true u := by
    unfold inv
    rw [arch]
    exact ⟨b, found, after, by intro eq; contradiction, by simpa [changed] using tail⟩
  obtain ⟨_, _, late, _⟩ := lift ok initial path
  exact (cpu read late).2.2 rfl rfl

private theorem clean (h : inv .defined g code bind c false s) :
    Solver.EndToEnd.DefinedStores.NoPoison (s.cpus c).control := by
  obtain ⟨b, _, cur, leaf, _⟩ := h
  by_cases keys : b.sources = none
  · cases pc : (s.cpus c).control <;> try trivial
    rw [pc] at cur
    intro addr a w k bad
    have good := progress addr cur
    rw [bad] at good
    exact good.1 rfl keys
  exact leaf rfl keys s (.refl _)

private theorem marks (h : inv .defined g code bind c false s) :
    (defined p d bind c).guarantee s t := by
  have safe := clean h
  intro label run a
  cases run with
  | tau | ret => exact id
  | vis u f req k res l pc edge handled =>
    rw [pc] at safe
    cases handled with
    | write =>
      simp only [setControl, DMA.store, DMA.mark]
      split <;> simp
    | writePoison | ioPoison => exact (safe _ _ _ _ edge).elim
    | _ => exact id

def Verified (goal : Goal) (code : Code) : Prop :=
  ∀ i b, code.lookup i = some b →
    ∀ (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId)
      (s : State p d) (args : List Word) (rt : Rt),
      ∃ x, enter b.fn args rt = some x ∧
        ContractSatisfied (ReadOnly.machine code.image p d bind c)
          (switch s c ⟨i, []⟩ x) (contract goal code.image p d bind c)

theorem verified (ok : checkPart goal g code code = true) : Verified goal code := by
  intro i b found p d bind c s args rt
  obtain ⟨x, entered, initial⟩ := start (late := false) ok found found (by simp)
    args rt s c bind [] trivial
  refine ⟨x, entered, ?_⟩
  cases goal with
  | order =>
    exact ⟨trivial, fun _ _ _ _ _ => trivial, fun _ reach => ordered ok (lift ok initial reach),
      fun _ _ _ => trivial⟩
  | defined =>
    exact ⟨trivial, fun _ _ _ reach _ => marks (lift ok initial reach),
      fun _ reach => clean (lift ok initial reach), fun _ _ _ => trivial⟩

/-- Discharge a fresh invocation of any implementation of this import.
Other imports of the same caller may still have outstanding obligations. -/
def Discharged (goal : Goal) (code : Code) (uses : List ReadOnly.Use) : Prop :=
  ∀ u ∈ uses, u.slots ≠ [] ∧ ∀ j ∈ u.slots, ∃ b, code.lookup j = some b ∧
    ∀ (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId)
      (s : State p d) (args : List Word) (rt : Rt), ∃ x, enter b.fn args rt = some x ∧
      ∀ (name : String) (rest : List Assumption) (claim : Prop),
        (AllAssumptionsHold (Solver.EndToEnd.requiresContract (ReadOnly.machine code.image p d bind c)
          (switch s c ⟨j, []⟩ x) name (contract goal code.image p d bind c) :: rest) → claim) →
        AllAssumptionsHold rest → claim

theorem discharge {uses : List ReadOnly.Use} (proof : Verified goal code)
    (ok : uses.all (ReadOnly.ready g code.image) = true) : Discharged goal code uses := by
  intro u mem
  obtain ⟨nonempty, all⟩ := Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok u mem)).2
  refine ⟨by simpa using nonempty, fun j h => ?_⟩
  have hit := List.all_eq_true.mp all j h
  rw [Code.lookup_image, Option.isSome_map] at hit
  obtain ⟨b, found⟩ := Option.isSome_iff_exists.mp hit
  refine ⟨b, found, ?_⟩
  intro p d bind c s args rt
  obtain ⟨x, entry, sat⟩ := proof j b found p d bind c s args rt
  exact ⟨x, entry, fun _ _ _ caller => Solver.EndToEnd.discharge caller sat⟩

end Solver.CallGraph.Memory
