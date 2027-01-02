import Solver.CallGraph.Memory
import Solver.Llvm.Lifetime

/-! Defined shared stores with return-sensitive symbolic imports. Each
activation gets arbitrary word arguments and its own private state. A pop
restores the suspended caller and binds the actual scalar, including poison.
Shared effects use the hardware handlers throughout the call. -/
namespace Solver.CallGraph.Payload
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware Solver.EndToEnd.SSA
open Solver.EndToEnd.DefinedStores (Sources Clean source checkStmt internalClean loaded
  value bindClean NoPoison)
open Memory (Code Entry)

def sources (b : Entry) : Sources := ⟨b.sources.getD [], false⟩

def result (b : Entry) : Term → Bool
  | .ret (some v) => source (sources b) v
  | _ => true

/-- A conditional postcondition on successful returns. Cycles need no
termination argument since a pop must follow a concrete return. -/
def returnsWord (b : Entry) := b.fn.blocks.all fun blk => result b blk.term

def accepts (g : Graph) (code : Code) (r : Row) (b : Entry) (st : Stmt) : Bool :=
  match st.body with
  | .call a =>
    let tracked := st.result.any (sources b).keys.contains
    match scalarCall a with
    | some (op, _) => !tracked || (op.preservesWords && a.args.all (source (sources b)))
    | none => (memCall a).isNone && Memory.importOK g code r b false a &&
      (!tracked || (a.ret.isSome && (b.targets a).all fun j => (code.lookup j).any returnsWord))
  | _ => checkStmt (sources b) st

def blockOK (g : Graph) (code : Code) (r : Row) (b : Entry) (blk : Block) :=
  localTerm blk.term && blk.body.all (accepts g code r b)

def checkPart (g : Graph) (code : Code) : Code → Bool
  | .fork _ a b => checkPart g code a && checkPart g code b
  | .leaf i b => (g.lookup i).any fun r =>
    r.implementation == b.implementation &&
      (b.fn.blocks.find? fun blk => blk.label == "entry").isSome &&
      b.fn.blocks.all (blockOK g code r b)

variable {g : Graph} {code part : Code} {b : Entry} {i : Nat}

theorem combine {a b : Code} (k : Nat) (left : checkPart g code a = true)
    (right : checkPart g code b = true) : checkPart g code (.fork k a b) = true :=
  Bool.and_eq_true_iff.mpr ⟨left, right⟩

def resumeCall (f : Frame) (rest : List Stmt) (name : Option String) (a : Call)
    (v : Scalar) : Control :=
  resume f rest (match a.ret with
    | none => f.rt
    | some ty => f.rt.bindResult name (v.map (maskU ty.bits)))

structure Stack where
  current : Nat
  saved : List (Nat × (Scalar → Control))

abbrev stacked (p : Platform) : Platform := { p with ArchState := p.ArchState × Stack }
abbrev State (p : Platform) (d : DeviceSpec) := System (stacked p) d

variable {p : Platform} {d : DeviceSpec} {bind : Hardware.Binding} {c : CpuId}
  {s t : State p d} {l : Label}

def switch (s : State p d) (c : CpuId) (stk : Stack) (x : Control) : State p d :=
  { s with cpus := DMA.update s.cpus c { s.cpus c with
      arch := ((s.cpus c).arch.1, stk), control := x } }

inductive Transfer (img : ReadOnly.Image) (c : CpuId) : State p d → Label → State p d → Prop where
  | invoke {s : State p d} {f name a rest j b args rt x}
      (pc : (s.cpus c).control = .running f)
      (call : f.block.body = ⟨name, .call a⟩ :: rest)
      (external : (scalarCall a).isSome = false)
      (target : j ∈ ReadOnly.choices img (s.cpus c).arch.2.current a)
      (found : img.lookup j = some b) (entry : enter b.fn args rt = some x) :
      Transfer img c s .tau (switch s c ⟨j, ((s.cpus c).arch.2.current, resumeCall f rest name a) ::
        (s.cpus c).arch.2.saved⟩ x)
  | pop {s : State p d} {v i k tail} (pc : (s.cpus c).control = .halted v)
      (saved : (s.cpus c).arch.2.saved = (i, k) :: tail) :
      Transfer img c s .tau (switch s c ⟨i, tail⟩ (k v))
  | external {s t : State p d} {l f name a rest}
      (pc : (s.cpus c).control = .running f)
      (call : f.block.body = ⟨name, .call a⟩ :: rest)
      (external : (scalarCall a).isSome = false)
      (missing : ReadOnly.choices img (s.cpus c).arch.2.current a = []) :
      Transfer img c s l t

def machine (img : ReadOnly.Image) (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding)
    (c : CpuId) : MachineSemantics (DMA.platform (platform (stacked p)) d) where
  step s l t := Interleave (stacked p) d bind s l t ∨ Transfer img c s l t

private def valid (g : Graph) (code : Code) (b : Entry) : Control → Prop
  | .running f => Clean (sources b) f.rt ∧ f.fn = b.fn ∧
      (returnsWord b = true → result b f.block.term = true) ∧
      ∃ r, f.fn.blocks.all (blockOK g code r b) = true ∧
        f.block.body.all (accepts g code r b) = true
  | .halted v => returnsWord b = true → v ≠ .poison
  | .faulted _ => True

private theorem atBlock {f : Frame} {r : Row} (clean : Clean (sources b) f.rt)
    (same : f.fn = b.fn) (mem : f.block ∈ f.fn.blocks)
    (all : f.fn.blocks.all (blockOK g code r b) = true) :
    valid g code b (.running f) := by
  refine ⟨clean, same, ?_, r, all, (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ mem)).2⟩
  intro h
  rw [same] at mem
  exact List.all_eq_true.mp h _ mem

private theorem returned {rt : Rt} {ty : Ty} {term : Term} {v : Scalar}
    (clean : Clean (sources b) rt) (ok : result b term = true)
    (done : finish rt ty term = some (.done v)) : v ≠ .poison := by
  cases term with
  | ret x =>
    cases x with
    | none => simp [finish] at done; simp [← done]
    | some x =>
      intro bad
      subst v
      exact value clean (v := x) ok ty.bits (by simpa [finish, Option.bind_eq_some_iff] using done)
  | _ => simp [finish, failure, Option.bind_eq_some_iff] at done

private def safe (g : Graph) (code : Code) (b : Entry) : Outcome → Prop
  | .ret v => valid g code b (.halted v)
  | .tau x => valid g code b x
  | .vis req k => (∀ a w, req ≠ .storePoison a w) ∧
      ((∀ n, req ≠ .call n) → ∀ res, valid g code b (k res))

private theorem wordArgs {ns : Sources} {rt : Rt} {w : Nat} {args : List Val} {xs : List Scalar}
    (clean : Clean ns rt) (ok : args.all (source ns) = true)
    (inputs : args.mapM (evalScalar rt w) = some xs) :
    ∃ ws : List Word, xs = ws.map Scalar.word := by
  induction args generalizing xs with
  | nil => cases inputs; exact ⟨[], rfl⟩
  | cons a args ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp [List.mapM_cons, Option.bind_eq_some_iff] at inputs
    obtain ⟨v, hv, vs, hvs, rfl⟩ := inputs
    obtain ⟨ws, rfl⟩ := ih ok.2 hvs
    cases v with
    | poison => exact (value clean ok.1 w hv).elim
    | word x => exact ⟨x :: ws, rfl⟩

theorem scalarDefined {ns : Sources} {rt : Rt} {op : ScalarOp} {w : Nat}
    {args : List Val} {xs : List Scalar} {v : Scalar} (clean : Clean ns rt)
    (known : op.preservesWords = true) (ok : args.all (source ns) = true)
    (inputs : args.mapM (evalScalar rt w) = some xs) (run : op.eval w xs = some v) :
    v ≠ .poison := by
  obtain ⟨ws, rfl⟩ := wordArgs clean ok inputs
  obtain ⟨_, rfl⟩ := ScalarOp.word_of_eval known run
  simp

private theorem progress {f : Frame} (addr : Resolve) (h : valid g code b (.running f)) :
    safe g code b (next addr f) := by
  obtain ⟨clean, same, ret, r, all, here⟩ := h
  have bad (why : String) : safe g code b (fault why) := ⟨by simp, fun _ _ => trivial⟩
  unfold next
  cases body : f.block.body with
  | nil =>
    simp only
    split
    · exact bad _
    split
    · exact bad _
    · exact fun word => returned clean (ret word) (by assumption)
    split
    · exact bad _
    rename_i blk found
    exact atBlock (f := ⟨f.fn, blk, f.rt.arrive f.block.label⟩) clean same
      (List.mem_of_find?_eq_some found) all
  | cons st rest =>
    rw [body, List.all_cons, Bool.and_eq_true] at here
    have cont {t : Rt} (ht : Clean (sources b) t) : valid g code b (resume f rest t) :=
      ⟨ht, same, ret, r, all, here.2⟩
    have ok := here.1
    obtain ⟨name, i⟩ := st
    simp only
    split
    · rename_i localStep
      split
      · rename_i t step
        apply cont
        cases i with
        | call a =>
          rename_i a
          cases parse : scalarCall a with
          | none =>
            have marker : (lifetimeMarker a).isSome = true := by
              cases bytes : memCall a with
              | none => simpa [internal, privateMem, Effect.localCall, parse, bytes] using localStep
              | some _ => simp [accepts, parse, bytes] at ok
            obtain ⟨ptr, found⟩ := Option.isSome_iff_exists.mp marker
            obtain ⟨_, -, rfl⟩ := applyInstr_lifetime found parse step
            exact clean
          | some kind =>
          obtain ⟨op, w⟩ := kind
          have found := parse
          simp only [applyInstr, found, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at step
          obtain ⟨_, inputs, _, run, rfl⟩ := step
          apply bindClean clean
          intro tracked
          simp [accepts, found, tracked] at ok
          exact scalarDefined clean ok.1 (List.all_eq_true.mpr ok.2) inputs run
        | _ =>
          apply internalClean (st := ⟨name, _⟩) clean _ step
          all_goals first | exact ok | cases name <;> simp [Solver.EndToEnd.DefinedStores.LoadResult, sources]
      · exact bad _
    cases i <;> try exact bad _
    case call =>
      simp only
      split
      · split <;> exact ⟨by simp, fun ne => (ne _ rfl).elim⟩
      · exact bad _
    case load ty ptr align _ =>
      simp only
      split
      · refine ⟨by simp, ?_⟩
        intro _ res
        cases res <;> try trivial
        all_goals
          apply cont
          apply loaded (ty := ty) (ptr := ptr) (align := align) clean ok
          cases name <;> simp [Solver.EndToEnd.DefinedStores.LoadResult, sources]
      · exact bad _
    case store ty _ v _ _ =>
      simp only
      have src : checkStmt (sources b) ⟨name, .store ty _ v _⟩ = true := ok
      have ne := value clean (v := v) (Bool.and_eq_true_iff.mp src).2 ty.bits
      split
      · refine ⟨by simp, ?_⟩
        intro _ res
        cases res <;> first | trivial | exact cont clean
      · exact (ne (by assumption)).elim
      · exact bad _

private theorem cpu (step : selected (p := stacked p) (d := d) bind c s l t)
    (h : valid g code b (s.cpus c).control) : valid g code b (t.cpus c).control := by
  cases step with
  | tau f x pc edge | ret f x pc edge =>
    rw [pc] at h
    have good := progress (Hardware.resolve bind s c) h
    rw [edge] at good
    simp only [setControl, ↓reduceIte]
    exact good
  | vis u f req k res label pc edge handled =>
    rw [pc] at h
    have good := progress (Hardware.resolve bind s c) h
    rw [edge] at good
    simp only [setControl, ↓reduceIte]
    apply good.2 _ res
    cases handled <;> simp [request] <;> split <;> simp

/-- Each suspended frame must tolerate every result admitted by its child. -/
private def saved (g : Graph) (code : Code) : Entry → List (Nat × (Scalar → Control)) → Prop
  | _, [] => True
  | b, (i, k) :: xs => ∃ caller, code.lookup i = some caller ∧
      (∀ v, (returnsWord b = true → v ≠ .poison) → valid g code caller (k v)) ∧
      saved g code caller xs

private def inv (g : Graph) (code : Code) (c : CpuId) (s : State p d) : Prop :=
  ∃ b, code.lookup (s.cpus c).arch.2.current = some b ∧
    valid g code b (s.cpus c).control ∧ saved g code b (s.cpus c).arch.2.saved

private theorem start (ok : checkPart g code part = true) (found : part.lookup i = some b)
    (args : List Word) (rt : Rt) :
    ∃ x, enter b.fn args rt = some x ∧ valid g code b x := by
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
    obtain ⟨r, _, ⟨_, blk, entry⟩, all⟩ := ok
    refine ⟨.running ⟨e.fn, blk, entryState e.fn args rt⟩, by simp [enter, entry],
      atBlock ?_ rfl (List.mem_of_find?_eq_some entry) all⟩
    intro n _ bad
    obtain ⟨x, found, eq⟩ := Option.map_eq_some_iff.mp bad
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    contradiction

private theorem transfer (ok : checkPart g code code = true) (h : inv g code c s)
    (step : Transfer code.image c s l t) : inv g code c t := by
  obtain ⟨b, found, cur, tail⟩ := h
  cases step with
  | pop pc top =>
    rw [pc] at cur
    rw [top] at tail
    obtain ⟨caller, hit, resumeOK, rest⟩ := tail
    simp only [inv, switch, DMA.update, ↓reduceIte]
    exact ⟨caller, hit, resumeOK _ cur, rest⟩
  | external pc call ext missing =>
    simp at ext
    rw [pc] at cur
    obtain ⟨_, _, _, r, _, here⟩ := cur
    simp [ReadOnly.choices, Code.lookup_image, found] at missing
    simp [call, accepts, ext, Memory.importOK, missing] at here
  | @invoke f name a rest j body args rt x pc call ext target callee entry =>
    simp at ext
    rw [pc] at cur
    obtain ⟨clean, same, ret, r, all, here⟩ := cur
    simp [ReadOnly.choices, Code.lookup_image, found] at target
    rw [Code.lookup_image, Option.map_eq_some_iff] at callee
    obtain ⟨dest, hit, rfl⟩ := callee
    obtain ⟨y, entered, initial⟩ := start ok hit args rt
    cases Option.some.inj (entry.symm.trans entered)
    simp only [call, List.all_cons, accepts, ext, Bool.and_eq_true] at here
    simp only [inv, switch, DMA.update, ↓reduceIte]
    refine ⟨dest, hit, initial, b, found, ?_, tail⟩
    intro v word
    unfold resumeCall
    refine ⟨?_, same, ret, r, all, here.2⟩
    cases a.ret with
    | none => exact clean
    | some ty =>
      apply bindClean clean
      intro key
      have every := (Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp here.1.2).resolve_left
        (by simp [key]))).2
      have good : returnsWord dest = true := by simpa [hit] using List.all_eq_true.mp every j target
      have ne := word good
      cases v <;> simp [Scalar.map] at ne ⊢

private theorem cleanAt (h : inv g code c s) : NoPoison (s.cpus c).control := by
  obtain ⟨b, _, cur, _⟩ := h
  cases pc : (s.cpus c).control <;> try trivial
  rw [pc] at cur
  intro addr a w k bad
  have good := progress addr cur
  rw [bad] at good
  exact good.1 a w rfl

open Solver.EndToEnd.DefinedStores (contract marks)

def Verified (code : Code) : Prop :=
  ∀ i b, code.lookup i = some b →
    ∀ (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId)
      (s : State p d) (args : List Word) (rt : Rt),
      ∃ x, enter b.fn args rt = some x ∧
        ContractSatisfied (machine code.image p d bind c)
          (switch s c ⟨i, []⟩ x) (contract (stacked p) d bind c b.fn)

theorem verified (ok : checkPart g code code = true) : Verified code := by
  intro i b found p d bind c s args rt
  obtain ⟨x, entered, initial⟩ := start ok found args rt
  let init := switch s c ⟨i, []⟩ x
  have base : inv g code c init := by
    simp only [init, inv, switch, DMA.update, ↓reduceIte]
    exact ⟨b, found, initial, trivial⟩
  have lift : ∀ u, Reachable (machine code.image p d bind c) init u → inv g code c u := by
    refine Reachable.invariant_induction base ?_
    rintro u label v hu (hw | call)
    · obtain ⟨e, hit, cur, tail⟩ := hu
      unfold inv
      rw [ReadOnly.arch hw c]
      refine ⟨e, hit, ?_, tail⟩
      rcases Solver.EndToEnd.SSA.frame hw c with same | run
      · rwa [same]
      exact cpu run cur
    exact transfer ok hu call
  exact ⟨x, entered, ⟨args, rt, by simpa [switch, DMA.update] using entered⟩,
    fun u _ _ reach _ => marks (cleanAt (lift u reach)), fun u reach => cleanAt (lift u reach),
    fun _ _ _ => trivial⟩

/-- Discharge each candidate implementation at a fresh entry, independently
of other open imports in the caller. -/
def Discharged (code : Code) (uses : List ReadOnly.Use) : Prop :=
  ∀ u ∈ uses, u.slots ≠ [] ∧ ∀ j ∈ u.slots, ∃ b, code.lookup j = some b ∧
    ∀ (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId)
      (s : State p d) (args : List Word) (rt : Rt), ∃ x, enter b.fn args rt = some x ∧
      ∀ (name : String) (rest : List Assumption) (claim : Prop),
        (AllAssumptionsHold (Solver.EndToEnd.requiresContract (machine code.image p d bind c)
          (switch s c ⟨j, []⟩ x) name (contract (stacked p) d bind c b.fn) :: rest) → claim) →
        AllAssumptionsHold rest → claim

theorem discharge {uses : List ReadOnly.Use} (proof : Verified code)
    (ok : uses.all (ReadOnly.ready g code.image) = true) : Discharged code uses := by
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

end Solver.CallGraph.Payload
