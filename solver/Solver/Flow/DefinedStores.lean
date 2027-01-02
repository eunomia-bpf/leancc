import Solver.Flow.Dispatch
import Solver.Flow.SSA

/-! Defined payloads at shared stores, including across loop back edges.
A certificate names registers whose every binding must be concrete. Loads
may return poison and arbitrary registers outside this set may carry it. -/
namespace Solver.EndToEnd.DefinedStores
open Solver.EndToEnd.SSA
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect

structure Sources where
  keys : List String
  loads : Bool

def source (ns : Sources) : Val → Bool
  | .reg n => ns.keys.contains n
  | .poison | .undef => false
  | _ => true

def totalOp : BinOp → Bool
  | .add | .sub | .mul | .and | .or | .xor => true
  | _ => false

def produces (ns : Sources) : Instr → Bool
  | .load .. => ns.loads
  | .freeze .. => true
  | .phi _ inc => inc.all fun e => Dispatch.known [] e.1
  | .binop op fl _ a b =>
    totalOp op && !fl.nsw && !fl.nuw && !fl.disjoint && source ns a && source ns b
  | .icmp _ _ a b => source ns a && source ns b
  | .select c _ a b => source ns c && source ns a && source ns b
  | .zext _ _ v false | .sext _ _ v | .ptrtoint _ v => source ns v
  | .trunc _ _ v fl => !fl.nsw && !fl.nuw && source ns v
  | .gep _ base steps => source ns base && steps.all fun s => source ns s.value
  | _ => false

def checkStmt (ns : Sources) (st : Stmt) : Bool :=
  (!(st.result.any ns.keys.contains) || produces ns st.body) &&
  match st.body with
  | .store _ _ v _ => source ns v
  | .call a => external a || (scalarCall a).isSome || (lifetimeMarker a).isSome
  | .extram .. => false
  | _ => true

private def usesReg (n : String) : Val → Bool
  | .reg m => m == n
  | _ => false

/-- If the loaded value is poison, a final comparison propagates it to
the branch and no successor can execute. No store may intervene. -/
def guarded : Stmt → List Stmt → Term → Bool
  | ⟨some n, .load ..⟩, [⟨some k, .icmp _ _ x y⟩], .cbr (.reg flag) _ _ =>
    k == flag && (usesReg n x || usesReg n y)
  | _, _, _ => false

def checkSeq (ns : Sources) (term : Term) : List Stmt → Bool
  | [] => true
  | st :: rest => (checkStmt ns st || guarded st rest term) && checkSeq ns term rest

def checkBody (fn : Fn) (ns : Sources) : Bool :=
  fn.blocks.any (fun b => b.label == "entry") &&
  fn.blocks.all fun b => localTerm b.term && checkSeq ns b.term b.body

def check (fn : Fn) (ns : Sources) : Bool :=
  checkBody fn ns && fn.blocks.all fun b => b.body.all fun st =>
    match st.body with
    | .call a => (scalarCall a).isSome || (lifetimeMarker a).isSome
    | _ => true

/-- Return steps preserve visible bindings, not shadowed entries of the list. -/
def Clean (ns : Sources) (r : Rt) : Prop :=
  ∀ n ∈ ns.keys, r.get n ≠ some .poison

variable {ns : Sources} {r t : Rt}

theorem value (h : Clean ns r) {v : Val} (ok : source ns v = true) (w : Nat) :
    evalScalar r w v ≠ some .poison := by
  cases v <;> simp [evalScalar, source] at *
  exact h _ ok

private theorem preserved {name : Option String} (h : Clean ns r)
    (fresh : name.any ns.keys.contains = false)
    (keeps : ∀ m, name ≠ some m → t.get m = r.get m) : Clean ns t := by
  intro m key
  rw [keeps m (by rintro rfl; simp [key] at fresh)]
  exact h m key

theorem bindClean {name : Option String} {v : Scalar} (h : Clean ns r)
    (ok : name.any ns.keys.contains = true → v ≠ .poison) :
    Clean ns (r.bindResult name v) := by
  cases name with
  | none => exact h
  | some n =>
    intro m key
    by_cases eq : m = n
    · subst m
      simpa [Rt.bindResult, Rt.set, Rt.get] using ok (by simp [key])
    · exact (Dispatch.other v eq).symm ▸ h m key

private theorem unchanged {name : Option String} {i : Instr}
    (h : Clean ns r) (fresh : name.any ns.keys.contains = false)
    (allowed : checkStmt ns ⟨name, i⟩ = true)
    (step : applyInstr r name i = some t) : Clean ns t := by
  apply preserved h fresh
  intro m ne
  apply Dispatch.keep _ step ne
  cases i <;> first | rfl | simp [checkStmt] at allowed

private theorem concrete {a : Val} {w : Nat} {x : Scalar} (h : Clean ns r)
    (ok : source ns a = true) (hx : evalScalar r w a = some x) : ∃ n, x = .word n := by
  cases x with
  | word n => exact ⟨n, rfl⟩
  | poison => exact (value h ok w hx).elim

/-- Each index is evaluated at its own width. This says nothing about
whether the address computation itself succeeds. -/
theorem gepIndices {steps : List GepStep} {xs : List Scalar} (h : Clean ns r)
    (ok : steps.all (fun s => source ns s.value) = true)
    (run : steps.mapM (fun s => evalScalar r s.ty.bits s.value) = some xs) :
    xs.contains .poison = false := by
  induction steps generalizing xs with
  | nil => cases run; rfl
  | cons s steps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp [List.mapM_cons, Option.bind_eq_some_iff] at run
    obtain ⟨_, hx, _, rest, rfl⟩ := run
    obtain ⟨x, rfl⟩ := concrete h ok.1 hx
    simpa [List.contains_cons, show (Scalar.poison == Scalar.word x) = false from rfl] using
      ih ok.2 rest

private theorem total {op : BinOp} {fl : Flags} {w x y} {z : Scalar}
    (good : totalOp op = true) (s : fl.nsw = false) (u : fl.nuw = false) (d : fl.disjoint = false)
    (eq : evalBinary op fl w (.word x) (.word y) = some z) : z ≠ .poison := by
  intro bad
  subst z
  cases op <;> simp [totalOp] at good <;> simp [evalBinary, deferred, evalBinop, s, u, d] at eq

/-- Only a load into a tracked register needs a defined result. Faults
and halted controls have no successor register file. -/
def LoadResult (ns : Sources) (st : Stmt) (t : Rt) : Prop :=
  match st with
  | ⟨some n, .load ..⟩ => ns.loads = true → n ∈ ns.keys → t.get n ≠ some .poison
  | _ => True

def ReadStep (ns : Sources) (f : Frame) (after : Control) : Prop :=
  match f.block.body, after with
  | st :: _, .running g => LoadResult ns st g.rt
  | _, _ => True

theorem loaded {name : Option String} {ty ptr align} {v : Scalar}
    (h : Clean ns r) (ok : checkStmt ns ⟨name, .load ty ptr align⟩ = true)
    (read : LoadResult ns ⟨name, .load ty ptr align⟩ (r.bindResult name v)) :
    Clean ns (r.bindResult name v) := by
  apply bindClean h
  intro key
  have enabled : ns.loads = true := by simpa [key, produces] using (Bool.and_eq_true_iff.mp ok).1
  cases name with
  | none => contradiction
  | some n =>
    have result := read enabled (by simpa using key)
    simpa [Rt.get, Rt.bindResult, Rt.set] using result

theorem internalClean {st : Stmt} (h : Clean ns r) (ok : checkStmt ns st = true)
    (step : applyInstr r st.result st.body = some t) (read : LoadResult ns st t) : Clean ns t := by
  obtain ⟨name, i⟩ := st
  cases key : name.any ns.keys.contains with
  | false => exact unchanged h key ok step
  | true =>
    have good : produces ns i = true := by simpa [key] using (Bool.and_eq_true_iff.mp ok).1
    cases i <;> simp [produces] at good
    case phi =>
      obtain ⟨v, regs⟩ := Dispatch.literalPhi (List.all_eq_true.mpr fun e => good e.1 e.2) step
      intro m mem
      unfold Rt.get
      rw [regs]
      exact bindClean h (by simp) m mem
    all_goals
      simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at step
    case load =>
      obtain ⟨_, _, _, _, rfl⟩ := step
      exact loaded h ok read
    case gep elem _ steps =>
      obtain ⟨_, hb, _, hi, step⟩ := step
      obtain ⟨x, rfl⟩ := concrete h good.1 hb
      have indices := gepIndices h (List.all_eq_true.mpr good.2) hi
      simp [indices, Scalar.concrete] at step
      cases he : gepOf r.mem elem x r steps <;> rw [he] at step <;> cases step
      apply bindClean h
      simp
    case binop =>
      obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := step
      obtain ⟨⟨⟨⟨⟨op, signed⟩, unsigned⟩, separate⟩, left⟩, right⟩ := good
      obtain ⟨_, rfl⟩ := concrete h left hx
      obtain ⟨_, rfl⟩ := concrete h right hy
      exact bindClean h (fun _ => total op signed unsigned separate hz)
    case icmp =>
      obtain ⟨x, hx, y, hy, step⟩ := step
      obtain ⟨_, rfl⟩ := concrete h good.1 hx
      obtain ⟨_, rfl⟩ := concrete h good.2 hy
      cases step
      apply bindClean h
      simp
    case select =>
      obtain ⟨x, hx, step⟩ := step
      obtain ⟨_, rfl⟩ := concrete h good.1.1 hx
      simp only at step
      split at step
      · cases step; apply bindClean h; simp
      split at step <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at step
      · obtain ⟨_, hy, rfl⟩ := step
        obtain ⟨_, rfl⟩ := concrete h good.1.2 hy
        apply bindClean h; simp
      · obtain ⟨_, hy, rfl⟩ := step
        obtain ⟨_, rfl⟩ := concrete h good.2 hy
        apply bindClean h; simp
    case freeze =>
      split at step
      · cases step; apply bindClean h; simp [Scalar.freeze]
      · simp only [Option.bind_eq_some_iff, Option.some.injEq] at step
        obtain ⟨x, _, rfl⟩ := step
        apply bindClean h; cases x <;> simp [Scalar.freeze]
    case ptrtoint tw v =>
      obtain ⟨x, hx, y, cast, rfl⟩ := step
      obtain ⟨_, rfl⟩ := concrete h good hx
      simp only [evalPtrtoint] at cast
      split at cast <;> cases cast
      apply bindClean h
      simp
    all_goals obtain ⟨x, hx, rfl⟩ := step
    case zext fw tw v neg =>
      cases neg <;> simp at good
      obtain ⟨_, rfl⟩ := concrete h good hx
      apply bindClean h
      simp [evalZext, Scalar.map]
    case trunc fw tw v fl =>
      have ne := value h good.2 fw
      apply bindClean h
      cases x <;> simp [evalTrunc, good.1.1, good.1.2]
      exact (ne hx).elim
    all_goals
      have ne := value h good
      apply bindClean h
      cases x <;> simp [Scalar.map]
      exact (ne _ hx).elim

/-- The only alternatives to a clean register file are one comparison
followed by a failing branch, or the failing branch itself. -/
private inductive Blocked (f : Frame) : Prop where
  | branch (k yes no)
      (body : f.block.body = []) (term : f.block.term = .cbr (.reg k) yes no)
      (bad : f.rt.get k = some .poison)
  | test (k yes no pred ty x y)
      (body : f.block.body = [⟨some k, .icmp pred ty x y⟩])
      (term : f.block.term = .cbr (.reg k) yes no)
      (bad : ∀ w, evalScalar f.rt w x = some .poison ∨ evalScalar f.rt w y = some .poison)

private def Inv (ns : Sources) : Control → Prop
  | .running f => (Clean ns f.rt ∧ checkSeq ns f.block.term f.block.body = true ∧
      checkBody f.fn ns = true) ∨ Blocked f
  | _ => True

private theorem guardedLoad {f : Frame} {name ty ptr align rest} {v : Scalar}
    (h : Clean ns f.rt)
    (guardedRead : guarded ⟨name, .load ty ptr align⟩ rest f.block.term = true)
    (tailOK : checkSeq ns f.block.term rest = true) (checked : checkBody f.fn ns = true) :
    Inv ns (resume f rest (f.rt.bindResult name v)) := by
  cases v with
  | word => exact .inl ⟨bindClean h (by simp), tailOK, checked⟩
  | poison =>
    unfold guarded at guardedRead
    split at guardedRead
    · rename_i _ k pred cmp x y flag yes no stmt term
      cases stmt
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at guardedRead
      obtain ⟨rfl, operands⟩ := guardedRead
      right
      refine .test k yes no pred cmp x y rfl ?_ ?_
      · exact term
      · intro w
        rcases operands with same | same
        · cases x <;> simp [usesReg] at same
          subst_vars
          simp [evalScalar, Rt.get, Rt.bindResult, Rt.set]
        · cases y <;> simp [usesReg] at same
          subst_vars
          simp [evalScalar, Rt.get, Rt.bindResult, Rt.set]
    · contradiction

private def Safe (ns : Sources) (f : Frame) : Outcome → Prop
  | .ret _ => True
  | .tau t => ReadStep ns f t → Inv ns t
  | .vis req k => (∀ a w, req ≠ .storePoison a w) ∧ ∀ res, ReadStep ns f (k res) → Inv ns (k res)

private theorem safeFault {f : Frame} (why : String) : Safe ns f (fault why) := by
  simp [fault, Safe, Inv]

private theorem blockedNext {f : Frame} (blocked : Blocked f) (resolve : Resolve) :
    Safe ns f (next resolve f) := by
  cases blocked with
  | branch k yes no body term bad =>
    simp [next, body, term, localTerm, finish, controlWord, evalVal, evalScalar, bad, Scalar.concrete,
      fault, Safe, Inv]
  | test k yes no pred ty x y body term bad =>
    simp only [next, body, internal, ↓reduceIte]
    split
    · rename_i t step
      intro _
      right
      refine .branch k yes no rfl term ?_
      simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff] at step
      obtain ⟨a, ha, b, hb, bind⟩ := step
      specialize bad (if ty == 0 then 32 else ty)
      rw [ha, hb] at bad
      cases a <;> cases b <;> simp [Rt.bindResult, Rt.set] at bad bind
      all_goals subst t; simp [Rt.get]
    · exact safeFault _

private theorem safeNext {f : Frame} (inv : Inv ns (.running f)) (resolve : Resolve) :
    Safe ns f (next resolve f) := by
  rcases inv with ⟨h, all, checked⟩ | blocked
  case inr => exact blockedNext blocked resolve
  unfold next
  cases body : f.block.body with
  | nil =>
    simp only
    split
    · apply safeFault
    split
    · apply safeFault
    · trivial
    split
    · apply safeFault
    rename_i b found
    have blocks := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2
    exact fun _ => .inl ⟨h, (Bool.and_eq_true_iff.mp (blocks b (List.mem_of_find?_eq_some found))).2, checked⟩
  | cons st rest =>
    rw [body, checkSeq, Bool.and_eq_true] at all
    have cont {u : Rt} (hu : Clean ns u) : Inv ns (resume f rest u) :=
      .inl ⟨hu, all.2, checked⟩
    have ok := Bool.or_eq_true_iff.mp all.1
    simp only
    split
    · split
      · intro read
        rename_i t step
        rcases ok with ordinary | guard
        · exact cont (internalClean h ordinary step (by
            simpa only [ReadStep, body, resume] using read))
        obtain ⟨name, i⟩ := st
        cases i <;> try simp [guarded] at guard
        simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at step
        obtain ⟨_, _, _, _, rfl⟩ := step
        exact guardedLoad h guard all.2 checked
      · apply safeFault
    obtain ⟨name, i⟩ := st
    cases i <;> try exact safeFault _
    case call a =>
      have ok := ok.resolve_right (by simp [guarded])
      have fresh : name.any ns.keys.contains = false := by
        simpa [produces] using (Bool.and_eq_true_iff.mp ok).1
      simp only
      split
      · split <;>
        · refine ⟨by simp, ?_⟩
          intro res _
          cases res <;> simp only
          all_goals repeat' split
          all_goals first
            | trivial
            | exact cont h
            | exact cont (bindClean h (by simp [fresh]))
      · apply safeFault
    case load =>
      simp only
      split
      · refine ⟨by simp, ?_⟩
        intro res read
        cases res <;> try trivial
        all_goals
          rcases ok with ok | guard
          case inr => exact guardedLoad h guard all.2 checked
          apply cont
          apply loaded h ok
          simpa [ReadStep, body, resume] using read
      · apply safeFault
    case store ty _ v _ _ =>
      simp only
      have ok := ok.resolve_right (by simp [guarded])
      have ne := value h (v := v) (Bool.and_eq_true_iff.mp ok).2 ty.bits
      split
      · refine ⟨by simp, ?_⟩
        intro res _
        cases res <;> first | trivial | exact cont h
      · exact (ne (by assumption)).elim
      · apply safeFault

variable {p : Platform} {d : DeviceSpec} {b : Hardware.Binding} {c : CpuId}
  {s t : Hardware.System p d} {l : Label} {fn : Fn}

private def Advance (ns : Sources) (before : Control) (_ : Label) (after : Control) : Prop :=
  ∃ f resolve, before = .running f ∧ ReadStep ns f after ∧
    match next resolve f with
    | .tau x => after = x
    | .ret v => after = .halted v
    | .vis _ k => ∃ res, after = k res

def reads (p : Platform) (d : DeviceSpec) (c : CpuId) (ns : Sources) :
    Contract (DMA.platform (platform p) d) where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s t := (t.cpus c).control ≠ (s.cpus c).control →
    ∀ f, (s.cpus c).control = .running f → ReadStep ns f (t.cpus c).control
  traceSafe _ := True

private theorem advanceStep (c : CpuId) (read : (reads p d c ns).guarantee s t)
    (step : Hardware.Interleave p d b s l t) :
    (t.cpus c).control = (s.cpus c).control ∨
      Advance ns (s.cpus c).control l (t.cpus c).control := by
  rcases frame step c with same | cpu
  · exact .inl same
  by_cases same : (t.cpus c).control = (s.cpus c).control
  · exact .inl same
  have read := read same
  right
  cases cpu with
  | tau f x pc h | ret f x pc h =>
    exact ⟨f, _, pc, read f pc, by rw [h]; simp [setControl]⟩
  | vis u f req k res l pc h _ =>
    exact ⟨f, _, pc, read f pc, by rw [h]; exact ⟨res, by simp [setControl]⟩⟩

private theorem preserve (x : Control) (l : Label) (y : Control)
    (inv : Inv ns x) (step : Advance ns x l y) : Inv ns y := by
  obtain ⟨f, resolve, rfl, read, edge⟩ := step
  have safe := safeNext inv resolve
  cases h : next resolve f <;> rw [h] at edge safe
  · subst y; trivial
  · subst y; exact safe read
  · obtain ⟨res, rfl⟩ := edge
    exact safe.2 res read

/-- The CPU cannot even request a poison store, independent of translation
and whether a RAM or device handler would accept the access. -/
def NoPoison : Control → Prop
  | .running f => ∀ resolve a w k, next resolve f ≠ .vis (.storePoison a w) k
  | _ => True

def Entry (fn : Fn) (x : Control) : Prop :=
  ∃ args r, enter fn args r = some x

private theorem initial {x : Control} (ok : checkBody fn ns = true)
    (start : Entry fn x) : Inv ns x := by
  obtain ⟨args, r, start⟩ := start
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at start
  obtain ⟨blk, found, rfl⟩ := start
  have blocks := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  refine .inl ⟨?_, (Bool.and_eq_true_iff.mp (blocks blk (List.mem_of_find?_eq_some found))).2, ok⟩
  intro n _ bad
  obtain ⟨x, found, eq⟩ := Option.map_eq_some_iff.mp bad
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  contradiction

/-- An LLVM step by this CPU can clear RAM marks but cannot set any.
The guarantee is scoped to its transitions, even when the system also
admits a raw write with an identical event label. -/
def contract (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (fn : Fn) : Contract (DMA.platform (platform p) d) where
  pre s := Entry fn (s.cpus c).control
  post s := NoPoison (s.cpus c).control
  rely _ _ := True
  guarantee s t := ∀ l, Effect.Step (DMA.platform p d) (Hardware.resolve b s c)
    (Hardware.Handle p d b) c s l t → ∀ a, t.memorySys.poison a = true → s.memorySys.poison a = true
  traceSafe _ := True

theorem marks (safe : NoPoison (s.cpus c).control) :
    (contract p d b c fn).guarantee s t := by
  intro label cpu a
  cases cpu with
  | tau | ret => exact id
  | vis u f req k res l pc h handled =>
    rw [pc] at safe
    cases handled with
    | write =>
      simp only [setControl, DMA.store, DMA.mark]
      split <;> simp
    | writePoison | ioPoison => exact (safe _ _ _ _ h).elim
    | _ => exact id

/-- An explicit implementation obligation only for load-dependent payloads. -/
def residual (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (s : Hardware.System p d) (ns : Sources) : List Assumption :=
  if ns.loads then
    [⟨"defined load results", .softwareContract,
      ContractSatisfied (Hardware.machine p d b) s (reads p d c ns)⟩]
  else []

private theorem readGuarantee
    (holds : AllAssumptionsHold (residual p d b c s ns))
    {u : Hardware.System p d} (reach : Reachable (Hardware.machine p d b) s u)
    (step : Hardware.Interleave p d b u l t) : (reads p d c ns).guarantee u t := by
  unfold residual at holds
  split at holds
  · exact (show ContractSatisfied (Hardware.machine p d b) s (reads p d c ns) from
      holds.1).stepGuar u l t reach step
  rename_i off
  intro _ f _
  unfold ReadStep
  split
  · unfold LoadResult
    split <;> simp [off]
  · trivial

def Verified (fn : Fn) (ns : Sources) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (s : Hardware.System p d), Entry fn (s.cpus c).control →
      AllAssumptionsHold (residual p d b c s ns) →
      ContractSatisfied (Hardware.machine p d b) s (contract p d b c fn)

theorem verified (ok : check fn ns = true) : Verified fn ns := by
  intro p d b c s start holds
  -- Contract guarantees apply at reachable sources. Retain precisely
  -- those edges and transport every run from the original entry.
  let M := Hardware.machine p d b
  let R : MachineSemantics (DMA.platform (platform p) d) :=
    ⟨fun u l t => Reachable M s u ∧ M.step u l t⟩
  have runs := Reachable.invariant_induction (M := M) (init := s)
    (Inv := fun u => Reachable M s u ∧ Reachable R s u)
    ⟨.refl _, .refl _⟩ (fun _ _ _ h step => ⟨h.1.step step, h.2.step ⟨h.1, step⟩⟩)
  have post : ∀ t, Reachable M s t → NoPoison (t.cpus c).control := by
    intro t reach
    have inv := View.frameLift_sound (M := R)
      (fun u => (u.cpus c).control) (Advance ns)
      (fun _ _ _ step => advanceStep c (readGuarantee holds step.1 step.2) step.2)
      (initial (Bool.and_eq_true_iff.mp ok).1 start) preserve t (runs t reach).2
    cases pc : (t.cpus c).control <;> rw [pc] at inv
    · intro resolve a w k bad
      have safe := safeNext inv resolve
      rw [bad] at safe
      exact safe.1 a w rfl
    · trivial
    · trivial
  exact ⟨start, fun u _ _ reach _ => marks (post u reach), post, fun _ _ _ => trivial⟩

/-- A returning callee can replace all of memory and its own result. The
empty-ledger proof covers the invoking CPU's stores only. -/
def VerifiedReturning (fn : Fn) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (s : Hardware.System p d), Entry fn (s.cpus c).control →
      ContractSatisfied (Dispatch.returning p d b c) s (contract p d b c fn)

theorem verifiedReturning {keys : List String} (ok : checkBody fn ⟨keys, false⟩ = true) :
    VerifiedReturning fn := by
  intro p d b c s start
  let ns : Sources := ⟨keys, false⟩
  let M := Dispatch.returning p d b c
  have post : ∀ t, Reachable M s t → NoPoison (t.cpus c).control := by
    intro t reach
    have inv : Inv ns (t.cpus c).control := by
      refine Reachable.invariant_induction (M := M) (init := s)
        (Inv := fun u => Inv ns (u.cpus c).control) (initial ok start) ?_ t reach
      intro u l v h edge
      rcases edge with hw | ret
      · have read : (reads p d c ns).guarantee u v := by
          intro _ f _
          unfold ReadStep
          split
          · unfold LoadResult
            split <;> simp [ns]
          · trivial
        rcases advanceStep c read hw with same | step
        · exact same.symm ▸ h
        exact preserve _ _ _ h step
      · cases ret with
        | resume w f name a rest rt pc body _ keeps =>
          rw [pc] at h
          rcases h with ⟨clean, here, checked⟩ | blocked
          case inr => cases blocked <;> simp_all
          rw [body, checkSeq, Bool.and_eq_true] at here
          have ok := (Bool.or_eq_true_iff.mp here.1).resolve_right (by simp [guarded])
          have fresh : name.any ns.keys.contains = false := by
            simpa [produces] using (Bool.and_eq_true_iff.mp ok).1
          simp only [setControl, ↓reduceIte]
          exact .inl ⟨preserved clean fresh keeps, here.2, checked⟩
    cases pc : (t.cpus c).control <;> rw [pc] at inv
    · intro resolve a w k bad
      have safe := safeNext inv resolve
      rw [bad] at safe
      exact safe.1 a w rfl
    · trivial
    · trivial
  exact ⟨start, fun u _ _ reach _ => marks (post u reach), post, fun _ _ _ => trivial⟩

theorem Verified.discharge {name : String} {rest : List Assumption} {goal : Prop}
    (proof : Verified fn ns) (start : Entry fn (s.cpus c).control)
    (caller : AllAssumptionsHold
      (⟨name, .softwareContract, ContractSatisfied (Hardware.machine p d b) s
        (contract p d b c fn)⟩ :: rest) → goal)
    (holds : AllAssumptionsHold (residual p d b c s ns)) :
    AllAssumptionsHold rest → goal :=
  contract_discharge_sound caller (proof p d b c s start holds)

end Solver.EndToEnd.DefinedStores
