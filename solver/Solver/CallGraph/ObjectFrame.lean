import Solver.CallGraph.SccSummary
import Solver.Llvm.Private
import Solver.Llvm.Symbolic.Reader
import Solver.Llvm.Summary

/-! A call borrows a field for the duration of one activation. The block
classification and the projection of machine steps (including interference)
are binding obligations. Different abstract objects cannot denote the same
block. Multiple concrete blocks may have the same abstract identity. -/
namespace Solver.CallGraph.ObjectFrame
open Solver.Core Klean.Llvm

inductive Object where
  | stack (id : Nat)
  | heap (id : Nat)
  | global (id : Nat)
  deriving DecidableEq

structure Region where
  obj : Object
  offset : Nat
  width : Nat

inductive Write where
  | field (r : Region)
  | shared

def Write.apart (r : Region) : Write → Bool
  | .field w => decide (w.obj ≠ r.obj ∨ w.offset + w.width ≤ r.offset ∨
      r.offset + r.width ≤ w.offset)
  | .shared => match r.obj with
    | .stack _ => true
    | _ => false

def Write.covers (obj : Object) (off size : Nat) : Write → Prop
  | .field w => obj = w.obj ∧ w.offset ≤ off ∧ off + size ≤ w.offset + w.width
  | .shared => ∀ i, obj ≠ .stack i

theorem separate {owner : Nat → Object} {r : Region} {w : Write} {b c off size : Nat}
    (owned : owner b = r.obj) (ok : w.apart r = true)
    (hit : w.covers (owner c) off size) : Apart c off size b r.offset r.width := by
  by_cases eq : c = b
  · subst c
    rw [owned] at hit
    cases w with
    | field f =>
      simp only [Write.apart, decide_eq_true_eq] at ok
      obtain ⟨same, lo, hi⟩ := hit
      rw [same] at ok
      simp only [ne_eq, not_true_eq_false, false_or] at ok
      unfold Apart
      omega
    | shared =>
      cases e : r.obj with
      | stack i => exact False.elim (hit i e)
      | _ => simp [Write.apart, e] at ok
  exact .inl eq

variable {P : Platform} {M : MachineSemantics P}

structure Borrow (P : Platform) where
  project : MachineState P → Mem
  owner : Nat → Object
  block : Nat
  slot : Region
  writes : List Write

def Borrow.read (a : Borrow P) (s : MachineState P) :=
  ((a.project s).loadLE a.block a.slot.offset a.slot.width,
   (a.project s).hasPoison a.block a.slot.offset a.slot.width)

/-- A write summary covers arbitrary subranges and arbitrary payloads,
including poison. Calls can take any number of such steps. -/
def Borrow.step (a : Borrow P) (m : Mem) (_ : Label) (u : Mem) : Prop :=
  ∃ w ∈ a.writes, ∃ c off n v poison, w.covers (a.owner c) off n ∧
    m.storeLE c off n v poison = some u

def Borrow.bound (a : Borrow P) (M : MachineSemantics P) : Prop :=
  a.owner a.block = a.slot.obj ∧ ∀ s l u, M.step s l u →
    a.project u = a.project s ∨ a.step (a.project s) l (a.project u)

theorem preserve {a : Borrow P} (bound : a.bound M)
    (ok : a.writes.all (Write.apart a.slot) = true)
    {init} (wf : (a.project init).Wf) :
    ∀ s, Reachable M init s → a.read s = a.read init := by
  let inv := fun m : Mem => m.Wf ∧
    (m.loadLE a.block a.slot.offset a.slot.width,
      m.hasPoison a.block a.slot.offset a.slot.width) = a.read init
  have stable : ∀ m l u, inv m → a.step m l u → inv u := by
    rintro m l u ⟨valid, same⟩ ⟨w, mem, c, off, n, v, p, hit, store⟩
    have disj := separate bound.1 (List.all_eq_true.mp ok w mem) hit
    refine ⟨(Mem.storeLE_spec valid store).1, ?_⟩
    rw [Mem.loadLE_storeLE_apart valid disj store, Mem.hasPoison_storeLE_apart valid disj store]
    exact same
  exact fun s hr => (View.frameLift_sound a.project a.step bound.2
    (Inv := inv) (init := init) ⟨wf, rfl⟩ stable s hr).2

/-- Extend a callee contract with the caller's separate frame. Retain its
result, trace and rely obligations. The borrow can depend on actuals. -/
def framed {X : Type} (spec : Summary P X) (borrow : X → Borrow P) : Summary P X where
  contract x s := { spec.contract x s with
    pre := fun u => (spec.contract x s).pre u ∧ ((borrow x).project u).Wf
    post := fun u => (spec.contract x s).post u ∧ (borrow x).read u = (borrow x).read s
    guarantee := fun u v => (spec.contract x s).guarantee u v ∧ (borrow x).read v = (borrow x).read u }
  rely := spec.rely

theorem frameRule {X : Type} {spec : Summary P X} {borrow : X → Borrow P}
    (impl : spec.Valid M) (bound : ∀ x, (borrow x).bound M)
    (ok : ∀ x, (borrow x).writes.all (Write.apart (borrow x).slot) = true) :
    (framed spec borrow).Valid M := by
  intro x s pre rely
  have sat := impl x s pre.1 rely
  have keep := preserve (bound x) (ok x) (init := s) pre.2
  exact ⟨pre, fun u l v hr h => ⟨sat.stepGuar u l v hr h, (keep v (hr.step h)).trans (keep u hr).symm⟩,
    fun u hr => ⟨sat.reachPost u hr, keep u hr⟩, sat.traceOk⟩

/-- Each incoming edge supplies a scalar argument, a borrowed field
or a guarded installation. IDs are implementation indices, never addresses. -/
inductive Source where
  | arg (target : Nat)
  | installed (target : Nat)
  | field (target : Nat) (slot : Region) (extent : Nat) (writes : List Write)

def Source.target : Source → Nat
  | .arg j | .installed j | .field j .. => j

def Source.check : Source → Bool
  | .arg _ | .installed _ => true
  | .field _ r extent writes =>
    decide (0 < r.width ∧ r.offset + r.width ≤ extent) && writes.all (Write.apart r)

/-- A null-initialized slot can only be installed with one relocation.
Every machine step, including interference, must preserve the observation
or perform this full, non-poisoning store. The guard tests the loaded SSA
value, so subsequent changes need no stability premise. -/
def Installs (a : Borrow P) (M : MachineSemantics P) (stored : Nat) : Prop :=
  ∀ s l u, M.step s l u → a.read u = a.read s ∨
    ∃ m : Mem, m.Wf ∧ m.storeLE a.block a.slot.offset a.slot.width stored false = some (a.project u)

theorem guarded {a : Borrow P} {stored : Nat} {init s : MachineState P}
    (width : 0 < a.slot.width) (zero : a.read init = (some 0, false))
    (steps : Installs a M stored) (hr : Reachable M init s)
    (taken : (a.read s).1 ≠ some 0) :
    a.read s = (some (stored % 2 ^ (8 * a.slot.width)), false) := by
  let inv := fun u => a.read u = (some 0, false) ∨
    a.read u = (some (stored % 2 ^ (8 * a.slot.width)), false)
  have stable : ∀ u l v, inv u → M.step u l v → inv v := by
    intro u l v h step
    rcases steps u l v step with eq | ⟨m, wf, store⟩
    · unfold inv
      rw [eq]
      exact h
    · right
      rw [Borrow.read, Mem.loadLE_storeLE_same wf store, Mem.hasPoison_storeLE_same wf width store]
  exact (Reachable.invariant_induction (Inv := inv) (.inl zero) stable s hr).resolve_left
    (fun eq => taken (congrArg Prod.fst eq))

/-- Bind the actual argument or the address stored by the caller. In the
field case the observation is a load at *any* reachable point of the
borrow. No hypothesis states that the field still contains its initializer. -/
inductive Supplies (M : MachineSemantics P) (decode : Nat → Option Nat) :
    Source → Option Nat × Bool → Prop where
  | arg {j address} : decode address = some j → Supplies M decode (.arg j) (some address, false)
  | installed {j stored} (a : Borrow P) (init s : MachineState P) :
      0 < a.slot.width → a.read init = (some 0, false) → Installs a M stored →
      Reachable M init s → (a.read s).1 ≠ some 0 →
      decode (stored % 2 ^ (8 * a.slot.width)) = some j →
      Supplies M decode (.installed j) (a.read s)
  | field {j extent stored} (a : Borrow P) (init s : MachineState P) (before : Mem) :
      a.bound M → before.Wf → before.size a.block = extent →
      before.storeLE a.block a.slot.offset a.slot.width stored false = some (a.project init) →
      decode (stored % 2 ^ (8 * a.slot.width)) = some j →
      Reachable M init s →
      Supplies M decode (.field j a.slot extent a.writes) (a.read s)

theorem loaded {src : Source} {decode value} (ok : src.check = true)
    (actual : Supplies M decode src value) :
    ∃ address, value = (some address, false) ∧ decode address = some src.target := by
  cases actual with
  | arg h => exact ⟨_, rfl, h⟩
  | installed _ _ _ width zero steps hr taken dec =>
    exact ⟨_, guarded width zero steps hr taken, dec⟩
  | field a init s before bound wf _ store relocation hr =>
    simp only [Source.check, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨_, ?_, relocation⟩
    rw [preserve bound ok.2 (init := init) (Mem.storeLE_spec wf store).1 s hr, Borrow.read,
      Mem.loadLE_storeLE_same wf store, Mem.hasPoison_storeLE_same wf ok.1.1 store]

def check (sources : List Source) (t : Table) : Bool :=
  sources.all Source.check && decide (sources.map Source.target = t.initial) && t.check

/-- Supply the table binding and dispatch projection used by TablesBound.
These are immutable *alternatives*, not immutable physical memory. Each
invocation may choose another caller and another concrete allocation. -/
def Verified (sources : List Source) (t : Table) : Prop :=
  ∀ {P : Platform} (M : MachineSemantics P) (init : MachineState P),
    ∃ read owns, Binding M init t read owns ∧
      ∀ (decode : Nat → Option Nat) value, (∃ src ∈ sources, Supplies M decode src value) →
        ∃ address j, value = (some address, false) ∧ decode address = some j ∧ j ∈ t.targets ∧
          ∃ i, i < t.initial.length ∧ ∀ s, read s i = j

theorem verified {sources : List Source} {t : Table} (ok : check sources t = true) :
    Verified sources t := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  intro P M init
  refine ⟨fun _ i => t.initial[i]?.getD 0, fun _ _ => False, ⟨?_, ?_⟩, ?_⟩
  · intro i j h
    simp [h]
  · exact fun _ _ _ _ _ _ _ => .inl rfl
  rintro decode value ⟨src, mem, actual⟩
  have initial : src.target ∈ t.initial := ok.1.2 ▸ List.mem_map_of_mem mem
  obtain ⟨address, read, dec⟩ := loaded (List.all_eq_true.mp ok.1.1 _ mem) actual
  have subset := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok.2).2
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem initial
  exact ⟨address, _, read, dec, of_decide_eq_true (subset _ (List.mem_append_left _ initial)),
    i, hi, fun _ => by simp [List.getElem?_eq_getElem hi, eq]⟩

/-- Specialize one known-site obligation of TablesBound. The caller
binds observations to incoming edges and the address decoder. The index
and stability witnesses are supplied by the frame proof. -/
def Dispatch (observed : ∀ {P : Platform}, MachineSemantics P → (Nat → Option Nat) →
    Option Nat × Bool → Prop) (t : Table) : Prop :=
  ∀ {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (decode : Nat → Option Nat) (value : MachineState P → Option (Option Nat × Bool))
    (hit : Nat → Prop),
    (∀ s v, Reachable M init s → value s = some v → observed M decode v) →
    (∀ j, hit j → ∃ s, Reachable M init s ∧ ((value s).bind Prod.fst).bind decode = some j) →
    ∃ read owns, ∃ actual : MachineState P → Option Nat, Binding M init t read owns ∧
      (∀ s j, Reachable M init s → actual s = some j →
        ∃ i, i < t.initial.length ∧ read s i = j) ∧
      ∀ j, hit j → ∃ s, Reachable M init s ∧ actual s = some j

def Discharged (sources : List Source) (t : Table) : Prop :=
  Dispatch (fun M decode v => ∃ src ∈ sources, Supplies M decode src v) t

theorem discharge {sources : List Source} {t : Table} (ok : check sources t = true) :
    Discharged sources t := by
  intro P M init decode value hit bound occurs
  obtain ⟨read, owns, binding, valid⟩ := verified ok M init
  refine ⟨read, owns, fun s => ((value s).bind Prod.fst).bind decode, binding, ?_, occurs⟩
  intro s j hr taken
  cases h : value s with
  | none => simp [h] at taken
  | some v =>
    obtain ⟨a, k, eq, dec, _, i, hi, same⟩ := valid decode v (bound s v hr h)
    simp [h, eq, dec] at taken
    exact ⟨i, hi, (same s).trans taken⟩

/-- A port receives local sources and values forwarded from other ports.
Edges point back to the possible producers, including recursive calls.
The projection must account for every incoming edge and the actual arm of
each phi or select. Forwarding preserves both the address and poison bit. -/
structure Port where
  inputs : List Source
  parents : List Nat

inductive Arrives (ports : List Port) (M : MachineSemantics P) (decode : Nat → Option Nat)
    (v : Option Nat × Bool) : Nat → Prop where
  | input {i p src} : ports[i]? = some p → src ∈ p.inputs → Supplies M decode src v →
      Arrives ports M decode v i
  | forward {i j p} : ports[i]? = some p → j ∈ p.parents → Arrives ports M decode v j →
      Arrives ports M decode v i

/-- Every finite execution has an originating supply, regardless of cycles
in the forwarding graph. A back edge alone cannot introduce a value. -/
theorem origin {ports : List Port} {decode v i} (path : Arrives ports M decode v i) :
    ∃ src ∈ ports.flatMap Port.inputs, Supplies M decode src v := by
  induction path with
  | input atPort member supplied =>
    exact ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? atPort, member⟩, supplied⟩
  | forward _ _ _ ih => exact ih

def checkPorts (ports : List Port) (t : Table) : Bool :=
  !ports.isEmpty && ports.all (fun p =>
    !(p.inputs.isEmpty && p.parents.isEmpty) && p.parents.all (· < ports.length)) &&
    check (ports.flatMap Port.inputs) t

def Routed (ports : List Port) (t : Table) : Prop :=
  Dispatch (fun M decode v => Arrives ports M decode v 0) t

theorem route {ports : List Port} {t : Table} (ok : checkPorts ports t = true) :
    Routed ports t := by
  intro P M init decode value hit bound occurs
  exact discharge (sources := ports.flatMap Port.inputs) (Bool.and_eq_true_iff.mp ok).2
    M init decode value hit (fun s v hr h => origin (bound s v hr h)) occurs

open Klean.Llvm.Symbolic.Reader (Plan Ready FrameAt)
open Klean.Llvm.Symbolic.Call Klean.Llvm.Symbolic.Closed Klean.Llvm.Effect

/-- Evidence for each field may start at a different store. All borrows
end in the same memory at invocation. Neither the bytes nor their poison
status at that point are assumptions. -/
def Initialized (M : MachineSemantics P) (plan : Plan) (m : Mem) (base : Word) : Prop :=
  blockOf base ≠ 0 ∧ ∀ d w, (d, w) ∈ plan.fields →
    ∃ (a : Borrow P) (init s : MachineState P) (before : Mem) (value : Nat),
      a.block = blockOf base ∧ a.slot.offset = ofsOf base + d ∧
      a.slot.width = typeSize (.i w) ∧ 0 < a.slot.width ∧
      a.slot.offset < 2 ^ 64 ∧ a.slot.offset < m.size a.block ∧
      before.Wf ∧ before.storeLE a.block a.slot.offset a.slot.width value false =
        some (a.project init) ∧ a.bound M ∧ a.writes.all (Write.apart a.slot) = true ∧
      Reachable M init s ∧ a.project s = m

theorem initialized {plan m base ptr} (written : Initialized M plan m base)
    {order} (alias : comparePtr order .eq base ptr = true) : Ready plan m ptr := by
  obtain ⟨block, offset⟩ := (comparePtr_identity order base ptr).1.mp alias
  refine ⟨block ▸ written.1, ?_⟩
  intro d w field
  obtain ⟨a, init, s, before, v, b, pos, width, positive, small, inside, wf, store,
    bound, apart, hr, same⟩ := written.2 d w field
  have keep := preserve bound apart (Mem.storeLE_spec wf store).1 s hr
  rw [Borrow.read, Borrow.read, same, Mem.loadLE_storeLE_same wf store,
    Mem.hasPoison_storeLE_same wf positive store] at keep
  dsimp only
  rw [← block, ← offset, ← b, ← pos, ← width]
  exact ⟨small, inside, by rw [(Prod.mk.inj keep).1]; rfl, (Prod.mk.inj keep).2⟩

/-- A caller supplies the object binding. Every scalar import is answered
by an executed definition. The frame survives to the return instruction. -/
def ReaderPath (deps : List Fn) (plan : Plan) (f : Fn) : Prop :=
  ∀ {P : Platform} (M : MachineSemantics P) (init : String → List Word → Rt)
    (args : List Word) (r : Rt) (base ptr : Word),
    Initialized M plan r.mem base → comparePtr r.ptrOrder .eq base ptr = true →
    FrameAt plan r.mem ptr (entryState f args r) →
    ∀ (p : Platform) (resolve : Resolve) (c : CpuId),
      ∃ depth blk, f.blocks.find? (fun b => b.label == "entry") = some blk ∧
        Wp (find (select deps)) (linked (find (select deps)) init depth) f f.blocks.length
          (entryState f args r) "entry" (fun t v => FrameAt plan r.mem ptr t ∧
            (signature f).post args v) ∧
        ∀ s : Effect.State p, (s.cpus c).control = .running ⟨f, blk, entryState f args r⟩ →
          ∃ x trace, x < 2 ^ f.ret.bits ∧
            Steps (Effect.machine p resolve
              (answer p (find (select deps)) (linked (find (select deps)) init depth)) c)
              s trace (setControl s c (.halted (.word x)))

theorem reader {deps plan f} (ok : Symbolic.Reader.check deps plan f = true) :
    ReaderPath deps plan f := by
  intro P M init args r base ptr written alias frame p resolve c
  obtain ⟨depth, run⟩ := Symbolic.Reader.verified ok (find (select deps))
    (fun _ _ h => h) init args r ptr (initialized written alias) frame
  obtain ⟨blk, entry, path⟩ :=
    Wp.machine (p := p) (resolve := resolve) (linked_exact depth) c run
  refine ⟨depth, blk, entry, run, fun s pc => ?_⟩
  obtain ⟨_, _, trace, ⟨_, x, rfl, fits⟩, steps⟩ := path s pc
  exact ⟨x, trace, fits, steps⟩

/-- At a direct call site the actual words select the borrowed object.
Return to the saved register file with only the destination rebound.
The continuation may use the entire caller memory, including other fields. -/
def Invokes (deps : List Fn) (plan : Plan) (f : Fn) (dst : Option String) (c : Call) : Prop :=
  ∀ (prog : String → Option Fn) (init : String → List Word → Rt)
    (caller : Rt) (args : List Word) (ptr : Word),
    (∀ n g, find (select deps) n = some g → prog n = some g) →
    prog f.name = some f → argWords caller f c.args = some args →
    (init f.name args).mem = caller.mem → Ready plan caller.mem ptr →
    FrameAt plan caller.mem ptr (entryState f args (init f.name args)) →
    ∀ (rest : List Stmt) (Q : Rt → Prop),
      (∀ depth x, x < 2 ^ f.ret.bits → Body prog (linked prog init (depth + 1))
        (caller.bindResult dst (.word x)) rest Q) →
      ∃ depth, Body prog (linked prog init (depth + 1)) caller (⟨dst, .call c⟩ :: rest) Q

theorem invoke {deps plan f dst} {c : Call} (ok : Symbolic.Reader.check deps plan f = true)
    (direct : c.callee = .fn f.name) (plain : Effect.localCall c = false) (bytes : memCall c = none)
    (ret : c.ret = some f.ret) (width : f.ret.bits ≤ 64) : Invokes deps plan f dst c := by
  intro prog init caller args ptr extends_ target actual mem ready frame rest Q k
  rw [← mem] at ready frame
  obtain ⟨depth, run⟩ := Symbolic.Reader.verified ok prog extends_ init args _ ptr ready frame
  refine ⟨depth, ?_⟩
  simp only [Body, site, direct, plain, bytes, ret, Option.getD_some]
  refine ⟨f, args, target, actual, rfl, f, f.blocks.length, target, ?_⟩
  refine Wp.mono (linked_mono _) (fun _ _ _ h => h) ?_ run
  rintro t _ ⟨_, x, rfl, fits⟩
  exact ⟨_, by simp [receive, fits, width], k depth x fits⟩

open Klean.Llvm.Symbolic.Reader.Fields (Layout Bases Inputs Bound Preserved Written)

/-- A field path runs through the branch and scalar call semantics. The
footprint applies to the final private memory at the return instruction. -/
def FieldPath (deps : List Fn) (l : Layout) (f : Fn) : Prop :=
  ∀ (init : String → List Word → Rt) (args : List Word) (r : Rt) (b : Bases),
    Inputs l b r.mem → Bound l b f (entryState f args r) →
    ∀ (p : Platform) (resolve : Resolve) (c : CpuId),
      ∃ depth blk, f.blocks.find? (fun block => block.label == "entry") = some blk ∧
        Wp (find (select deps)) (linked (find (select deps)) init depth) f f.blocks.length
          (entryState f args r) "entry" (fun t v => Preserved l b r.mem t.mem ∧
            (signature f).post args v) ∧
        ∀ s : Effect.State p, (s.cpus c).control = .running ⟨f, blk, entryState f args r⟩ →
          ∃ x trace, x < 2 ^ f.ret.bits ∧
            Steps (Effect.machine p resolve
              (answer p (find (select deps)) (linked (find (select deps)) init depth)) c)
              s trace (setControl s c (.halted (.word x)))

theorem fieldPath {deps l f} (ok : Symbolic.Reader.Fields.check deps l f = true) :
    FieldPath deps l f := by
  intro init args r b input bound p resolve c
  obtain ⟨depth, run⟩ := Symbolic.Reader.Fields.verified ok (find (select deps))
    (fun _ _ h => h) init args r b input bound
  obtain ⟨blk, entry, path⟩ :=
    Wp.machine (p := p) (resolve := resolve) (linked_exact depth) c run
  refine ⟨depth, blk, entry, run, fun s pc => ?_⟩
  obtain ⟨_, _, trace, ⟨_, x, rfl, fits⟩, steps⟩ := path s pc
  exact ⟨x, trace, fits, steps⟩

/-- The scalar call relation resumes in the saved caller. Separately,
at the callee return we can run a continuation with its updated memory.
Both use the same actual arguments, return binding and call depth. -/
def FieldCallWith (post : Bases → Mem → Mem → Prop) (deps : List Fn) (l : Layout) (f : Fn) (dst : Option String) (c : Call) : Prop :=
  ∀ (prog : String → Option Fn) (init : String → List Word → Rt)
    (caller : Rt) (args : List Word) (b : Bases),
    (∀ n g, find (select deps) n = some g → prog n = some g) →
    prog f.name = some f → argWords caller f c.args = some args →
    (init f.name args).mem = caller.mem → Inputs l b caller.mem →
    Bound l b f (entryState f args (init f.name args)) →
    ∃ depth, ∀ (rest : List Stmt) (Q : Rt → Prop),
      let resume := fun (u : Mem) (x : Word) =>
        let saved := { caller with mem := u }
        let next := if c.ret.isSome then saved.bindResult dst (.word x) else saved
        Body prog (linked prog init (depth + 1)) next rest Q
      ((∀ x, x < 2 ^ f.ret.bits → resume caller.mem x) →
        Body prog (linked prog init (depth + 1)) caller (⟨dst, .call c⟩ :: rest) Q) ∧
      ((∀ u x, post b caller.mem u → x < 2 ^ f.ret.bits → resume u x) →
        Wp prog (linked prog init depth) f f.blocks.length
          (entryState f args (init f.name args)) "entry"
          (fun t v => post b caller.mem t.mem ∧
            ∃ u, receive { caller with mem := t.mem } dst c.ret v = some u ∧
              Body prog (linked prog init (depth + 1)) u rest Q))

def FieldCall (deps : List Fn) (l : Layout) := FieldCallWith (Preserved l) deps l

theorem fieldCallWith {post deps l f dst} {c : Call}
    (runs : Symbolic.Reader.Fields.ReturnsWith post deps l f)
    (direct : c.callee = .fn f.name) (plain : Effect.localCall c = false) (bytes : memCall c = none)
    (ret : c.ret.getD .void = f.ret) (width : f.ret.bits ≤ 64) :
    FieldCallWith post deps l f dst c := by
  intro prog init caller args b extends_ target actual mem input bound
  rw [← mem] at input
  obtain ⟨depth, run⟩ := runs prog extends_ init args _ b input bound
  refine ⟨depth, ?_⟩
  intro rest Q resume
  have bind : ∀ u x, x < 2 ^ f.ret.bits → resume u x →
      ∃ t, receive { caller with mem := u } dst c.ret (.word x) = some t ∧
        Body prog (linked prog init (depth + 1)) t rest Q := by
    intro u x fits k
    simp only [resume] at k
    cases h : c.ret with
    | none =>
      rw [h] at k
      exact ⟨_, rfl, k⟩
    | some ty =>
      rw [h] at k ret
      change ty = f.ret at ret
      subst ty
      exact ⟨_, by simp [receive, fits, width], k⟩
  constructor
  · intro k
    simp only [Body, site, direct, plain, bytes, ret]
    refine ⟨f, args, target, actual, rfl, f, f.blocks.length, target, ?_⟩
    refine Wp.mono (linked_mono _) (fun _ _ _ h => h) ?_ run
    rintro t _ ⟨_, x, rfl, fits⟩
    exact bind _ x fits (k x fits)
  · intro k
    refine Wp.mono (linked_mono _) (fun _ _ _ h => h) ?_ run
    rintro t _ ⟨frame, x, rfl, fits⟩
    rw [mem] at frame
    exact ⟨frame, bind _ x fits (k _ x frame fits)⟩

theorem fieldCall {deps l f dst} {c : Call} (ok : Symbolic.Reader.Fields.check deps l f = true)
    (direct : c.callee = .fn f.name) (plain : Effect.localCall c = false) (bytes : memCall c = none)
    (ret : c.ret.getD .void = f.ret) (width : f.ret.bits ≤ 64) :
    FieldCall deps l f dst c :=
  fieldCallWith (Symbolic.Reader.Fields.verified ok) direct plain bytes ret width

/-- At the return instruction a previously unreadable output can be loaded
without poison. The halted control itself no longer contains a private frame. -/
def Initializes (l : Layout) (b : Bases) (m u : Mem) : Prop :=
  Preserved l b m u ∧ ∃ cell ∈ l.writes,
    m.loadLE (cell.block b) (cell.pos b) cell.bytes = none ∧
    ∃ bits, cell.Known b u bits

/-- All scalar imports execute selected definitions. The concrete invocation
has no outstanding allocation, initialization, argument or separation premise. -/
def ClosedForProperty (deps : List Fn) (l : Layout) (f : Fn) : Prop :=
  Symbolic.Reader.Fields.ReturnsWith (Written l) deps l f ∧
  ∀ (init : String → List Word → Rt) (p : Platform) (resolve : Resolve) (c : CpuId),
    let prog := find (select deps)
    let start := entryState f (l.args f) l.seed
    ∃ depth blk, f.blocks.find? (fun block => block.label == "entry") = some blk ∧
      Wp prog (linked prog init depth) f f.blocks.length start "entry"
        (fun t v => Initializes l l.base l.seed.mem t.mem ∧ (signature f).post (l.args f) v) ∧
      ∀ s : Effect.State p, (s.cpus c).control = .running ⟨f, blk, start⟩ →
        ∃ t : Rt, ∃ x trace, Initializes l l.base l.seed.mem t.mem ∧ x < 2 ^ f.ret.bits ∧
          Steps (Effect.machine p resolve (answer p prog (linked prog init depth)) c)
            s trace (setControl s c (.halted (.word x)))

def checkWhole (deps : List Fn) (l : Layout) (f : Fn) : Bool :=
  Symbolic.Reader.Fields.checkWith (Symbolic.Reader.Fields.writesOutput l) deps l f &&
    Symbolic.Reader.Fields.checkEntry l f

theorem closeWhole {deps l f} (ok : checkWhole deps l f = true) :
    ClosedForProperty deps l f := by
  obtain ⟨paths, seed⟩ := Bool.and_eq_true_iff.mp ok
  have all := Symbolic.Reader.Fields.written paths
  obtain ⟨inputs, fresh, bound⟩ := Symbolic.Reader.Fields.entry seed
  refine ⟨all, ?_⟩
  intro init p resolve c prog start
  obtain ⟨depth, run⟩ := all prog (fun _ _ h => h) init (l.args f) l.seed l.base inputs bound
  have checked : Wp prog (linked prog init depth) f f.blocks.length start "entry"
      (fun t v => Initializes l l.base l.seed.mem t.mem ∧ (signature f).post (l.args f) v) := by
    refine Wp.mono (linked_mono _) (fun _ _ _ h => h) ?_ run
    rintro t v ⟨⟨frame, cell, write, new, known⟩, ret⟩
    exact ⟨⟨frame, cell, write, fresh cell write new, known⟩, ret⟩
  obtain ⟨blk, entry, path⟩ :=
    Wp.machine (p := p) (resolve := resolve) (linked_exact depth) c checked
  refine ⟨depth, blk, entry, checked, fun s pc => ?_⟩
  obtain ⟨t, _, trace, ⟨output, x, rfl, fits⟩, steps⟩ := path s pc
  exact ⟨t, x, trace, output, fits, steps⟩

end Solver.CallGraph.ObjectFrame
