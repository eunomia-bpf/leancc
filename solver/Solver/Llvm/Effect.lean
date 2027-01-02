import Solver.Machine.DMA.Drain
import Solver.Llvm.Semantics

namespace Klean.Llvm.Effect
open Solver.Core

/-- The current block holds its unexecuted suffix. -/
structure Frame where
  fn : Fn
  block : Block
  rt : Rt

inductive Control where
  | running (frame : Frame)
  | halted (value : Scalar)
  | faulted (reason : String)

def enter (f : Fn) (args : List Word) (r : Rt) : Option Control := do
  let b ← f.blocks.find? (fun b => b.label == "entry")
  return .running ⟨f, b, entryState f args r⟩

/-- A block pointer is never cast to a physical address. The embedding
supplies translation and checks the extent of the entire access. -/
abbrev Resolve := Rt → Word → Nat → Option PhysAddr
abbrev Outcome := LocalOutcome Control Scalar

def fault (why : String) : Outcome :=
  .vis (.fault why) (fun _ => .faulted why)

def resume (f : Frame) (rest : List Stmt) (r : Rt) : Control :=
  .running { f with rt := r, block := { f.block with body := rest } }

def privatePtr (r : Rt) (ptr : Val) : Bool :=
  match evalVal r 64 ptr with
  | none => false
  | some p =>
    let b := blockOf p
    b != 0 && r.privateBlocks.contains b

/-- A call that runs in place: a scalar intrinsic or a lifetime marker. -/
def localCall (c : Call) : Bool := (scalarCall c).isSome || (lifetimeMarker c).isSome

/-- A memory intrinsic whose pointer operands all name private blocks. The
byte semantics keeps each range inside the block of its pointer. -/
def privateMem (r : Rt) (c : Call) : Bool :=
  match memCall c, c.args with
  | some n, [dst, src, _, volatile] =>
    match MemIntrinsic.parse n with
    | some (.set, _) => privatePtr r dst && evalVal r 1 volatile == some 0
    | some (_, _) => privatePtr r dst && privatePtr r src && evalVal r 1 volatile == some 0
    | none => false
  | _, _ => false

def internal (r : Rt) : Instr → Bool
  | .load (.i _) ptr _ | .store (.i _) ptr _ _ => privatePtr r ptr
  | .load .. | .store .. => false
  | .call c => localCall c || privateMem r c
  | _ => true

def access {α : Type} (resolve : Rt → Word → Nat → Option α) (r : Rt) (ty : Ty) (ptr : Val) :
    Option (α × Nat) := do
  guard (!privatePtr r ptr)
  let p ← evalVal r 64 ptr
  let w := typeSize ty
  guard (0 < w && w ≤ 8)
  return (← resolve r p w, w)

def localTerm : Term → Bool
  | .callbr .. => false
  | _ => true

/-- Private accesses share the scalar interpreter, including bounds,
initialization and per-byte poison. Memory intrinsics on private blocks run the
same way. Shared memory and external calls suspend for a response. A poison payload still requires a valid address. -/
def next (resolve : Resolve) (f : Frame) : Outcome :=
  let r := f.rt
  match f.block.body with
  | [] =>
    if !localTerm f.block.term then fault "unsupported callbr"
    else
      match finish r f.fn.ret f.block.term with
      | none => fault "invalid terminator"
      | some (.done x) => .ret x
      | some (.jump label) =>
        match f.fn.blocks.find? (fun b => b.label == label) with
        | none => fault "missing target"
        | some b => .tau (.running ⟨f.fn, b, r.arrive f.block.label⟩)
  | st :: rest =>
    let cont := resume f rest
    if internal r st.body then
      match applyInstr r st.result st.body with
      | some t => .tau (cont t)
      | none => fault "invalid instruction"
    else
      let reply (ty : Option Ty) : EffectResponse → Control
        | .faulted why => .faulted why
        | .unit => if ty.isNone then cont r else .faulted "missing word"
        | .poison => if ty.isSome then cont (r.bindResult st.result .poison)
                     else .faulted "expected unit"
        | .word v =>
          match ty with
          | some t => cont (r.bindResult st.result (.word (maskU t.bits v.toNat)))
          | none => .faulted "expected unit"
      match st.body with
      | .load ty ptr _ =>
        match access resolve r ty ptr with
        | some (pa, w) => .vis (.load .normal pa w .none) (reply (some ty))
        | none => fault "invalid load"
      | .store ty ptr v _ =>
        match access resolve r ty ptr, evalScalar r ty.bits v with
        | some (pa, w), some (.word x) =>
          .vis (.store .normal pa w (maskU ty.bits x).toUInt64 .none) (reply none)
        | some (pa, w), some .poison => .vis (.storePoison pa w) (reply none)
        | _, _ => fault "invalid store"
      | .call c =>
        match c.callee with
        | .fn n =>
          if (memCall c).isSome then
            -- A response carries no copied bytes, so resuming with the
            -- original state would report success without writing.
            .vis (.call n) (fun
              | .faulted why => .faulted why
              | _ => .faulted "unsupported memory intrinsic response")
          else .vis (.call n) (reply c.ret)
        | _ => fault "unsupported call target"
      | _ => fault "invalid effect"

/-- Check a candidate internal prefix against the evolving register and
block state. Stop on any external call, shared access or scalar failure. -/
def runInternal (r : Rt) : List Stmt → Option Rt
  | [] => some r
  | st :: rest => do
    guard (internal r st.body)
    runInternal (← applyInstr r st.result st.body) rest

/-- Replay a private path with a block budget. Check only the taken
successors, preserving the dynamic freeze cursor across back edges.
Failure includes unsupported effects, immediate faults and exhausted fuel.
A successful path can still return poison. -/
def runLocalFrame (f : Fn) (fuel : Nat) (r : Rt) (label : String := "entry") :
    Option (Frame × Scalar) :=
  match fuel with
  | 0 => none
  | fuel' + 1 => do
    let blk ← f.blocks.find? (fun b => b.label == label)
    guard (localTerm blk.term)
    let t ← runInternal r blk.body
    match ← finish t f.ret blk.term with
    | .done x => return (⟨f, { blk with body := [] }, t⟩, x)
    | .jump dest => runLocalFrame f fuel' (t.arrive blk.label) dest

/-- Scalar projection of the private frame immediately before return. -/
def runLocal (f : Fn) (fuel : Nat) (r : Rt) (label : String := "entry") : Option Scalar :=
  (runLocalFrame f fuel r label).map Prod.snd

theorem runInternal_block {r t : Rt} {body : List Stmt}
    (h : runInternal r body = some t) (label : String) (term : Term) :
    runBlock r ⟨label, body, term⟩ = some (t, term) := by
  induction body generalizing r with
  | nil => cases h; rfl
  | cons st rest ih =>
    cases ok : internal r st.body <;> cases step : applyInstr r st.result st.body <;>
      simp [runInternal, ok, step, guard, failure] at h
    simpa only [runBlock, List.foldl_cons, step] using ih h

theorem runFn_of_frame {f : Fn} {fuel : Nat} {r : Rt} {label : String} {frame : Frame} {v : Scalar}
    (run : runLocalFrame f fuel r label = some (frame, v)) :
    runFn f fuel r label = some v := by
  induction fuel generalizing label r with
  | zero => contradiction
  | succ fuel ih =>
    simp only [runLocalFrame, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨blk, found, _, _, t, body, out, term, tail⟩ := run
    have block : runBlock r blk = some (t, blk.term) :=
      runInternal_block body blk.label blk.term
    simp only [runFn, found, Option.bind_eq_bind, Option.bind_some, block, term]
    cases out with
    | done => cases tail; rfl
    | jump => exact ih tail

/-- A successful count never waits for an external word response, even
when the bound value is poison and the next instruction freezes it. -/
theorem next_count {f : Frame} {name : Option String} {c : Call} {rest : List Stmt}
    {t : Rt} (resolve : Resolve) (body : f.block.body = ⟨name, .call c⟩ :: rest)
    (known : (countCall c).isSome = true)
    (step : applyInstr f.rt name (.call c) = some t) :
    next resolve f = .tau (resume f rest t) := by
  cases h : scalarCall c with
  | none => simp [countCall, h] at known
  | some _ => simp [next, internal, localCall, body, h, step]

/-- A recognized overload consumes just the SSA operands. A deferred
poison result binds normally, without an external call or a memory effect. -/
theorem next_scalar {f : Frame} {name : Option String} {c : Call} {rest : List Stmt}
    {op : ScalarOp} {w args v} (resolve : Resolve)
    (body : f.block.body = ⟨name, .call c⟩ :: rest)
    (known : scalarCall c = some (op, w))
    (inputs : c.args.mapM (evalScalar f.rt w) = some args)
    (result : op.eval w args = some v) :
    next resolve f = .tau (resume f rest (f.rt.bindResult name v)) := by
  simp [next, internal, localCall, body, known, applyInstr, inputs, result]

/-- A private memory intrinsic is one local step. It faults without a
response when the byte semantics has no result, such as past a block end. -/
theorem next_mem {f : Frame} {name : Option String} {c : Call} {rest : List Stmt}
    (resolve : Resolve) (body : f.block.body = ⟨name, .call c⟩ :: rest)
    (owned : privateMem f.rt c = true) :
    next resolve f = match applyInstr f.rt name (.call c) with
      | some t => .tau (resume f rest t)
      | none => fault "invalid instruction" := by
  simp only [next, body, internal, owned, Bool.or_true, ↓reduceIte]

/-- A memory intrinsic call is void and changes only memory. -/
theorem applyInstr_mem {r t : Rt} {name : Option String} {c : Call} {n : String}
    (bytes : memCall c = some n) (scalar : scalarCall c = none)
    (step : applyInstr r name (.call c) = some t) :
    c.ret = none ∧ ∃ mem, applyMem r n c.args = some mem ∧ t = { r with mem } := by
  have callee : c.callee = .fn n := by
    unfold memCall at bytes
    split at bytes
    next m eq =>
      split at bytes
      · cases bytes; exact eq
      · contradiction
    · contradiction
  simp [applyInstr, scalar, callee, bytes, lifetimeMarker_of_memCall bytes,
    Option.bind_eq_some_iff] at step
  obtain ⟨_, ⟨_, void⟩, mem, write, rfl⟩ := step
  refine ⟨?_, mem, write, rfl⟩
  cases ret : c.ret <;> simp [ret, guard, failure] at void ⊢

/-- A local memory intrinsic cannot change a byte, initialization bit or
poison mark outside the private blocks, so other agents see none of it. -/
theorem mem_frame {r t : Rt} {name : Option String} {c : Call}
    (owned : privateMem r c = true) (step : applyInstr r name (.call c) = some t)
    {b : Nat} (shared : b ∉ r.privateBlocks) (i : Nat) : t.mem.cell b i = r.mem.cell b i := by
  cases scalar : scalarCall c with
  | some op =>
    simp [applyInstr, scalar, Option.bind_eq_some_iff] at step
    obtain ⟨_, _, _, _, rfl⟩ := step
    cases name <;> rfl
  | none =>
    unfold privateMem at owned
    split at owned <;> try contradiction
    rename_i n dst src len volatile bytes args
    obtain ⟨_, mem, write, rfl⟩ := applyInstr_mem bytes scalar step
    change mem.cell b i = r.mem.cell b i
    simp only [applyMem, args, Option.bind_eq_bind, Option.bind_eq_some_iff] at write
    obtain ⟨⟨op, w⟩, parsed, _, _, d, dest, count, _, _, _, _, _, write⟩ := write
    have target : privatePtr r dst = true := by
      rw [parsed] at owned
      cases op <;> simp_all
    have apart : b ≠ blockOf d := by
      simp only [privatePtr, dest, Bool.and_eq_true, List.contains_iff_mem] at target
      exact fun h => shared (h ▸ target.2)
    cases op <;> dsimp only at write <;> simp only [Option.bind_eq_some_iff] at write
    case set =>
      obtain ⟨v, _, write⟩ := write
      split at write
      · cases write; rfl
      · rw [Mem.cell_fill write]; simp [apart]
    all_goals
      obtain ⟨s, _, write⟩ := write
      split at write
      · cases write; rfl
      · simp only [Option.bind_eq_some_iff] at write
        obtain ⟨_, _, write⟩ := write
        rw [Mem.cell_copy write]; simp [apart]

/-- The checked operation is one local step, even when its flag is set.
The branch on that flag and subsequent bus accesses remain separate steps. -/
theorem next_checked {f : Frame} {name op signed w a b rest x y} (resolve : Resolve)
    (body : f.block.body = ⟨some name, .checked op signed w a b⟩ :: rest)
    (width : 0 < w) (left : evalScalar f.rt w a = some x) (right : evalScalar f.rt w b = some y) :
    next resolve f = .tau (resume f rest (f.rt.setPair name (op.eval signed w x y))) := by
  simp [next, internal, body, applyInstr, guard, width, left, right]

abbrev platform (p : Platform) : Platform := { p with ControlState := Control }
abbrev State (p : Platform) := MachineState (platform p)

def setControl {p : Platform} (s : State p) (c : CpuId) (t : Control) : State p :=
  { s with cpus := fun i => if i = c then { s.cpus i with control := t } else s.cpus i }

/-- A handler can inspect arguments, update memory and emit a machine label.
Its correspondence to a target ABI and memory discipline is a separate obligation. -/
abbrev Handler (p : Platform) :=
  State p → CpuId → EffectRequest → EffectResponse → Label → State p → Prop

inductive Step (p : Platform) (resolve : Resolve) (handle : Handler p) (c : CpuId) :
    State p → Label → State p → Prop where
  | tau (s : State p) (f : Frame) (t : Control)
      (pc : (s.cpus c).control = .running f) (h : next resolve f = .tau t) :
      Step p resolve handle c s .tau (setControl s c t)
  | ret (s : State p) (f : Frame) (v : Scalar)
      (pc : (s.cpus c).control = .running f) (h : next resolve f = .ret v) :
      Step p resolve handle c s .tau (setControl s c (.halted v))
  | vis (s u : State p) (f : Frame) (req : EffectRequest) (k : EffectResponse → Control)
      (response : EffectResponse) (l : Label)
      (pc : (s.cpus c).control = .running f) (h : next resolve f = .vis req k)
      (handled : handle s c req response l u) :
      Step p resolve handle c s l (setControl u c (k response))

def machine (p : Platform) (resolve : Resolve) (handle : Handler p) (c : CpuId) :
    MachineSemantics (platform p) := ⟨Step p resolve handle c⟩

/-- Forget the surrounding machine state. A local proof must cover every
response allowed by the abstract effect contract. -/
def project (p : Platform) (resolve : Resolve) (handle : Handler p) (c : CpuId)
    (allowed : EffectRequest → EffectResponse → Label → Prop)
    (sound : ∀ s req res l u, handle s c req res l u → allowed req res l) :
    ForwardSim (machine p resolve handle c)
      (machine p resolve (fun s _ req res l u => allowed req res l ∧ u = s) c) some where
  rel s t := (s.cpus c).control = (t.cpus c).control
  sim s l u t eq hs := by
    cases hs with
    | tau f x pc h =>
      exact ⟨_, Steps.single (M := machine p resolve _ c)
        (.tau t f x (eq.symm.trans pc) h), by simp [setControl]⟩
    | ret f x pc h =>
      exact ⟨_, Steps.single (M := machine p resolve _ c)
        (.ret t f x (eq.symm.trans pc) h), by simp [setControl]⟩
    | vis u f req k res l pc h handled =>
      refine ⟨_, Steps.single (M := machine p resolve _ c)
        (.vis t t f req k res l (eq.symm.trans pc) h ⟨sound s req res l u handled, rfl⟩), ?_⟩
      simp [setControl]

namespace Hardware
open Solver.Machine

/-- Bind an entire scalar access to a CPU virtual address. The platform
decodes the resulting physical address into RAM or a device register. -/
structure Binding where
  locate : Rt → Word → Nat → Option CpuVA
  decode : PhysAddr → Option DeviceId

abbrev System (p : Platform) (d : DeviceSpec) := State (DMA.platform p d)

variable {p : Platform} {d : DeviceSpec}

def operand (b : Binding) : Control → Option (CpuVA × Nat)
  | .running f => match f.block.body with
    | ⟨_, .load ty ptr _⟩ :: _ | ⟨_, .store ty ptr _ _⟩ :: _ =>
      access b.locate f.rt ty ptr
    | _ => none
  | _ => none

/-- A mapped miss anywhere in the operand must wait for a page walk.
Stale hits are still usable. A missing translation after that check
produces a fault, while split physical transactions remain unsupported. -/
def resolve (b : Binding) (s : System p d) (c : CpuId) : Resolve :=
  fun rt ptr w => do
    let v ← b.locate rt ptr w
    let cache := (s.cpus c).tlb
    guard (v.addr.toNat + w ≤ 2^64 && (List.range w).all fun i =>
      (cache ⟨(v.addr.toNat + i).toUInt64⟩).isSome)
    cache v

def Ready (b : Binding) (s : System p d) (c : CpuId) : Prop :=
  ∀ v w, operand b (s.cpus c).control = some (v, w) →
    ∀ i, i < w → (s.cpus c).tlb ⟨(v.addr.toNat + i).toUInt64⟩ = none →
      MMU.walk (s.memorySys.tables c) ⟨(v.addr.toNat + i).toUInt64⟩ = none

/-- Check the actual virtual operand, not an arbitrary alias of its first
byte. A single bus transaction requires one route over the full extent. -/
def routed (b : Binding) (s : System p d) (c : CpuId) (pa : PhysAddr) (w : Nat)
    (dev : Option DeviceId) : Bool :=
  match operand b (s.cpus c).control with
  | none => false
  | some (v, n) => n == w && MMU.hitRange (s.cpus c).tlb v pa w &&
      (List.range w).all fun i => b.decode (pa.toNat + i).toUInt64 == dev

theorem routed_hit {b : Binding} {s : System p d} {c pa w dev}
    (h : routed (p := p) (d := d) b s c pa w dev = true) :
    ∃ v, operand b (s.cpus c).control = some (v, w) ∧
      MMU.hitRange (s.cpus c).tlb v pa w = true ∧
      ∀ i, i < w → b.decode (pa.toNat + i).toUInt64 = dev := by
  unfold routed at h
  split at h
  · contradiction
  · rename_i v n eq
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    exact ⟨v, h.1.1 ▸ eq, h.1.2, h.2⟩

def request (a : Bus.Access) : EffectRequest :=
  if a.write then .store .normal a.addr a.width a.value .none
  else .load .normal a.addr a.width .none

/-- The physical trace records bytes. A language load observes definedness
through the translated address, even for a different CPU or virtual alias. -/
def readResponse (s : System p d) (pa : PhysAddr) (w : Nat) : EffectResponse :=
  if DMA.hasPoison s.memorySys.poison pa w then .poison
  else .word (DMA.readLE s.memory pa w)

/-- RAM uses contiguous little-endian words. Register accesses validate
the bus queue separately, so a read can wait for a posted write. -/
inductive Handle (p : Platform) (d : DeviceSpec) (b : Binding) :
    Handler (DMA.platform p d) where
  | read (s : System p d) (c : CpuId) (pa : PhysAddr) (w : Nat)
      (ram : routed (p := p) (d := d) b s c pa w none = true) :
      Handle p d b s c (.load .normal pa w .none) (readResponse (p := p) (d := d) s pa w)
        (.vis (.memRead c .normal pa w (DMA.readLE s.memory pa w) .none)) s
  | write (s : System p d) (c : CpuId) (pa : PhysAddr) (w : Nat) (x : UInt64)
      (ram : routed (p := p) (d := d) b s c pa w none = true) (fits : x.toNat < 2^(8*w)) :
      Handle p d b s c (.store .normal pa w x .none) .unit
        (.vis (.memWrite c .normal pa w x .none))
        (DMA.store (base := platform p) (d := d) s pa w x false)
  /-- Any fitting physical representation is possible. This does not freeze
  the LLVM value. No register accepts a deferred poison payload. -/
  | writePoison (s : System p d) (c : CpuId) (pa : PhysAddr) (w : Nat) (x : UInt64)
      (ram : routed (p := p) (d := d) b s c pa w none = true) (fits : x.toNat < 2^(8*w)) :
      Handle p d b s c (.storePoison pa w) .unit
        (.vis (.memWrite c .normal pa w x .none))
        (DMA.store (base := platform p) (d := d) s pa w x true)
  /-- Report the unsupported device observation explicitly. No bus issue
  occurs and the fault is not a claim of language-level undefined behavior. -/
  | ioPoison (s : System p d) (c dev : Nat) (pa : PhysAddr) (w : Nat)
      (route : routed (p := p) (d := d) b s c pa w (some dev) = true) :
      Handle p d b s c (.storePoison pa w) (.faulted "unsupported poison MMIO")
        (.vis (.fault c "unsupported poison MMIO")) s
  | io (s : System p d) (c dev : Nat) (a : Bus.Access) (t : d.State) (q : Bus.Queue)
      (space : a.space = .mmio)
      (route : routed (p := p) (d := d) b s c a.addr a.width (some dev) = true)
      (issue : Bus.issue d (s.devices dev) (s.bus dev) a = some (t, q)) :
      Handle p d b s c (request a) (if a.write then .unit else .word a.value)
        (.vis (a.event c dev))
        { s with devices := DMA.update s.devices dev t, bus := DMA.update s.bus dev q }
  | fault (s : System p d) (c : CpuId) (why : String) :
      Handle p d b s c (.fault why) (.faulted why) (.vis (.fault c why)) s

/-- A poison store either reaches translated RAM or faults without
changing any hardware state. It cannot enqueue a posted write. -/
theorem Handle.poison_store {b : Binding} {s t : System p d} {c req res l pa w}
    (h : Handle p d b s c req res l t) (store : req = .storePoison pa w) :
    (routed (p := p) (d := d) b s c pa w none = true ∧ res = .unit ∧
      ∃ x : UInt64, x.toNat < 2^(8*w) ∧ l = .vis (.memWrite c .normal pa w x .none) ∧
        t = DMA.store (base := platform p) (d := d) s pa w x true) ∨
    (res = .faulted "unsupported poison MMIO" ∧
      l = .vis (.fault c "unsupported poison MMIO") ∧ t = s) := by
  cases h with
  | writePoison =>
    rename_i p' w' x fits ram
    cases store
    exact .inl ⟨ram, rfl, x, fits, rfl, rfl⟩
  | ioPoison => exact .inr ⟨rfl, rfl, rfl⟩
  | io =>
    unfold request at store
    split at store <;> contradiction
  | _ => contradiction

/-- A shared load observes exactly the marked physical bytes. CPU identity,
virtual aliases and the particular stored representation are irrelevant. -/
theorem Handle.load_poison_iff {b : Binding} {s t : System p d} {c req res l pa w x}
    (h : Handle p d b s c req res l t) (read : l = .vis (.memRead c .normal pa w x .none)) :
    res = .poison ↔ ∃ i, i < w ∧ s.memorySys.poison (pa.toNat + i).toUInt64 = true := by
  cases h with
  | read =>
    cases read
    simp [readResponse, DMA.hasPoison, List.any_eq_true]
  | io =>
    unfold Bus.Access.event at read
    split at read <;> cases read
  | _ => cases read

theorem read_after_store (s : System p d) (pa : PhysAddr) (w : Nat) (x : UInt64)
    (poison : Bool) (width : 0 < w) (extent : pa.toNat + w ≤ 2^64) :
    readResponse (p := p) (d := d) (DMA.store (base := platform p) (d := d) s pa w x poison)
        pa w = .poison ↔ poison = true := by
  simp [readResponse, DMA.store, DMA.hasPoison_mark _ _ _ _ width extent]

/-- Include all raw hardware interleavings, even early release, stale
translations and late completions. Unsupported requests have no response. -/
inductive Interleave (p : Platform) (d : DeviceSpec) (b : Binding) :
    System p d → Label → System p d → Prop where
  | hardware {s l t} (h : DMA.Step (platform p) d s l t) : Interleave p d b s l t
  | cpu {s l t} (c : CpuId) (ready : Ready (p := p) (d := d) b s c)
      (h : Step (DMA.platform p d) (resolve b s c) (Handle p d b) c s l t) :
      Interleave p d b s l t

def machine (p : Platform) (d : DeviceSpec) (b : Binding) :
    MachineSemantics (DMA.platform (platform p) d) := ⟨Interleave p d b⟩

/-- A route implies that the CPU can run without waiting for a page
walk. A stale hit is just as usable here as a fresh translation. -/
theorem routed_ready {b : Binding} {s : System p d} {c pa w dev}
    (route : routed (p := p) (d := d) b s c pa w dev = true) :
    Ready (p := p) (d := d) b s c := by
  obtain ⟨v, op, hit, _⟩ := routed_hit route
  intro a n addr i hi miss
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (op.symm.trans addr))
  rw [MMU.hitRange_byte hit i hi] at miss
  contradiction

/-- This direction applies to LLVM steps only. Raw bus activity can also
appear in an interleaving without consulting this CPU's translation. -/
theorem mmio_write_routed {b : Binding} {s t : System p d} {c dev pa w x}
    (step : Step (DMA.platform p d) (resolve b s c) (Handle p d b) c s
      (.vis (.mmioWrite c dev pa w x)) t) :
    routed (p := p) (d := d) b s c pa w (some dev) = true := by
  generalize eq : Label.vis (.mmioWrite c dev pa w x) = l at step
  cases step with
  | tau | ret => contradiction
  | vis u f req k res l pc next handled =>
    cases handled with
    | io =>
      rename_i dev' a bank q space issue route
      cases a with
      | mk sp addr width val write =>
        cases sp <;> cases write <;> simp [Bus.Access.event] at eq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
        exact route
    | _ => simp at eq

/-- Invalidate one byte of the current operand. Exactly the acknowledging
CPUs lose this route, irrespective of the page tables or the stored value. -/
theorem routed_shootdown {b : Binding} {s : System p d} {c v w}
    (op : operand b (s.cpus c).control = some (v, w))
    (i : Nat) (hi : i < w) (ack : CpuId → Bool) (pa : PhysAddr) (dev : Option DeviceId) :
    let a : CpuVA := ⟨(v.addr.toNat + i).toUInt64⟩
    let t : System p d := { s with cpus := fun k => { s.cpus k with
      tlb := MMU.shootdown (fun j => (s.cpus j).tlb) ack a k } }
    Interleave p d b s .tau t ∧
    routed (p := p) (d := d) b t c pa w dev =
      (!ack c && routed (p := p) (d := d) b s c pa w dev) := by
  intro a t
  refine ⟨.hardware (.shootdown (base := platform p) (d := d) s ack a), ?_⟩
  cases done : ack c with
  | false => simp [routed, t, MMU.shootdown, done]
  | true =>
    have blocked := MMU.shootdown_blocks_range (fun j => (s.cpus j).tlb) ack v pa w i hi c done
    simp only [routed, t, a, op, blocked]
    simp

private theorem resolve_hit {b : Binding} {s : System p d} {c : CpuId} {r : Rt}
    {ptr : Val} {ty : Ty} {v pa w}
    (addr : access b.locate r ty ptr = some (v, w))
    (hit : MMU.hitRange (s.cpus c).tlb v pa w = true) :
    privatePtr r ptr = false ∧
    access (resolve (p := p) (d := d) b s c) r ty ptr = some (pa, w) := by
  have allHit : (List.range w).all (fun i =>
      ((s.cpus c).tlb ⟨(v.addr.toNat + i).toUInt64⟩).isSome) = true := by
    rw [List.all_eq_true]
    intro i hi
    rw [MMU.hitRange_byte hit i (List.mem_range.mp hi)]
    rfl
  have bounds := hit
  simp only [MMU.hitRange, Bool.and_eq_true, decide_eq_true_eq] at bounds
  have first : (s.cpus c).tlb v = some pa := by
    simpa using MMU.hitRange_byte hit 0 bounds.1.1.1.1
  cases shared : privatePtr r ptr <;>
    cases value : evalVal r 64 ptr <;>
    simp [access, shared, value, guard, failure, Option.bind_eq_some_iff] at addr
  obtain ⟨size, _, loc, rfl, rfl⟩ := addr
  simp only [access, shared, value, resolve, loc, Option.bind_eq_bind, Option.bind_some, allHit]
  simp [guard, size, bounds.1.1.2, first]

/-- A concrete integer store issued to a posted register appends exactly
the masked SSA value. The write changes neither the bank nor DMA state.
The value can come from any successful private prefix, including freeze. -/
theorem posted_store {b : Binding} {s : System p d} {c dev pa} {f : Frame}
    {bits align : Nat} {ptr value : Val} {rest : List Stmt} {x : Word} {reg : Register}
    (pc : (s.cpus c).control = .running f)
    (body : f.block.body = ⟨none, .store (.i bits) ptr value align⟩ :: rest)
    (word : evalScalar f.rt bits value = some (.word x))
    (route : routed (p := p) (d := d) b s c pa (typeSize (.i bits)) (some dev) = true)
    (found : d.addressMap.find? (fun r =>
      r.address == pa && r.space == .mmio && r.width == typeSize (.i bits)) = some reg)
    (fit : reg.fits (maskU bits x).toUInt64 = true) (posted : reg.posted = true) :
    let y := (maskU bits x).toUInt64
    ∃ t, Interleave p d b s (.vis (.mmioWrite c dev pa (typeSize (.i bits)) y)) t ∧
      t.bus dev = s.bus dev ++ [(reg, y)] ∧ t.devices = s.devices ∧
      t.iommu = s.iommu ∧ t.memory = s.memory ∧ (t.cpus c).control = resume f rest f.rt := by
  intro y
  obtain ⟨v, addr, hit, _⟩ := routed_hit route
  simp only [pc, operand, body] at addr
  obtain ⟨shared, resolved⟩ := resolve_hit (p := p) (d := d) (s := s) (c := c) addr hit
  let a : Bus.Access := ⟨.mmio, pa, typeSize (.i bits), y, true⟩
  have issue := Bus.posted_invisible d (s.devices dev) (s.bus dev) a reg found fit rfl posted
  have req : ∃ k, next (resolve (p := p) (d := d) b s c) f = .vis (request a) k ∧
      k .unit = resume f rest f.rt := by
    simp [next, body, internal, shared, resolved, Ty.bits, word, request, a, y]
  obtain ⟨k, step, cont⟩ := req
  refine ⟨_, .cpu c (routed_ready route) (.vis _ _ f _ k _ _ pc step
    (.io _ c dev a _ _ rfl route issue)), ?_, ?_, rfl, rfl, ?_⟩
  · simp [setControl, DMA.update, a]
  · funext i
    by_cases h : i = dev <;> simp [setControl, DMA.update, h]
  · simp [setControl, a, cont]

/-- A routed poison payload faults at the MMIO boundary. No write is
queued and no outstanding transfer or physical byte is changed. -/
theorem poison_mmio {b : Binding} {s : System p d} {c dev pa} {f : Frame}
    {bits align : Nat} {ptr value : Val} {rest : List Stmt}
    (pc : (s.cpus c).control = .running f)
    (body : f.block.body = ⟨none, .store (.i bits) ptr value align⟩ :: rest)
    (poison : evalScalar f.rt bits value = some .poison)
    (route : routed (p := p) (d := d) b s c pa (typeSize (.i bits)) (some dev) = true) :
    Interleave p d b s (.vis (.fault c "unsupported poison MMIO"))
      (setControl (p := DMA.platform p d) s c (.faulted "unsupported poison MMIO")) := by
  obtain ⟨v, addr, hit, _⟩ := routed_hit route
  simp only [pc, operand, body] at addr
  obtain ⟨shared, resolved⟩ := resolve_hit (p := p) (d := d) (s := s) (c := c) addr hit
  have req : ∃ k, next (resolve (p := p) (d := d) b s c) f =
      .vis (.storePoison pa (typeSize (.i bits))) k ∧
      k (.faulted "unsupported poison MMIO") = .faulted "unsupported poison MMIO" := by
    simp [next, body, internal, shared, resolved, Ty.bits, poison]
  obtain ⟨k, step, cont⟩ := req
  rw [← cont]
  exact .cpu c (routed_ready route) (.vis _ _ f _ k _ _ pc step (.ioPoison _ c dev _ _ route))

private theorem no_operand (b : Binding) (f : Frame) (st : Stmt) (rest : List Stmt)
    (ok : internal f.rt st.body = true) :
    operand b (resume f (st :: rest) f.rt) = none := by
  obtain ⟨name, i⟩ := st
  cases i <;> try rfl
  all_goals
    cases ‹Ty› <;> simp [internal] at ok <;> simp [operand, resume, access, ok, guard]

private theorem overwrite (s : State p) (c : CpuId) (x y : Control) :
    setControl (setControl s c x) c y = setControl s c y := by
  simp only [setControl]
  congr 1
  funext k
  by_cases h : k = c <;> simp [h]

/-- A checked internal prefix can execute on any CPU without a page walk
or a device response. Only that CPU's control changes. The remaining
instructions still run through the ordinary translated effect path. -/
theorem internal_steps (b : Binding) (s : System p d) (c : CpuId) (f : Frame)
    (body rest : List Stmt) {t : Rt}
    (pc : (s.cpus c).control = resume f (body ++ rest) f.rt)
    (checked : runInternal f.rt body = some t) :
    Steps (machine p d b) s (List.replicate body.length .tau)
      (setControl (p := DMA.platform p d) s c (resume f rest t)) := by
  induction body generalizing s f with
  | nil =>
    have eq : t = f.rt := (Option.some.inj checked).symm
    subst t
    have same : setControl (p := DMA.platform p d) s c (resume f rest f.rt) = s := by
      rw [← show (s.cpus c).control = resume f rest f.rt from pc]
      simp only [setControl]
      congr 1
      funext k
      by_cases h : k = c <;> simp [h]
    rw [same]
    exact .refl _
  | cons st body ih =>
    cases ok : internal f.rt st.body <;> cases step : applyInstr f.rt st.result st.body <;>
      simp [runInternal, ok, step, guard, failure] at checked
    rename_i r
    let u := setControl (p := DMA.platform p d) s c (resume f (body ++ rest) r)
    have tail := ih u { f with rt := r } (by simp [u, setControl, resume]) checked
    simp only [u, overwrite] at tail
    rw [List.length_cons, List.replicate_succ]
    refine .step (.cpu c ?_ (.tau _ { f with block := { f.block with body := st :: (body ++ rest) } }
      (resume f (body ++ rest) r) pc ?_)) tail
    · unfold Ready
      rw [pc, List.cons_append, no_operand b f st _ ok]
      simp
    · simp [next, ok, step, resume]

private theorem withControl_eq (s : State p) (c : CpuId) (x : Control) :
    DMA.withControl s c x = setControl s c x := by
  simp only [setControl, DMA.withControl]
  congr 1
  funext k
  by_cases h : k = c <;> simp [h]

/-- Hardware cannot inspect or consume an LLVM continuation. The simulation
keeps every hardware label, including faults in translation and DMA events. -/
def controlSim (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (before after : Control) :
    ForwardSim (DMA.machine (platform p) d) (machine p d b) some where
  rel s t := (s.cpus c).control = before ∧ t = setControl (p := DMA.platform p d) s c after
  sim s l u t rel h := by
    obtain ⟨pc, rfl⟩ := rel
    obtain ⟨same, step⟩ := DMA.control_frame (base := platform p) (d := d) h c after
    rw [withControl_eq (p := DMA.platform p d), withControl_eq (p := DMA.platform p d)] at step
    exact ⟨_, Steps.single (M := machine p d b) (.hardware step), same.trans pc, rfl⟩

theorem hardware_steps {s u : System p d} {tr} (b : Binding)
    (run : Steps (DMA.machine (platform p) d) s tr u) :
    Steps (machine p d b) s tr u := by
  induction run with
  | refl => exact .refl _
  | step h _ ih => exact .step (.hardware h) ih

/-- Routing entails both the absence of a pending walk and the exact
load request emitted by the scalar continuation. -/
theorem routed_load {b : Binding} {s : System p d} {c pa w dev} {f : Frame}
    {name bits ptr align rest}
    (pc : (s.cpus c).control = .running f)
    (body : f.block.body = ⟨name, .load (.i bits) ptr align⟩ :: rest)
    (route : routed (p := p) (d := d) b s c pa w dev = true) :
    Ready (p := p) (d := d) b s c ∧
    ∃ k, next (resolve b s c) f = .vis (.load .normal pa w .none) k ∧
      ∀ x : UInt64, k (.word x) =
        resume f rest (f.rt.bindResult name (.word (maskU bits x.toNat))) := by
  obtain ⟨v, op, hit, _⟩ := routed_hit route
  rw [pc] at op
  simp only [operand, body] at op
  obtain ⟨shared, load⟩ := resolve_hit (p := p) (d := d) (s := s) (c := c) op hit
  refine ⟨routed_ready route, ?_⟩
  simp only [next, body, internal, shared, Bool.false_eq_true, ↓reduceIte, load]
  exact ⟨_, rfl, fun _ => rfl⟩

/-- Every successful LLVM read of this register requires a full route
and an empty queue. The event carries the value before read-to-clear. -/
theorem mmio_read_observed {cfg : DeviceConfig} {b : Binding} {s t : System p cfg.spec}
    {c dev v} {r : Register}
    (mmio : r.space = .mmio) (det : r.nondeterministic = false)
    (found : cfg.registers.find? (fun x =>
      x.address == r.address && x.space == r.space && x.width == r.width) = some r)
    (step : Step (DMA.platform p cfg.spec) (resolve b s c) (Handle p cfg.spec b) c s
      (.vis (.mmioRead c dev r.address r.width v)) t) :
    routed (p := p) (d := cfg.spec) b s c r.address r.width (some dev) = true ∧
    s.bus dev = [] ∧ t.bus dev = [] ∧ v = (s.devices dev : Bank).value r.space r.address ∧
    t.devices dev = (if r.r2c then DeviceConfig.put (s.devices dev) r 0 else s.devices dev) := by
  generalize eq : Label.vis (.mmioRead c dev r.address r.width v) = l at step
  cases step with
  | tau | ret => contradiction
  | vis u f req k res l pc next handled =>
    cases handled with
    | io =>
      rename_i dev' a bank q space issue route
      cases a with
      | mk sp addr width val write =>
        cases sp <;> cases write <;> simp [Bus.Access.event] at eq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
        rw [← mmio] at issue
        obtain ⟨empty, _, sample, post, rfl⟩ := (Bus.read_iff cfg _ _ _ _ r _ found det).mp issue
        refine ⟨route, empty, ?_, sample, ?_⟩
        · simp [setControl, DMA.update]
        · simp only [setControl, DMA.update, ↓reduceIte, eq_self]
          exact post
    | _ => simp at eq

/-- A deterministic register can be read by draining the pending FIFO,
sampling its resulting value, and resuming the LLVM load. The post-state
includes the optional read-to-clear update. No DMA transaction is drained. -/
theorem mmio_readback {cfg : DeviceConfig} {b : Binding} {s : System p cfg.spec}
    {c dev : Nat} {f : Frame} {name bits ptr align rest} {r : Register}
    (pc : (s.cpus c).control = .running f)
    (body : f.block.body = ⟨name, .load (.i bits) ptr align⟩ :: rest)
    (route : routed (p := p) (d := cfg.spec) b s c r.address r.width (some dev) = true)
    (mmio : r.space = .mmio) (det : r.nondeterministic = false)
    (found : cfg.registers.find? (fun x =>
      x.address == r.address && x.space == r.space && x.width == r.width) = some r)
    (ok : cfg.validBank = true)
    (valid : Bus.Valid cfg (s.devices dev) (s.bus dev)) :
    let bank : Bank := Bus.drain cfg.spec (s.devices dev) (s.bus dev)
    let v := bank.value r.space r.address
    ∃ t, Steps (machine p cfg.spec b) s
      (List.replicate (s.bus dev).length .tau ++ [.vis (.mmioRead c dev r.address r.width v)]) t ∧
      (t.cpus c).control = resume f rest (f.rt.bindResult name (.word (maskU bits v.toNat))) ∧
      t.bus dev = [] ∧ t.devices dev = (if r.r2c then DeviceConfig.put bank r 0 else bank) ∧
      t.iommu = s.iommu ∧ t.memory = s.memory ∧ (t.cpus c).tlb = (s.cpus c).tlb := by
  intro bank v
  let u : System p cfg.spec := { s with devices := DMA.update s.devices dev bank
                                        bus := DMA.update s.bus dev [] }
  have path := hardware_steps (p := p) (d := cfg.spec) b
    (DMA.flush_queue (base := platform p) (d := cfg.spec) s dev)
  obtain ⟨ready, k, requestEq, reply⟩ := routed_load (p := p) (d := cfg.spec)
    (s := u) (f := f) pc body route
  have inv := Bus.drain_valid ok valid
  have fits : r.fits v = true := inv r (List.mem_of_find?_eq_some found)
  let t := if r.r2c then DeviceConfig.put bank r 0 else bank
  have issue : Bus.issue cfg.spec (u.devices dev) (u.bus dev)
      ⟨r.space, r.address, r.width, v, false⟩ = some (t, []) := by
    apply (Bus.read_iff cfg _ _ _ _ r _ found det).mpr
    simp [u, DMA.update, fits, v, t]
  have step := Step.vis (p := DMA.platform p cfg.spec) (resolve := resolve b u c)
    (handle := Handle p cfg.spec b) (c := c)
    u _ f _ k _ _ pc requestEq
    (.io u c dev ⟨r.space, r.address, r.width, v, false⟩ t [] mmio route issue)
  rw [show Bus.Access.event ⟨r.space, r.address, r.width, v, false⟩ c dev =
    .mmioRead c dev r.address r.width v by simp [Bus.Access.event, mmio]] at step
  refine ⟨_, path.trans (.single (.cpu c ready step)), ?_, ?_, ?_, rfl, rfl, ?_⟩
  all_goals simp [setControl, DMA.update, reply, t] <;> rfl

/-- Compose a translated register read, an arbitrary private computation
and a posted write. The address is checked again after the computation.
This constructs one uninterrupted trace. It gives no atomicity guarantee.
The register reflects read-to-clear until the new write is flushed. -/
theorem mmio_transform {cfg : DeviceConfig} {b : Binding} {s : System p cfg.spec}
    {c dev : Nat} {f : Frame} {name bits src dst value ra wa body rest}
    {r : Register} {out : Rt} {x : Word}
    (pc : (s.cpus c).control = .running f)
    (code : f.block.body = ⟨name, .load (.i bits) src ra⟩ ::
      (body ++ ⟨none, .store (.i bits) dst value wa⟩ :: rest))
    (route : routed (p := p) (d := cfg.spec) b s c r.address r.width (some dev) = true)
    (mmio : r.space = .mmio) (det : r.nondeterministic = false) (posted : r.posted = true)
    (found : cfg.registers.find? (fun a =>
      a.address == r.address && a.space == r.space && a.width == r.width) = some r)
    (ok : cfg.validBank = true)
    (valid : Bus.Valid cfg (s.devices dev) (s.bus dev))
    (same : access b.locate out (.i bits) dst = access b.locate f.rt (.i bits) src)
    (word : evalScalar out bits value = some (.word x))
    (fits : r.fits (maskU bits x).toUInt64 = true) :
    let bank : Bank := Bus.drain cfg.spec (s.devices dev) (s.bus dev)
    let v := bank.value r.space r.address
    let loaded := f.rt.bindResult name (.word (maskU bits v.toNat))
    let y := (maskU bits x).toUInt64
    runInternal loaded body = some out →
    ∃ t, Steps (machine p cfg.spec b) s
      ((List.replicate (s.bus dev).length .tau ++ [.vis (.mmioRead c dev r.address r.width v)]) ++
       List.replicate body.length .tau ++ [.vis (.mmioWrite c dev r.address r.width y)]) t ∧
      (t.cpus c).control = resume f rest out ∧ t.bus dev = [(r, y)] ∧
      t.devices dev = (if r.r2c then DeviceConfig.put bank r 0 else bank) ∧
      t.iommu = s.iommu ∧ t.memory = s.memory := by
  intro bank v loaded y checked
  let tail : List Stmt := ⟨none, .store (.i bits) dst value wa⟩ :: rest
  obtain ⟨t, read, atLoad, empty, state, io, mem, tlb⟩ :=
    mmio_readback pc code route mmio det found ok valid
  let g : Frame := { f with rt := out, block := { f.block with body := tail } }
  let u := setControl (p := DMA.platform p cfg.spec) t c (.running g)
  have middle : Steps (machine p cfg.spec b) t (List.replicate body.length .tau) u :=
    internal_steps (p := p) (d := cfg.spec) b t c { f with rt := loaded } body tail atLoad checked
  have atStore : (u.cpus c).control = .running g := by simp [u, setControl]
  have route' : routed (p := p) (d := cfg.spec) b u c r.address r.width (some dev) = true := by
    have cache : (u.cpus c).tlb = (s.cpus c).tlb := by simpa [u, setControl] using tlb
    simp only [routed, atStore, pc, cache, g, tail, operand, code, same] at route ⊢
    exact route
  obtain ⟨_, op, _⟩ := routed_hit route
  simp only [pc, operand, code, access, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at op
  obtain ⟨_, _, _, _, _, _, _, _, _, width⟩ := op
  rw [← width] at route'
  have lookup : cfg.spec.addressMap.find? (fun a =>
      a.address == r.address && a.space == .mmio && a.width == typeSize (.i bits)) = some r := by
    rw [width, ← mmio]
    exact found
  obtain ⟨z, write, queue, banks, dma, ram, done⟩ :=
    posted_store (p := p) (d := cfg.spec) (f := g) (bits := bits) (align := wa)
      (ptr := dst) (value := value) (rest := rest) atStore rfl word route' lookup fits posted
  rw [width] at write
  exact ⟨z, (read.trans middle).trans (.single write), done,
    queue.trans (by change t.bus dev ++ _ = _; rw [empty]; rfl),
    (congrFun banks dev).trans state, dma.trans io, ram.trans mem⟩

/-- The same private computation can run before or after any finite raw
hardware trace, with identical final state. This does not move a shared
access, IRQ handler or another LLVM instruction across the trace. -/
theorem internal_commutes (b : Binding) (c : CpuId) (f : Frame)
    (body rest : List Stmt) {t : Rt} {s u : System p d} {tr}
    (pc : (s.cpus c).control = resume f (body ++ rest) f.rt)
    (checked : runInternal f.rt body = some t)
    (run : Steps (DMA.machine (platform p) d) s tr u) :
    let last := setControl (p := DMA.platform p d) u c (resume f rest t)
    let silent := List.replicate body.length Label.tau
    Steps (machine p d b) s (silent ++ tr) last ∧ Steps (machine p d b) s (tr ++ silent) last := by
  let sim := controlSim p d b c (resume f (body ++ rest) f.rt) (resume f rest t)
  obtain ⟨v, path, final, rfl⟩ := sim.sound_steps run
    (s₂ := setControl (p := DMA.platform p d) s c (resume f rest t)) ⟨pc, rfl⟩
  rw [DMA.identity_trace] at path
  exact ⟨(internal_steps b s c f body rest pc checked).trans path,
    (hardware_steps b run).trans (internal_steps b u c f body rest final checked)⟩

/-- Expose private bytes in the last running frame before the return step.
The tick count is independent of the surrounding device and memory state. -/
theorem frame_path (b : Binding) (c : CpuId) (f : Fn) {fuel : Nat} {r : Rt}
    {label : String} {v : Scalar} {final : Frame}
    (checked : runLocalFrame f fuel r label = some (final, v)) :
    ∃ blk n, f.blocks.find? (fun k => k.label == label) = some blk ∧
      ∀ s : System p d, (s.cpus c).control = .running ⟨f, blk, r⟩ →
        Steps (machine p d b) s (List.replicate n .tau)
          (setControl (p := DMA.platform p d) s c (.running final)) ∧
        (machine p d b).step (setControl (p := DMA.platform p d) s c (.running final)) .tau
          (setControl (p := DMA.platform p d) s c (.halted v)) := by
  induction fuel generalizing r label with
  | zero => contradiction
  | succ fuel ih =>
    simp only [runLocalFrame, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨blk, found, _, supported, t, body, out, term, rest⟩ := checked
    have ok : localTerm blk.term = true := by
      cases h : localTerm blk.term
      · simp [guard, h, failure] at supported
      · rfl
    let last : Frame := ⟨f, { blk with body := [] }, t⟩
    let stop (s : System p d) := setControl (p := DMA.platform p d) s c (.running last)
    have path (s : System p d) (pc : (s.cpus c).control = .running ⟨f, blk, r⟩) :
        Steps (machine p d b) s (List.replicate blk.body.length .tau) (stop s) :=
      internal_steps b s c ⟨f, blk, r⟩ blk.body [] (by simpa [resume] using pc) body
    have stopped (s : System p d) : ((stop s).cpus c).control = .running last := by
      simp [stop, setControl]
    have ready (s : System p d) : Ready (p := p) (d := d) b (stop s) c := by
      simp [Ready, stopped, operand, last]
    cases out with
    | done x =>
      cases rest
      refine ⟨blk, blk.body.length, found, ?_⟩
      intro s pc
      have ret : Interleave p d b (stop s) .tau
          (setControl (p := DMA.platform p d) (stop s) c (.halted v)) :=
        .cpu c (ready s) (.ret _ last v (stopped s) (by simp [next, last, ok, term]))
      refine ⟨path s pc, ?_⟩
      simpa only [stop, overwrite, last, machine] using ret
    | jump dest =>
      obtain ⟨target, n, lookup, tail⟩ := ih rest
      refine ⟨blk, blk.body.length + (n + 1), found, ?_⟩
      intro s pc
      let nextPC := Control.running ⟨f, target, t.arrive blk.label⟩
      let u := setControl (p := DMA.platform p d) (stop s) c nextPC
      have jump : Interleave p d b (stop s) .tau u :=
        .cpu c (ready s) (.tau _ last nextPC (stopped s)
          (by simp [next, last, ok, term, lookup, nextPC]))
      obtain ⟨run, ret⟩ := tail u (by simp [u, nextPC, setControl])
      rw [← List.replicate_append_replicate, List.replicate_succ]
      constructor
      · simpa only [u, stop, overwrite] using (path s pc).trans (.step jump run)
      · simpa only [u, stop, overwrite] using ret

theorem local_path (b : Binding) (c : CpuId) (f : Fn) {fuel : Nat} {r : Rt}
    {label : String} {v : Scalar} (checked : runLocal f fuel r label = some v) :
    runFn f fuel r label = some v ∧
    ∃ blk n, f.blocks.find? (fun k => k.label == label) = some blk ∧
      ∀ s : System p d, (s.cpus c).control = .running ⟨f, blk, r⟩ →
        Steps (machine p d b) s (List.replicate n .tau)
          (setControl (p := DMA.platform p d) s c (.halted v)) := by
  obtain ⟨⟨final, x⟩, run, eq⟩ := Option.map_eq_some_iff.mp checked
  change x = v at eq
  subst x
  obtain ⟨blk, n, found, path⟩ := frame_path (p := p) (d := d) b c f run
  refine ⟨runFn_of_frame run, blk, n + 1, found, ?_⟩
  intro s pc
  obtain ⟨steps, ret⟩ := path s pc
  rw [List.replicate_succ']
  exact steps.trans (Steps.single ret)

/-- A private invocation from entry through return can run on either side
of a hardware trace. Both orders preserve every hardware label and reach
the same machine state with the scalar result, even when it is poison.
The binding must justify private block identities for the whole invocation. -/
theorem local_commutes (b : Binding) (c : CpuId) (f : Fn) (args : List Word) (r : Rt)
    {fuel : Nat} {v : Scalar} {s u : System p d} {tr}
    (pc : enter f args r = some (s.cpus c).control)
    (checked : runLocal f fuel (entryState f args r) = some v)
    (run : Steps (DMA.machine (platform p) d) s tr u) :
    runEntryValue f fuel args r = some v ∧
    ∃ n, let last := setControl (p := DMA.platform p d) u c (.halted v)
         let silent := List.replicate n Label.tau
         Steps (machine p d b) s (silent ++ tr) last ∧ Steps (machine p d b) s (tr ++ silent) last := by
  obtain ⟨result, blk, n, lookup, exec⟩ := local_path (p := p) (d := d) b c f checked
  simp only [enter, lookup, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq] at pc
  let sim := controlSim p d b c (.running ⟨f, blk, entryState f args r⟩) (.halted v)
  obtain ⟨_, path, final, rfl⟩ := sim.sound_steps run
    (s₂ := setControl (p := DMA.platform p d) s c (.halted v)) ⟨pc.symm, rfl⟩
  rw [DMA.identity_trace] at path
  exact ⟨result, n, (exec s pc.symm).trans path, (hardware_steps b run).trans (exec u final)⟩

theorem Handle.refines {b : Binding} {s t : System p d} {c req res l}
    (h : Handle p d b s c req res l t) :
    DMA.Step (platform p) d s l t ∨ (s = t ∧ ∃ why, l = .vis (.fault c why)) := by
  cases h with
  | read =>
    rename_i pa w ram
    obtain ⟨v, _, hit, _⟩ := routed_hit ram
    exact .inl (.cpuRead (base := platform p) (d := d) s c v pa w hit)
  | write =>
    rename_i pa w x fits ram
    obtain ⟨v, _, hit, _⟩ := routed_hit ram
    exact .inl (.cpuWrite (base := platform p) (d := d) s c v pa w x false hit fits)
  | writePoison =>
    rename_i pa w x fits ram
    obtain ⟨v, _, hit, _⟩ := routed_hit ram
    exact .inl (.cpuWrite (base := platform p) (d := d) s c v pa w x true hit fits)
  | io =>
    rename_i dev a t q _ issue _
    exact .inl (.io (base := platform p) (d := d) s c dev a t q issue)
  | ioPoison | fault => exact .inr ⟨rfl, _, rfl⟩

/-- Every reachable bank and pending posted write respects the register
map, including while LLVM control is suspended or a transfer is pinned. -/
theorem valid_devices {cfg : DeviceConfig} {b : Binding} {init : System p cfg.spec}
    (ok : cfg.validBank = true)
    (start : DMA.ValidDevices (base := platform p) cfg init) :
    ∀ t, Reachable (machine p cfg.spec b) init t →
      DMA.ValidDevices (base := platform p) cfg t := by
  apply Reachable.invariant_induction start
  intro s l t inv h
  cases h with
  | hardware hw => exact DMA.valid_devices_step ok inv hw
  | cpu c _ step =>
    cases step with
    | tau | ret => exact inv
    | vis u f req k res l pc h handled =>
      rcases handled.refines with hw | ⟨rfl, _⟩
      · exact DMA.valid_devices_step (t := u) ok inv hw
      · exact inv

/-- Transferring the invariant to an implementation needs state
correspondence for the observed banks and queues, beyond label agreement. -/
def bankBinding {P : Platform} (actual : MachineSemantics P) (init : MachineState P)
    (observe : MachineState P → DeviceId → Bank × Bus.Queue)
    (p : Platform) (cfg : DeviceConfig) (b : Binding) (start : System p cfg.spec) :
    Assumption :=
  ⟨cfg.name, .deviceSpec, ∃ sim : ForwardSim actual (machine p cfg.spec b) some,
    sim.rel init start ∧ ∀ s t, sim.rel s t →
      ∀ dev, observe s dev = (t.devices dev, t.bus dev)⟩

theorem external_valid_devices {P : Platform} {actual : MachineSemantics P}
    {init : MachineState P} {observe : MachineState P → DeviceId → Bank × Bus.Queue}
    {cfg : DeviceConfig} {b : Binding} {start : System p cfg.spec}
    (holds : AllAssumptionsHold [bankBinding actual init observe p cfg b start])
    (ok : cfg.validBank = true)
    (initial : DMA.ValidDevices (base := platform p) cfg start) :
    ∀ s, Reachable actual init s → ∀ dev,
      Bus.Valid cfg (observe s dev).1 (observe s dev).2 := by
  obtain ⟨sim, related, agree⟩ := holds.1
  refine sim.sound_safety (AbsSafe := DMA.ValidDevices (base := platform p) cfg)
    related ?_ (valid_devices ok initial)
  intro s t rel inv dev
  rw [agree s t rel dev]
  exact inv dev

private theorem control_preserves {s : System p d} {r : Region}
    (safe : DMA.Isolated (base := platform p) (d := d) s r) (c : CpuId) (x : Control) :
    DMA.Isolated (base := platform p) (d := d) (setControl (p := DMA.platform p d) s c x) r := by
  obtain ⟨refs, rights, pending, cpu, io⟩ := safe
  refine ⟨refs, rights, pending, ?_, io⟩
  intro k v pa hit
  apply cpu k v pa
  by_cases h : k = c <;> simpa [setControl, h] using hit

theorem isolated_step {b : Binding} {s t : System p d} {l : Label} {r : Region}
    (safe : DMA.Isolated (base := platform p) (d := d) s r)
    (hs : Interleave p d b s l t) :
    DMA.Isolated (base := platform p) (d := d) t r ∧ DMA.Avoids r l ∧
      ∀ pa, r pa = true → t.memory pa = s.memory pa := by
  cases hs with
  | hardware h => exact ⟨DMA.isolated_step safe h, DMA.isolated_access safe h⟩
  | cpu c _ h =>
    cases h with
    | tau | ret => exact ⟨control_preserves safe c _, trivial, fun _ _ => rfl⟩
    | vis u f req k res l pc h handled =>
      rcases handled.refines with hw | ⟨rfl, why, rfl⟩
      · have access := DMA.isolated_access safe hw
        exact ⟨control_preserves (DMA.isolated_step safe hw) c _, access⟩
      · exact ⟨control_preserves safe c _, trivial, fun _ _ => rfl⟩

/-- Trace safety includes physical bytes, since DMA completion labels
alone do not reveal the pinned destination. -/
theorem isolated_trace {b : Binding} {u : System p d} {r : Region}
    (safe : DMA.Isolated (base := platform p) (d := d) u r)
    {tr t} (run : Steps (machine p d b) u tr t) :
    DMA.Isolated (base := platform p) (d := d) t r ∧
    (∀ l ∈ tr, DMA.Avoids r l) ∧ ∀ pa, r pa = true → t.memory pa = u.memory pa := by
  induction run with
  | refl => exact ⟨safe, by simp, fun _ _ => rfl⟩
  | step h _ ih =>
    obtain ⟨nextSafe, avoid, mem⟩ := isolated_step safe h
    obtain ⟨final, tailSafe, same⟩ := ih nextSafe
    refine ⟨final, ?_, fun pa hp => (same pa hp).trans (mem pa hp)⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact avoid
    · exact tailSafe l hl

/-- Even a pending DMA completion cannot clear a mark after isolation. -/
theorem isolated_marks_trace {b : Binding} {u : System p d} {r : Region}
    (safe : DMA.Isolated (base := platform p) (d := d) u r)
    {tr t} (run : Steps (machine p d b) u tr t) (a : PhysAddr) (ha : r a = true) :
    t.memorySys.poison a = u.memorySys.poison a := by
  induction run with
  | refl => rfl
  | step h _ ih =>
    refine (ih (isolated_step safe h).1).trans ?_
    cases h with
    | hardware hw => exact DMA.isolated_marks safe hw a ha
    | cpu c _ exec =>
      cases exec with
      | tau | ret => rfl
      | vis u f req k res l pc next handled =>
        rcases handled.refines with hw | ⟨rfl, _, _⟩
        · exact DMA.isolated_marks safe hw a ha
        · rfl

private theorem covered_control {s : System p d} {r : Region} {tr : Trace}
    (h : DMA.Covered (base := platform p) (d := d) s r tr) (c : CpuId) (x : Control) :
    DMA.Covered (base := platform p) (d := d) (setControl (p := DMA.platform p d) s c x) r tr := by
  obtain ⟨pt, rights, cpu, io⟩ := h
  refine ⟨pt, rights, ?_, io⟩
  intro k v pa hit
  apply cpu k v pa
  by_cases eq : k = c <;> simpa [setControl, eq] using hit

/-- Check the invalidations in the actual interleaving. Local LLVM steps
and faults consume no invalidation obligations. -/
theorem covered_trace {b : Binding} {s t : System p d} {tr : Trace} {r : Region}
    (h : DMA.Covered (base := platform p) (d := d) s r tr)
    (run : Steps (machine p d b) s tr t) :
    DMA.Covered (base := platform p) (d := d) t r [] := by
  induction run with
  | refl => exact h
  | step step _ ih =>
    apply ih
    cases step with
    | hardware hw => exact DMA.covered_step h hw
    | cpu c _ exec =>
      cases exec with
      | tau | ret =>
        apply covered_control
        simpa [DMA.Covered] using h
      | vis u f req k res l pc next handled =>
        apply covered_control
        rcases handled.refines with hw | ⟨rfl, why, rfl⟩
        · exact DMA.covered_step h hw
        · simpa [DMA.Covered] using h

/-- Release after targeted invalidations. Require a drain at the end of
the interval because a stale IOTLB hit may have started DMA during it.
The guarantee starts at this release, with no global cache flush. -/
theorem selective_teardown {b : Binding} {s t : System p d} {tr : Trace} {r : Region}
    (covered : DMA.Covered (base := platform p) (d := d) s r tr)
    (run : Steps (machine p d b) s tr t)
    (drain : DMA.drained (base := platform p) (d := d) t r) :
    ∃ u, Interleave p d b t .tau u ∧ DMA.Free (base := platform p) (d := d) u r ∧
      u.cpus = t.cpus ∧ u.iommu = t.iommu ∧ u.memory = t.memory ∧
      ∀ tail z, Steps (machine p d b) u tail z →
        DMA.Isolated (base := platform p) (d := d) z r ∧
        (∀ l ∈ tail, DMA.Avoids r l) ∧ ∀ pa, r pa = true → z.memory pa = u.memory pa := by
  have safe := DMA.isolated_of_drained (covered_trace covered run) drain
  have release := DMA.Step.free (base := platform p) (d := d) t r
  refine ⟨_, .hardware release, ?_, rfl, rfl, rfl, fun _ _ path =>
    isolated_trace (DMA.isolated_step safe release) path⟩
  intro pa hp
  simp [hp]

/-- The enclosing program proves the first-release protocol. Its other
steps may freely interleave LLVM execution and hardware activity. -/
theorem reclamation (b : Binding) (M : MachineSemantics (DMA.platform (platform p) d))
    (init : System p d) (r : Region)
    (allocated : ¬ DMA.Free (base := platform p) (d := d) init r)
    (refineStep : ∀ s l t, M.step s l t → Interleave p d b s l t)
    (order : ∀ s l t, M.step s l t → ¬ DMA.Free s r → DMA.Free t r →
      ∃ before : DMA.State (platform p) d,
        DMA.drained before r ∧ s = DMA.flushAll (DMA.revokeRegion before r)) :
    ∀ t, Reachable M init t → DMA.Free t r → DMA.Isolated t r := by
  exact DMA.reclamation_of_preservation M init r allocated
    (fun s l t safe h => (isolated_step safe (refineStep s l t h)).1) order

/-- After a drained teardown, no continuation of the combined machine can
issue a CPU or device RAM access to the region or change its contents. -/
theorem teardown_trace (b : Binding) (s : System p d) (r : Region)
    (drain : DMA.drained (base := platform p) (d := d) s r) :
    ∃ u, Steps (machine p d b) s [.tau, .tau, .tau] u ∧
      DMA.Free (base := platform p) (d := d) u r ∧
      ∀ tr t, Steps (machine p d b) u tr t →
        DMA.Isolated (base := platform p) (d := d) t r ∧
        (∀ l ∈ tr, DMA.Avoids r l) ∧ ∀ pa, r pa = true → t.memory pa = u.memory pa := by
  obtain ⟨u, steps, freed, safe⟩ := DMA.teardown_reaches_free (base := platform p) (d := d) s r drain
  refine ⟨u, ?_, freed, ?_⟩
  · exact hardware_steps b steps
  exact fun _ _ run => isolated_trace safe run

/-- Project every interleaving, including CPU faults, onto the outstanding
queue. LLVM control updates cannot fabricate a completion. -/
theorem queue_projection (p : Platform) (d : DeviceSpec) (b : Binding) :
    DMA.Drain.Projects (base := platform p) (d := d) (machine p d b) := by
  suffices ∀ (s : System p d) l (t : System p d), Interleave p d b s l t →
      DMA.Drain.Change s.iommu.outstanding l t.iommu.outstanding from this
  intro s l t step
  cases step with
  | hardware h => exact DMA.Drain.step_change h
  | cpu c _ h =>
    cases h with
    | tau | ret => exact .idle rfl rfl
    | vis _ _ _ _ _ _ _ _ handled =>
      rcases handled.refines with hw | ⟨rfl, why, rfl⟩
      · exact DMA.Drain.step_change hw
      · exact .idle rfl rfl

/-- For a reachable queue starting from empty, during a quiet interval
the completion check decides whether any DMA still pins the region. -/
theorem drain_iff {b : Binding} {init s t : System p d} {tr r}
    (empty : init.iommu.outstanding = [])
    (reach : Reachable (machine p d b) init s)
    (run : Steps (machine p d b) s tr t)
    (quiet : ∀ l ∈ tr, (DMA.Drain.target l).any r = false) :
    DMA.Drain.check r s.iommu.outstanding tr = true ↔
      DMA.NoOutstandingDMA (base := platform p) (d := d) t r := by
  have proj := queue_projection p d b
  apply DMA.Drain.check_iff proj run _ quiet
  exact DMA.Drain.unique_reachable proj (by simp [DMA.Drain.Unique,
    DMA.Drain.multiplicity, empty]) reach

/-- Only live CPU references need a separate drain premise. Device
completions are checked against the queue at the start of the interval. -/
theorem drained_of_check {b : Binding} {s t : System p d} {tr r}
    (run : Steps (machine p d b) s tr t)
    (pass : DMA.Drain.check r s.iommu.outstanding tr = true)
    (refs : ∀ c, (t.memorySys.refs c).any r = false) :
    DMA.drained (base := platform p) (d := d) t r := by
  have noDMA := DMA.Drain.check_sound (queue_projection p d b) run pass
  exact ⟨refs, List.any_eq_false.mpr (fun x hx => by simp [noDMA x hx])⟩

/-- A stale hit can submit a transfer during the initial invalidations.
Start counting from the queue after those submissions. The final window
can overlap the remaining invalidations and the last write to the region. -/
theorem checked_teardown {b : Binding} {s mid t : System p d} {pre window r}
    (covered : DMA.Covered (base := platform p) (d := d) s r (pre ++ window))
    (before : Steps (machine p d b) s pre mid)
    (run : Steps (machine p d b) mid window t)
    (pass : DMA.Drain.check r mid.iommu.outstanding window = true)
    (refs : ∀ c, (t.memorySys.refs c).any r = false) :
    ∃ u, Steps (machine p d b) s (pre ++ window ++ [.tau]) u ∧
      DMA.Free (base := platform p) (d := d) u r ∧
      u.cpus = t.cpus ∧ u.iommu = t.iommu ∧ u.memory = t.memory ∧
      ∀ rest z, Steps (machine p d b) u rest z →
        DMA.Isolated (base := platform p) (d := d) z r ∧
        (∀ l ∈ rest, DMA.Avoids r l) ∧ ∀ pa, r pa = true → z.memory pa = t.memory pa := by
  have path := before.trans run
  obtain ⟨u, release, free, cpus, io, bytes, safe⟩ :=
    selective_teardown covered path (drained_of_check run pass refs)
  refine ⟨u, path.trans (.single release), free, cpus, io, bytes, ?_⟩
  simpa only [bytes] using safe

private theorem irq_balance {cfg : DeviceConfig} {b : Binding}
    (dev : DeviceId) (ordered : cfg.completionBeforeIrq = true)
    {a z : System p cfg.spec} {l} (step : Interleave p cfg.spec b a l z) :
    DMA.Balance (base := platform p) (cfg := cfg) dev a l z := by
  cases step with
  | hardware h => exact DMA.step_balance dev ordered h
  | cpu c _ h =>
    cases h with
    | tau | ret => exact ⟨rfl, Nat.le_refl _⟩
    | vis u f req k res l pc h handled =>
      rcases handled.refines with hw | ⟨rfl, why, rfl⟩
      · have balance := DMA.step_balance dev ordered hw
        exact balance
      · exact ⟨rfl, Nat.le_refl _⟩

/-- Each prefix of an LLVM execution interleaved with autonomous hardware
events accounts for IRQ raises using completions of the same device. An
instruction fault, a posted write or a frozen value cannot grant credit. -/
theorem irq_order {cfg : DeviceConfig} {b : Binding}
    (dev : DeviceId) (ordered : cfg.completionBeforeIrq = true)
    {s t tr} (run : Steps (machine p cfg.spec b) s tr t) :
    DMA.Ordered dev (s.iommu.outstanding.countP (fun x => x.dev == dev))
      (s.devices dev : Bank).completions tr := by
  exact DMA.ordered_of_balance (base := platform p) (cfg := cfg) dev
    (fun _ _ _ h => irq_balance (p := p) (b := b) dev ordered h) run

end Hardware
end Klean.Llvm.Effect
