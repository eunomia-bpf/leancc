import Solver.Certificate.LinkedBlock
import Solver.Certificate.LoadMap
import Solver.Binary.MemLoop

/-! Complete straight-line ranges with data stores. The instruction port
reads immutable ELF bytes. Effective addresses and values use the current
ISA state, including the results of all preceding stores. -/
namespace Solver.EndToEnd.LinkedWrites
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 Solver.Certificate.LinkedFlow X86

inductive Store where
  | mov (src : Operand)
  | binary (k : BinKind) (src : Operand)
  | unary (k : UnKind)
  | set (cc : Cc)

def Store.op (z : Size) (ea : Ea) : Store → X86.Op
  | .mov x => .mov z (.mem ea) x
  | .binary k x => .bin k z (.mem ea) x
  | .unary k => .un k z (.mem ea)
  | .set cc => .setcc cc (.mem ea)

def Store.valid (z : Size) : Store → Bool
  | .mov x => !x.isMem
  | .binary k x => !x.isMem && decide (k ≠ .cmp ∧ k ≠ .test)
  | .unary _ => true
  | .set _ => decide (z = .b)

/-- Read both operands and the carry bit before updating memory. CMP and
TEST discard the result and are excluded by Store.valid. -/
def Store.value (w : Store) (z : Size) (ea : Ea) (next : Val) (c : Cpu) : Val :=
  let a := c.readOperand z next (.mem ea)
  match w with
  | .mov x => c.readOperand z next x
  | .binary k x =>
    let b := c.readOperand z next x
    match k with
    | .add => Flags.addResult z a b
    | .adc => Flags.adcResult z a b c.flags.cf
    | .sub | .cmp => Flags.subResult z a b
    | .sbb => Flags.sbbResult z a b c.flags.cf
    | .and | .test => Value.trunc z (a &&& b)
    | .or => Value.trunc z (a ||| b)
    | .xor => Value.trunc z (a ^^^ b)
  | .unary .inc => Flags.addResult z a 1
  | .unary .dec => Flags.subResult z a 1
  | .unary .neg => Flags.subResult z 0 a
  | .unary .not => Value.trunc z (~~~a)
  | .set cc => if cc.eval c.flags then 1 else 0

theorem Store.step (w : Store) (z : Size) (ea : Ea) (n : Nat) (c : Cpu)
    (live : c.stopped = false) (ok : w.valid z = true) (legal : (w.op z ea).lockIllegal = false) :
    let next := c.rip + BitVec.ofNat 64 n
    let b := X86.step ⟨w.op z ea, n⟩ c
    b.mem = c.mem.writeSize z (ea.addr c next) (w.value z ea next c) ∧
      b.rip = next ∧ b.stopped = false := by
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
  cases w with
  | mov x =>
    have form : wellFormed2 (.mem ea) x = true := ok
    simp only [op, form, Bool.not_true, Bool.false_eq_true, ite_false]
    exact ⟨rfl, rfl, live⟩
  | binary k x =>
    have form : wellFormed2 (.mem ea) x = true :=
      (Bool.and_eq_true_iff.mp ok).1
    simp only [op, form, Bool.not_true, Bool.false_eq_true, ite_false]
    cases k <;> first | exact ⟨rfl, rfl, live⟩ | simp [valid] at ok
  | unary k => cases k <;> exact ⟨rfl, rfl, live⟩
  | set cc =>
    have hz : z = .b := of_decide_eq_true ok
    subst z
    exact ⟨rfl, rfl, live⟩

inductive Action where
  | scalar (dst : GPR) (s : Scalar)
  | store (z : Size) (ea : Ea) (w : Store)
  | push (z : Size) (src : Operand)
  | pop (z : Size) (dst : GPR)
  | ret
  | jump (d : Val)

def Action.op : Action → X86.Op
  | .scalar d s => s.op d
  | .store z ea w => w.op z ea
  | .push z x => .push z x
  | .pop z d => .pop z (.reg d)
  | .ret => .ret
  | .jump d => .jmp (.rel d)

def Action.last : Action → Bool
  | .ret | .jump .. => true
  | _ => false

def Action.valid : Action → Bool
  | .scalar _ s => s.valid
  | .store z _ w => w.valid z
  | _ => true

def classifyOp (op : X86.Op) : Option Action :=
  match classify op with
  | some (.plain d s) => some (.scalar d s)
  | some .ret => some .ret
  | some (.jump d) => some (.jump d)
  | _ => match op with
    | .push z x => some (.push z x)
    | .pop z (.reg d false) => some (.pop z d)
    | .mov z (.mem ea) x => some (.store z ea (.mov x))
    | .bin k z (.mem ea) x => some (.store z ea (.binary k x))
    | .un k z (.mem ea) => some (.store z ea (.unary k))
    | .setcc cc (.mem ea) => some (.store .b ea (.set cc))
    | _ => none

abbrev Plan := List (Action × Nat)

def instructions (xs : Plan) : List Insn :=
  xs.map fun (a, n) => .user ⟨a.op, n⟩

def widths (xs : Plan) : List Nat :=
  xs.filterMap fun (a, _) => match a with
    | .store z .. | .push z _ => some z.bytes
    | _ => none

def checkPlan : Plan → Bool
  | [] => true
  | (a, _) :: xs => a.valid && !a.op.lockIllegal && a.last == xs.isEmpty && checkPlan xs

def plan (g : Graph) : Option Plan := do
  let xs ← g.mapM fun (_, op) => do
    let .user u := op | none
    return (← classifyOp u.op, u.len)
  guard (checkPlan xs && !(widths xs).isEmpty)
  return xs

def propose (pc : Nat) (body : Control.Body) := (lift (layout pc body)).bind plan

/-- PUSH reads the source with the old stack pointer, then writes below it. -/
def pushAddress (c : Cpu) (z : Size) : Val :=
  c.regs.get .rsp - BitVec.ofNat 64 z.bytes

def Action.span (a : Action) (n : Nat) (c : Cpu) : List Val :=
  match a with
  | .push z _ => Mem.span z (pushAddress c z)
  | .store z ea _ => Mem.span z (ea.addr c (c.rip + BitVec.ofNat 64 n))
  | _ => []

def Action.update (a : Action) (n : Nat) (c : Cpu) : Mem :=
  let next := c.rip + BitVec.ofNat 64 n
  match a with
  | .push z x => c.mem.writeSize z (pushAddress c z) (c.readOperand z next x)
  | .store z ea w => c.mem.writeSize z (ea.addr c next) (w.value z ea next c)
  | _ => c.mem

def Action.run (a : Action) (n : Nat) (c : Cpu) : Cpu := X86.step ⟨a.op, n⟩ c

def Action.Frame (a : Action) (n : Nat) (c b : Cpu) : Prop :=
  b.mem = a.update n c ∧ ∀ q, q ∉ a.span n c → b.mem.read q = c.mem.read q

theorem write_frame (m : Mem) (z : Size) (addr v q : Val) (outside : q ∉ Mem.span z addr) :
    (m.writeSize z addr v).read q = m.read q := by
  apply Transfer.frame 1 ⟨.fill, z, false, addr, 0, v⟩ m q
  simpa only [Transfer.writes, List.append_nil] using outside

theorem Action.frame (a : Action) (n : Nat) (c : Cpu) (live : c.stopped = false)
    (valid : a.valid = true) (legal : a.op.lockIllegal = false) :
    a.Frame n c (a.run n c) ∧ (a.last = false →
      (a.run n c).rip = c.rip + BitVec.ofNat 64 n ∧ (a.run n c).stopped = false) := by
  cases a with
  | scalar d s =>
    obtain ⟨same, rip, ok, _⟩ := scalar_frame d s n c live legal valid
    exact ⟨⟨same, fun _ _ => by rw [run, op, same]⟩, fun _ => ⟨rip, ok⟩⟩
  | store z ea w =>
    obtain ⟨same, rip, ok⟩ := w.step z ea n c live valid legal
    refine ⟨⟨same, ?_⟩, fun _ => ⟨rip, ok⟩⟩
    intro q outside
    rw [run, op, same]
    exact write_frame _ _ _ _ q outside
  | push z x =>
    simp only [op] at legal
    simp only [Frame, run, X86.step, live, legal, Bool.false_eq_true, ite_false, op]
    exact ⟨⟨rfl, write_frame c.mem z (pushAddress c z)
      (c.readOperand z (c.rip + BitVec.ofNat 64 n) x)⟩, fun _ => ⟨rfl, live⟩⟩
  | pop z d =>
    simp only [Frame, run, X86.step, live, Bool.false_eq_true, ite_false, op]
    exact ⟨⟨rfl, fun _ _ => rfl⟩, fun _ => ⟨rfl, live⟩⟩
  | ret =>
    have same := ((LinkedBlock.Action.exit).frame n c live legal).1
    exact ⟨⟨same, fun q _ => congrArg (fun m : Mem => m.read q) same⟩, by simp [last]⟩
  | jump d =>
    have same := ((LinkedBlock.Action.jump d).frame n c live legal).1
    exact ⟨⟨same, fun q _ => congrArg (fun m : Mem => m.read q) same⟩, by simp [last]⟩

def footprint : Plan → Cpu → List Val
  | [], _ => []
  | (a, n) :: xs, c => a.span n c ++ footprint xs (a.run n c)

/-- Count every access, including overlapping and same-value writes. -/
theorem footprint_length (xs : Plan) (c : Cpu) :
    (footprint xs c).length = (widths xs).sum := by
  induction xs generalizing c with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨x, n⟩ := head
    rw [footprint, List.length_append, ih]
    cases x <;> simp [Action.span, widths]

def graph (pc : Val) (xs : Plan) := chain pc (instructions xs)

def after : Plan → State → State
  | [], a => a
  | (x, n) :: xs, a => after xs (retire a (x.run n a.isa))

/-- Every prefix of the decoded plan has an execution, a frame and,
unless complete, a live successor at its next recorded boundary. -/
theorem prefix_run {xs : Plan} {g : Graph} (ok : checkPlan xs = true)
    (i : CpuId) (a : State) (live : xs ≠ [] → a.isa.stopped = false)
    (sub : ∀ x ∈ graph a.isa.rip xs, x ∈ g) (k : Nat) (le : k ≤ xs.length) :
    let b := after (xs.take k) a
    Path g i a (List.replicate k .tau) b ∧
    (∀ q, q ∉ footprint (xs.take k) a.isa → b.isa.mem.read q = a.isa.mem.read q) ∧
    (k < xs.length → b.isa.stopped = false ∧
      (graph a.isa.rip xs)[k]?.map Prod.fst = some b.isa.rip.toNat) := by
  induction k generalizing xs a with
  | zero =>
    refine ⟨.done _, fun _ _ => rfl, fun short => ⟨live (List.length_pos_iff.mp short), ?_⟩⟩
    cases xs <;> simp_all [graph, instructions, chain, after]
  | succ k ih =>
    obtain _ | ⟨⟨x, n⟩, xs⟩ := xs
    · simp at le
    simp only [checkPlan, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
    obtain ⟨⟨⟨valid, legal⟩, last⟩, tail⟩ := ok
    have alive := live (by simp)
    obtain ⟨frame, next⟩ := x.frame n _ alive valid legal
    let b := retire a (x.run n a.isa)
    have more (ne : xs ≠ []) : b.isa.rip = a.isa.rip + BitVec.ofNat 64 n ∧ b.isa.stopped = false :=
      next (last.trans (List.isEmpty_eq_false_iff.mpr ne))
    simp only [graph, instructions, List.map_cons, chain, List.forall_mem_cons] at sub
    have suffix : ∀ y ∈ graph b.isa.rip xs, y ∈ g := by
      by_cases ne : xs = []
      · simp [ne, graph, instructions, chain]
      rw [(more ne).1]
      exact sub.2
    obtain ⟨path, outside, boundary⟩ :=
      ih tail b (fun ne => (more ne).2) suffix (Nat.le_of_succ_le_succ le)
    refine ⟨.next (op := .user ⟨x.op, n⟩) sub.1 ⟨alive, by simp⟩ rfl path, fun q miss => ?_, ?_⟩
    · simp only [List.take_succ_cons, footprint, List.mem_append, not_or] at miss
      exact (outside q miss.2).trans (frame.2 q miss.1)
    · intro short
      have lt := Nat.lt_of_succ_lt_succ short
      obtain ⟨running, addr⟩ := boundary lt
      rw [(more (List.length_pos_iff.mp (Nat.zero_lt_of_lt lt))).1] at addr
      exact ⟨running, addr⟩

theorem execution {xs : Plan} {g : Graph} (ok : checkPlan xs = true)
    (i : CpuId) (a : State) (live : xs ≠ [] → a.isa.stopped = false)
    (sub : ∀ x ∈ graph a.isa.rip xs, x ∈ g) :
    ∃ b, Path g i a (List.replicate xs.length .tau) b ∧
      ∀ q, q ∉ footprint xs a.isa → b.isa.mem.read q = a.isa.mem.read q := by
  obtain ⟨path, frame, _⟩ := prefix_run ok i a live sub xs.length (Nat.le_refl _)
  rw [List.take_length] at path frame
  exact ⟨_, path, frame⟩

def contract (p : Platform) (g : Graph) : Contract (platform p) where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s t := t.memory = s.memory ∧ ∃ i x n, let a : State := (s.cpus i).arch
    (∀ j, j ≠ i → t.cpus j = s.cpus j) ∧
    (a.isa.rip.toNat, Insn.user ⟨Action.op x, n⟩) ∈ g ∧ x.Frame n a.isa (t.cpus i).arch.isa
  traceSafe _ := True

theorem checked {pc : Val} {xs : Plan} (ok : checkPlan xs = true)
    {addr : Nat} {op : Insn} (mem : (addr, op) ∈ graph pc xs) :
    ∃ x n, op = .user ⟨Action.op x, n⟩ ∧ x.valid = true ∧ x.op.lockIllegal = false := by
  induction xs generalizing pc with
  | nil => simp [graph, instructions, chain] at mem
  | cons head xs ih =>
    obtain ⟨x, n⟩ := head
    simp only [checkPlan, Bool.and_eq_true, Bool.not_eq_true'] at ok
    simp only [graph, instructions, List.map_cons, chain, List.mem_cons] at mem
    rcases mem with eq | tail
    · cases eq
      exact ⟨x, n, rfl, ok.1.1⟩
    · exact ih ok.2 tail

theorem verified {pc : Val} {xs : Plan} {code : List Slice}
    (ok : checkPlan xs = true) (lifted : lift code = some (graph pc xs))
    (p : Platform) (s : MachineState (platform p)) (bound : Bound code s.memory) :
    ContractSatisfied (machine p (fromBytes code)) s (contract p (graph pc xs)) := by
  have rule : LinkedCfg.Rule (machine p (fromBytes code)) (machine p (fromGraph (graph pc xs)))
      (fun u => Bound code u.memory) (contract p (graph pc xs)).guarantee := by
    intro u l t text step
    have liftedStep := (step_iff lifted text).mp step
    refine ⟨by dsimp; rw [text_preserved step]; exact text, ?_, liftedStep⟩
    obtain ⟨i, op, hit, live, _, rfl⟩ := liftedStep
    obtain ⟨x, n, rfl, valid, legal⟩ := checked ok hit
    refine ⟨rfl, i, x, n, fun j ne => by simp [replaceCpu, ne], hit, ?_⟩
    simp only [replaceCpu, ↓reduceIte]
    exact (x.frame n _ live.1 valid legal).1
  exact rule.verified bound trivial (fun _ _ => trivial) (fun _ _ _ => trivial)

structure Row where
  table : Nat
  symbol : Nat
  pc : Nat
  body : Control.Body
  stores : List Nat
  /-- Size of the enclosing function symbol. -/
  extent : Nat

/-- Bind a decoded instruction window to executable bytes. The window may
start anywhere in the text mapping. -/
def inspectWindow (f : File) (text : Mapping) (pc : Nat) (body : Control.Body)
    (accept : Graph → Bool) : Bool :=
  let n := body.flatten.length
  decide (text.base ≤ pc ∧ pc + n ≤ text.base + text.len) &&
    f.slice (text.off + (pc - text.base)) n == body.flatten &&
    (lift (layout pc body)).any accept

/-- Bind either kind of write plan to a decoded prefix of the named function.
The extent belongs to the symbol, even when the plan stops earlier. -/
private def inspectPrefix (f : File) (text : Mapping) (table symbol pc extent : Nat)
    (body : Control.Body) (accept : Graph → Bool) : Bool :=
  decide (body.flatten.length ≤ extent) && f.function table symbol pc extent &&
    inspectWindow f text pc body accept

def acceptRow (r : Row) (g : Graph) : Bool :=
  (plan g).any fun xs =>
    checkPlan xs && !(widths xs).isEmpty && widths xs == r.stores &&
      decide (g = graph (BitVec.ofNat 64 r.pc) xs)

/-- The byte and plan checks, independent of where the enclosing symbol starts. -/
def inspectBody (f : File) (text : Mapping) (r : Row) : Bool :=
  inspectWindow f text r.pc r.body (acceptRow r)

def inspect (f : File) (text : Mapping) (r : Row) : Bool :=
  inspectPrefix f text r.table r.symbol r.pc r.extent r.body (acceptRow r)

theorem body_sound {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspectBody f text r = true) :
    ∃ xs, checkPlan xs = true ∧ widths xs = r.stores ∧ widths xs ≠ [] ∧
      lift (layout r.pc r.body) = some (graph (BitVec.ofNat 64 r.pc) xs) ∧
      ∀ prior, Bound (layout r.pc r.body) (load img prior) := by
  simp only [inspectBody, inspectWindow, acceptRow, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Option.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨lo, hi⟩, bytes⟩, _, lifted, xs, _, ⟨⟨⟨ck, writes⟩, eq⟩, rfl⟩⟩ := ok
  exact ⟨xs, ck, eq, writes, lifted, fun prior => Control.bound_chunks
    ((fetch_slice valid mem (load_loaded (parse_check parsed) prior) lo hi).trans bytes)⟩

theorem inspect_sound {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspect f text r = true) :
    f.function r.table r.symbol r.pc r.extent = true ∧ r.body.flatten.length ≤ r.extent ∧
    ∃ xs, checkPlan xs = true ∧ widths xs = r.stores ∧ widths xs ≠ [] ∧
      lift (layout r.pc r.body) = some (graph (BitVec.ofNat 64 r.pc) xs) ∧
      ∀ prior, Bound (layout r.pc r.body) (load img prior) := by
  simp only [inspect, inspectPrefix, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨size, sym⟩, body⟩ := ok
  exact ⟨sym, size, body_sound parsed valid mem body⟩

def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  let code := layout r.pc r.body
  let pc := BitVec.ofNat 64 r.pc
  parse f.bytes false = some img ∧ f.function r.table r.symbol r.pc r.extent = true ∧
  r.body.flatten.length ≤ r.extent ∧
  ∃ xs, checkPlan xs = true ∧ widths xs = r.stores ∧ widths xs ≠ [] ∧ lift code = some (graph pc xs) ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before →
      ContractSatisfied (machine p (fromBytes code)) s (contract p (graph pc xs)) ∧
      ∀ i, let a : State := (s.cpus i).arch
        a.isa.rip = pc → a.isa.stopped = false →
        (footprint xs a.isa).length = r.stores.sum ∧
        ∃ t, Steps (machine p (fromBytes code)) s (List.replicate xs.length .tau) t ∧
          ∀ q, q ∉ footprint xs a.isa → (t.cpus i).arch.isa.mem.read q = a.isa.mem.read q

theorem replay {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspect f text r = true) :
    Receipt f img r := by
  obtain ⟨sym, size, xs, ck, eq, writes, lifted, textBound⟩ := inspect_sound parsed valid mem ok
  refine ⟨parsed, sym, size, xs, ck, eq, writes, lifted, ?_⟩
  intro before p s loaded
  have bound := loaded.symm ▸ textBound before
  refine ⟨verified ck lifted p s bound, ?_⟩
  intro i a rip live
  obtain ⟨b, path, outside⟩ := execution (g := graph (BitVec.ofNat 64 r.pc) xs)
    ck i a (fun _ => live) (by rw [rip]; exact fun _ h => h)
  obtain ⟨t, steps, last⟩ := path.steps lifted s bound rfl
  exact ⟨by rw [footprint_length, eq], t, steps, by rw [last]; exact outside⟩

/-! Execution to the first transfer of a linked range with data stores. For
the selected processor, every execution of at most the recorded number of
instructions is determined by the entry state. Nothing is claimed about
execution after the first transfer or under interference. -/

/-- Retirements of one processor, with fetches taken from the shared text. -/
def selected (p : Platform) (select : Select) (i : CpuId) : MachineSemantics (platform p) where
  step s l t := ∃ op,
    let c := s.cpus i
    let a : State := c.arch
    select s.memory a.isa.rip.toNat op ∧ ready op a ∧
    l = (effect op i a).1 ∧ t = replaceCpu s i { c with arch := (effect op i a).2 }

theorem selected_step {p : Platform} {select : Select} {i : CpuId}
    {s t : MachineState (platform p)} {l : Label} (h : (selected p select i).step s l t) :
    (machine p select).step s l t :=
  ⟨i, h⟩

/-- Node addresses increase, so an address names at most one instruction. -/
def ascending : Graph → Bool
  | x :: y :: rest => decide (x.1 < y.1) && ascending (y :: rest)
  | _ => true

theorem ascending_above {x : Nat × Insn} {g : Graph} (ok : ascending (x :: g) = true) :
    ∀ y ∈ g, x.1 < y.1 := by
  induction g generalizing x with
  | nil => simp
  | cons z g ih =>
    simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro y mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ok.1
    · exact Nat.lt_trans ok.1 (ih ok.2 y tail)

theorem ascending_unique {g : Graph} (ok : ascending g = true) {pc : Nat} {a b : Insn}
    (left : (pc, a) ∈ g) (right : (pc, b) ∈ g) : a = b := by
  induction g with
  | nil => simp at left
  | cons x g ih =>
    have above := ascending_above ok
    have tail : ascending g = true := by cases g <;> simp_all [ascending]
    simp only [List.mem_cons] at left right
    grind

/-- The first `k` recorded instructions determine every `k`-step execution. -/
def Forced (g : Graph) (i : CpuId) (xs : Plan) (a : State) (k : Nat) : Prop :=
  let b := after (xs.take k) a
  Path g i a (List.replicate k .tau) b ∧
  (∀ tr c, Path g i a tr c → tr.length = k → tr = List.replicate k .tau ∧ c = b) ∧
  (∀ q, q ∉ footprint (xs.take k) a.isa → b.isa.mem.read q = a.isa.mem.read q) ∧
  (k < xs.length → b.isa.stopped = false ∧
    (graph a.isa.rip xs)[k]?.map Prod.fst = some b.isa.rip.toNat)

theorem forced {xs : Plan} {g : Graph} (ok : checkPlan xs = true) (order : ascending g = true)
    (i : CpuId) (a : State) (live : xs ≠ [] → a.isa.stopped = false)
    (sub : ∀ x ∈ graph a.isa.rip xs, x ∈ g) (k : Nat) (le : k ≤ xs.length) :
    Forced g i xs a k := by
  obtain ⟨path, outside, boundary⟩ := prefix_run ok i a live sub k le
  refine ⟨path, fun tr c run len => ?_, outside, boundary⟩
  exact path_unique order run path (by simpa using len)
where
  path_unique {g : Graph} (sorted : ascending g = true) {a b c : State} {tr tr' : Trace}
      (left : Path g i a tr b) (right : Path g i a tr' c) (len : tr.length = tr'.length) :
      tr = tr' ∧ b = c := by
    induction left generalizing c tr' with
    | done => cases right <;> simp_all
    | next hit _ eq _ ih =>
      cases right with
      | done => simp at len
      | next found _ eq' rest =>
        obtain rfl := ascending_unique sorted hit found
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq.symm.trans eq')
        obtain ⟨rfl, rfl⟩ := ih rest (Nat.succ.inj len)
        exact ⟨rfl, rfl⟩

variable {p : Platform} {code : List Slice} {g : Graph}

private theorem replace_arch (s : MachineState (platform p)) (i : CpuId) (a b : State) :
    let u := replaceCpu s i { s.cpus i with arch := a }
    replaceCpu u i { u.cpus i with arch := b } = replaceCpu s i { s.cpus i with arch := b } := by
  simp only [replaceCpu, ↓reduceIte]
  congr
  funext j
  by_cases h : j = i <;> simp [h]

/-- Selected executions of the shared-text machine are graph paths. -/
theorem selected_path {p : Platform} {code : List Slice} {g : Graph} (ok : lift code = some g)
    {i : CpuId} {s t : MachineState (platform p)} {tr : Trace}
    (run : Steps (selected p (fromBytes code) i) s tr t) (bound : Bound code s.memory) :
    Path g i (s.cpus i).arch tr (t.cpus i).arch ∧
      t = replaceCpu s i { s.cpus i with arch := (t.cpus i).arch } := by
  induction run with
  | refl s => exact ⟨.done _, (replaceCpu_self s i).symm⟩
  | @step s u t l tr first _ ih =>
    obtain ⟨op, ⟨x, hx, pc, dec⟩, live, rfl, rfl⟩ := first
    obtain ⟨path, last⟩ := ih bound
    have hit := (lift_exact ok _ op).mpr ⟨x, hx, pc, by simpa [bound x hx] using dec⟩
    simp only [replaceCpu, ↓reduceIte] at path
    exact ⟨.next hit live rfl path, last.trans (replace_arch ..)⟩

theorem path_selected {p : Platform} {code : List Slice} {g : Graph} (ok : lift code = some g)
    {i : CpuId} {a z : State} {tr : Trace} (path : Path g i a tr z)
    (s : MachineState (platform p)) (bound : Bound code s.memory) (start : (s.cpus i).arch = a) :
    Steps (selected p (fromBytes code) i) s tr (replaceCpu s i { s.cpus i with arch := z }) := by
  induction path generalizing s with
  | done => rw [← start]; exact (replaceCpu_self s i).symm ▸ .refl s
  | @next a b z l tr op atPC live eq _ ih =>
    let u := replaceCpu s i { s.cpus i with arch := b }
    have tail := ih u bound (by simp [u, replaceCpu]; rfl)
    rw [show replaceCpu u i { u.cpus i with arch := z } = _ from replace_arch s i b z] at tail
    obtain ⟨x, hx, pc, dec⟩ := (lift_exact ok _ _).mp atPC
    refine .step ⟨op, ⟨x, hx, by rw [pc, start], by rw [bound x hx]; exact dec⟩, ?_⟩ tail
    simp [start, eq, u, live]

/-- The replayed graph keeps the recorded boundaries in increasing order. -/
def boundaries (r : Row) : Bool :=
  (lift (layout r.pc r.body)).any fun g =>
    ascending g && g.map Prod.fst == (layout r.pc r.body).map Slice.pc

/-- From a live entry, each `k` up to the recorded instruction count has one
`k`-step execution of the selected processor. -/
def Bounded (img : Image) (r : Row) : Prop :=
  let code := layout r.pc r.body
  ∃ xs : Plan, checkPlan xs = true ∧ widths xs = r.stores ∧ widths xs ≠ [] ∧
    lift code = some (graph (BitVec.ofNat 64 r.pc) xs) ∧ xs.length = code.length ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before →
      ContractSatisfied (machine p (fromBytes code)) s (contract p (graph (BitVec.ofNat 64 r.pc) xs)) ∧
      ∀ i, let a : State := (s.cpus i).arch
        a.isa.rip = BitVec.ofNat 64 r.pc → a.isa.stopped = false →
        ∀ k, k ≤ code.length →
          let b := after (xs.take k) a
          (∀ tr t, tr.length = k →
            (Steps (selected p (fromBytes code) i) s tr t ↔
              tr = List.replicate k .tau ∧ t = replaceCpu s i { s.cpus i with arch := b })) ∧
          (∀ q, q ∉ footprint (xs.take k) a.isa → b.isa.mem.read q = a.isa.mem.read q) ∧
          (k < code.length → b.isa.stopped = false ∧
            (code.map Slice.pc)[k]? = some b.isa.rip.toNat)

theorem boundedBody {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspectBody f text r = true)
    (order : boundaries r = true) : Bounded img r := by
  obtain ⟨xs, ck, eq, writes, lifted, textBound⟩ := body_sound parsed valid mem ok
  simp only [boundaries, lifted, Option.any_some, Bool.and_eq_true, beq_iff_eq] at order
  obtain ⟨sorted, addresses⟩ := order
  have count : xs.length = (layout r.pc r.body).length := by
    simpa [graph, instructions, chain_length] using congrArg List.length addresses
  refine ⟨xs, ck, eq, writes, lifted, count, ?_⟩
  intro before p s loaded
  have bound := loaded.symm ▸ textBound before
  refine ⟨verified ck lifted p s bound, ?_⟩
  intro i a rip live k le
  obtain ⟨path, only, outside, boundary⟩ :=
    forced (g := graph (BitVec.ofNat 64 r.pc) xs) ck sorted i a (fun _ => live)
      (by rw [show a.isa.rip = _ from rip]; exact fun _ h => h) k (count ▸ le)
  refine ⟨fun tr t len => ⟨fun run => ?_, ?_⟩, outside, fun short => ?_⟩
  · obtain ⟨walk, last⟩ := selected_path lifted run bound
    obtain ⟨trace, state⟩ := only _ _ walk len
    exact ⟨trace, state ▸ last⟩
  · rintro ⟨rfl, rfl⟩
    exact path_selected lifted path s bound rfl
  · obtain ⟨running, address⟩ := boundary (count ▸ short)
    rw [show a.isa.rip = _ from rip, ← List.getElem?_map, addresses] at address
    exact ⟨running, address⟩
where
  chain_length (pc : Val) (ops : List Insn) : (chain pc ops).length = ops.length := by
    induction ops generalizing pc <;> simp [chain, *]

theorem bounded {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspect f text r = true)
    (order : boundaries r = true) : Bounded img r :=
  boundedBody parsed valid mem (Bool.and_eq_true_iff.mp ok).2 order

/-- The symbol begins at entry. The plan begins at the saved return PC. -/
structure Continuation where
  entry : Nat
  site : Nat
  callBytes : List UInt8
  body : Row

namespace Continuation

def displacement (bs : List UInt8) : Option Val := do
  let .call d ← Solver.Certificate.LinkedFlow.decode bs | none
  return d

def check (f : File) (text : Mapping) (c : Continuation) : Bool :=
  let r := c.body
  let n := c.callBytes.length
  f.function r.table r.symbol c.entry r.extent &&
    decide (c.entry ≤ c.site ∧ c.site + n = r.pc ∧ r.pc + r.body.flatten.length ≤ c.entry + r.extent) &&
    decide (text.base ≤ c.site ∧ c.site + n ≤ text.base + text.len ∧
      r.pc < 2^64 ∧ r.pc + r.body.flatten.length ≤ 2^64) &&
    f.slice (text.off + (c.site - text.base)) n == c.callBytes &&
    ((displacement c.callBytes).any fun d =>
      canonical (BitVec.ofNat 64 r.pc) && canonical (BitVec.ofNat 64 r.pc + d)) &&
    inspectBody f text r && boundaries r

/-- CALL saves exactly the PC at which the bounded execution starts.
The two executions need not have the same data store or registers. -/
def Receipt (f : File) (img : Image) (c : Continuation) : Prop :=
  let r := c.body
  let pc := BitVec.ofNat 64 r.pc
  parse f.bytes false = some img ∧ f.function r.table r.symbol c.entry r.extent = true ∧
  (c.entry ≤ c.site ∧ c.site + c.callBytes.length = r.pc ∧
    r.pc + r.body.flatten.length ≤ c.entry + r.extent) ∧
  r.pc < 2^64 ∧ Bounded img r ∧ canonical pc = true ∧
  ∃ d, Binary.decode c.callBytes = some (.user ⟨.call (.rel d), c.callBytes.length⟩) ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before → ∀ i, let a : State := (s.cpus i).arch
        a.isa.rip.toNat = c.site → a.isa.stopped = false →
        ∃ t, (selected p (fromBytes [⟨c.site, c.callBytes⟩]) i).step s .tau t ∧
          (t.cpus i).arch.isa.rip = pc + d ∧ (t.cpus i).arch.isa.stopped = false ∧
          Solver.Certificate.LinkedFlow.saved (t.cpus i).arch.isa = pc

theorem replay {f : File} {img : Image} {text : Mapping} {c : Continuation}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : check f text c = true) :
    Receipt f img c := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨sym, extent⟩, ⟨lo, hi, fits, _⟩⟩, bytes⟩, d, disp, canon, target⟩, body⟩, order⟩ := ok
  have call : Solver.Certificate.LinkedFlow.decode c.callBytes = some (.call d) := by
    unfold displacement at disp
    cases h : Solver.Certificate.LinkedFlow.decode c.callBytes with
    | none => simp [h] at disp
    | some op => cases op <;> simp [h] at disp <;> rw [disp]
  have dec := (decodeAs_exact call).1
  refine ⟨parsed, sym, extent, fits, boundedBody parsed valid mem body order, canon, d, dec, ?_⟩
  intro before p s loaded i a rip live
  have fetchEq : fetch s.memory c.site c.callBytes.length = c.callBytes := by
    rw [loaded, fetch_slice valid mem (load_loaded (parse_check parsed) before) lo hi, bytes]
  let op : Insn := .user ⟨.call (.rel d), c.callBytes.length⟩
  let b := (effect op i a).2
  refine ⟨replaceCpu s i { s.cpus i with arch := b },
    ⟨op, ⟨⟨c.site, c.callBytes⟩, List.mem_cons_self .., rip.symm, ?_⟩,
      ⟨live, by simp [op]⟩, rfl, rfl⟩, ?_⟩
  · rw [fetchEq]
    exact dec
  · have next : a.isa.rip + BitVec.ofNat 64 c.callBytes.length = BitVec.ofNat 64 c.body.pc := by
      rw [← extent.2.1, ← rip, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [replaceCpu, ↓reduceIte]
    change b.isa.rip = _ ∧ b.isa.stopped = false ∧ Solver.Certificate.LinkedFlow.saved b.isa = _
    simp only [b, effect, op, retire, X86.step, live, next, target, ↓reduceIte]
    refine ⟨rfl, live, ?_⟩
    simp [Solver.Certificate.LinkedFlow.saved, Cpu.push, Cpu.setRip, Cpu.readMem, Cpu.writeMem,
      Cpu.setReg, Value.writeView, Solver.Machine.Arch.X86.readBack]

end Continuation

end Solver.EndToEnd.LinkedWrites

/-! Entry saves followed immediately by a stack reservation. Work backwards
from the final RSP. Each earlier PUSH adds one word above the range already
accounted for, while the reservation changes no memory. -/
namespace Solver.EndToEnd.LinkedAllocation
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 X86

def reserve (amount width : Nat) : Instr :=
  ⟨.bin .sub .q (.reg .rsp) (.imm (BitVec.ofNat 64 amount)), width⟩

theorem reserve_step (a : Cpu) (live : a.stopped = false) (amount width : Nat) :
    let b := X86.step (reserve amount width) a
    b.stopped = false ∧ b.rip = a.rip + BitVec.ofNat 64 width ∧
    b.regs.get .rsp = a.regs.get .rsp - BitVec.ofNat 64 amount ∧ b.mem = a.mem := by
  simp only [reserve, ↓reduceIte, X86.step, live,
    Bool.false_eq_true]
  refine ⟨live, rfl, ?_, rfl⟩
  simp [Cpu.setRip, Cpu.writeOperand, Cpu.setReg, Cpu.readOperand, Cpu.getReg,
    wellFormed2, Operand.isMem, Flags.subResult]

abbrev Saves := List (GPR × Nat)

def push (r : GPR) (width : Nat) : Instr := ⟨.push .q (.reg r), width⟩

def ops (xs : Saves) (amount width : Nat) : List Insn :=
  xs.map (fun x => .user (push x.1 x.2)) ++ [.user (reserve amount width)]

def depth (amount : Nat) (xs : Saves) := amount + 8 * xs.length

def saved (entry : Regs) (b : Cpu) (amount : Nat) : Saves → Prop
  | [] => True
  | (r, _) :: xs =>
    b.mem.readSize .q (b.regs.get .rsp + BitVec.ofNat 64 (depth amount xs)) = entry.get r ∧
    saved entry b amount xs

/-- Only offsets in [amount, limit) relative to the final RSP can change. -/
def frame (m : Mem) (b : Cpu) (amount limit : Nat) : Prop :=
  ∀ q, let off := (q - b.regs.get .rsp).toNat
    off < amount ∨ limit ≤ off → b.mem.read q = m.read q

theorem extend_frame {m : Mem} {b : Cpu} {amount limit : Nat} {p v : Val}
    (low : amount ≤ limit) (small : limit + 8 ≤ 2^64) (addr : p = b.regs.get .rsp + BitVec.ofNat 64 limit)
    (rest : frame (m.writeSize .q p v) b amount limit) :
    b.mem.readSize .q p = v ∧ frame m b amount (limit + 8) := by
  have offset (j : Nat) (hj : j < 8) :
      (p + BitVec.ofNat 64 j - b.regs.get .rsp).toNat = limit + j := by
    rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [← Solver.Machine.Arch.X86.readBack m p v]
    apply Mem.readN_congr
    intro j hj
    apply rest
    exact .inr (by rw [offset j hj]; omega)
  intro q off miss
  unfold off at miss
  rw [rest q (by omega)]
  let plan : Transfer.Plan := ⟨.fill, .q, false, p, 0, v⟩
  apply Transfer.frame 1 plan m
  simp only [Transfer.writes, List.append_nil, plan, Mem.span]
  intro hit
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hit
  have hj8 : j < 8 := List.mem_range.mp hj
  rw [offset j hj8] at miss
  omega

def Outcome (regs : Regs) (entry : Cpu) (b : Cpu) (xs : Saves) (amount width : Nat) : Prop :=
  b.stopped = false ∧ b.rip = entry.rip + BitVec.ofNat 64 ((xs.map Prod.snd).sum + width) ∧
  b.regs.get .rsp = entry.regs.get .rsp - BitVec.ofNat 64 (depth amount xs) ∧
  saved regs b amount xs ∧ frame entry.mem b amount (depth amount xs)

theorem execution {g : Graph} (i : CpuId) (a : State) (xs : Saves) (amount width : Nat)
    (small : depth amount xs ≤ 2^64) (valid : ∀ x ∈ xs, GPR.rsp ≠ x.1)
    (regs : Regs) (agree : ∀ x ∈ xs, a.isa.regs.get x.1 = regs.get x.1)
    (live : a.isa.stopped = false)
    (sub : ∀ x ∈ chain a.isa.rip (ops xs amount width), x ∈ g) :
    ∃ b, Path g i a (List.replicate (xs.length + 1) .tau) b ∧
      Outcome regs a.isa b.isa xs amount width := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨alive, rip, sp, mem⟩ := reserve_step _ live amount width
    refine ⟨retire a (X86.step (reserve amount width) a.isa),
      .next (op := .user (reserve amount width)) (sub _ (List.mem_cons_self ..))
        ⟨live, by simp⟩ rfl (.done _), alive, ?_, ?_, trivial, ?_⟩
    · simpa [retire] using rip
    · simpa [retire, depth] using sp
    · exact fun q _ => congrArg (fun m : Mem => m.read q) mem
  | cons head xs ih =>
    obtain ⟨r, n⟩ := head
    let c := retire a (X86.step (push r n) a.isa)
    let p := a.isa.regs.get .rsp - 8
    have step : c.isa = (a.isa.push .q (a.isa.regs.get r)).setRip
        (a.isa.rip + BitVec.ofNat 64 n) := by
      change X86.step (push r n) a.isa = _
      simp only [push, X86.step, live, Bool.false_eq_true, Op.lockIllegal,
        Cpu.readOperand, Cpu.getReg, Value.trunc_q, ↓reduceIte]
      rfl
    have pc : c.isa.rip = a.isa.rip + BitVec.ofNat 64 n := by rw [step]; rfl
    have sp : c.isa.regs.get .rsp = p := by
      rw [step]; simp [Cpu.setRip, Cpu.push, Cpu.setReg, Cpu.writeMem, p]
    have size : depth amount ((r, n) :: xs) = depth amount xs + 8 := by
      simp [depth, Nat.mul_add, Nat.add_assoc]
    rw [size] at small
    obtain ⟨b, path, alive, rip, rsp, slots, keep⟩ := ih c (by omega)
      (fun x h => valid x (by simp [h])) (by
        intro x h
        have ne := valid x (by simp [h])
        rw [step, ← agree x (by simp [h])]
        simp [Cpu.setRip, Cpu.push, Cpu.setReg, Cpu.writeMem, Regs.get_set_ne _ _ _ _ ne])
      (by rw [step]; exact live) (by
        rw [pc]
        exact fun x h => sub x (List.mem_cons_of_mem _ h))
    rw [sp] at rsp
    have addr : p = b.isa.regs.get .rsp + BitVec.ofNat 64 (depth amount xs) := by
      rw [rsp, BitVec.sub_add_cancel]
    rw [step] at keep
    obtain ⟨word, outside⟩ := extend_frame (p := p) (m := a.isa.mem)
      (v := a.isa.regs.get r) (Nat.le_add_right ..) small addr keep
    rw [List.length_cons, List.replicate_succ]
    refine ⟨b, .next (op := .user (push r n)) (sub _ (List.mem_cons_self ..))
      ⟨live, by simp⟩ rfl path, alive, ?_, ?_, ?_, size.symm ▸ outside⟩
    · simp only [rip, pc, List.map_cons, List.sum_cons, Nat.add_assoc, BitVec.ofNat_add,
        BitVec.add_assoc]
    · rw [size, Nat.add_comm, BitVec.ofNat_add, rsp, ← BitVec.sub_sub]; rfl
    · rw [saved, ← addr]
      exact ⟨word.trans (agree (r, n) (List.mem_cons_self ..)), slots⟩

/-- The symbol may continue after the allocation. The proof covers exactly
the proposed entry bytes, including the final instruction. -/
structure Row where
  table : Nat
  symbol : Nat
  pc : Nat
  extent : Nat
  body : Control.Body
  landing : Bool
  saves : Saves
  amount : Nat
  width : Nat

def Row.graph (r : Row) : Graph :=
  chain (BitVec.ofNat 64 r.pc)
    ((if r.landing then [.user ⟨.endbr64, 4⟩] else []) ++ ops r.saves r.amount r.width)

def Row.valid (r : Row) : Prop :=
  r.saves ≠ [] ∧ (∀ x ∈ r.saves, GPR.rsp ≠ x.1) ∧
  0 < r.amount ∧ r.amount < 2^31 ∧ depth r.amount r.saves < 2^64

instance (r : Row) : Decidable r.valid := by unfold Row.valid; infer_instance

def Row.result (r : Row) (a b : Cpu) : Prop :=
  Outcome a.regs (a.setRip (a.rip + (if r.landing then 4 else 0))) b r.saves r.amount r.width

theorem entry {r : Row} (ok : r.valid) (i : CpuId) (a : State)
    (pc : a.isa.rip = BitVec.ofNat 64 r.pc) (live : a.isa.stopped = false) :
    ∃ b, Path r.graph i a (List.replicate (r.saves.length + 1 + r.landing.toNat) .tau) b ∧
      r.result a.isa b.isa := by
  obtain ⟨_, valid, _, _, small⟩ := ok
  cases h : r.landing with
  | false =>
    obtain ⟨b, path, post⟩ := execution (g := r.graph) i a r.saves r.amount r.width
      (Nat.le_of_lt small) valid a.isa.regs (fun _ _ => rfl) live (by
        simp only [Row.graph, h, Bool.false_eq_true, ↓reduceIte, List.nil_append, pc]
        exact fun _ hit => hit)
    refine ⟨b, path, ?_⟩
    simpa [Row.result, h, Outcome, Cpu.setRip] using post
  | true =>
    let c := retire a (X86.step ⟨.endbr64, 4⟩ a.isa)
    have next : c.isa = a.isa.setRip (a.isa.rip + 4) := by
      change X86.step ⟨.endbr64, 4⟩ a.isa = _
      simp only [X86.step, live, Bool.false_eq_true, ↓reduceIte]
      rfl
    obtain ⟨b, path, post⟩ := execution (g := r.graph) i c r.saves r.amount r.width
      (Nat.le_of_lt small) valid a.isa.regs (by rw [next]; exact fun _ _ => rfl)
      (by rw [next]; exact live) (by
        rw [next]
        simp only [Row.graph, h, ↓reduceIte, List.cons_append, List.nil_append, chain, Cpu.setRip, pc]
        exact fun _ hit => List.mem_cons_of_mem _ hit)
    rw [next] at post
    rw [show Bool.toNat true = 1 from rfl, List.replicate_succ]
    refine ⟨b, .next (op := .user ⟨.endbr64, 4⟩) ?_ ⟨live, by simp⟩ rfl path, ?_⟩
    · rw [Row.graph, h, pc]; exact List.mem_cons_self ..
    · simpa only [Row.result, h, ↓reduceIte] using post

def inspect (f : File) (text : Mapping) (r : Row) : Bool :=
  LinkedWrites.inspectPrefix f text r.table r.symbol r.pc r.extent r.body fun g =>
    decide (r.valid ∧ g = r.graph)

def contract (p : Platform) : Contract (platform p) where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s t := t.memory = s.memory ∧ ∃ i,
    (∀ j, j ≠ i → t.cpus j = s.cpus j) ∧
    Solver.Certificate.LinkedFlow.frame true (s.cpus i).arch.isa (t.cpus i).arch.isa
  traceSafe _ := True

/-- Every reachable step writes at most the quadword below the old RSP.
The stronger endpoint result below also identifies its entry value. -/
theorem verified {r : Row} {code : List Slice} (lifted : lift code = some r.graph)
    (p : Platform) (s : MachineState (platform p)) (bound : Bound code s.memory) :
    ContractSatisfied (machine p (fromBytes code)) s (contract p) := by
  apply Solver.Binary.verified lifted bound
  refine Solver.Binary.checked_execution trivial (fun _ _ => trivial) (fun _ => trivial) ?_
  rintro u l t _ ⟨i, op, hit, live, _, rfl⟩
  refine ⟨trivial, rfl, i, fun j ne => by simp [replaceCpu, ne], ?_⟩
  simp only [replaceCpu, ↓reduceIte]
  have member {pc : Val} {addr : Nat} {ys : List Insn} (h : (addr, op) ∈ chain pc ys) :
      op ∈ ys := by
    induction ys generalizing pc with
    | nil => simp [chain] at h
    | cons y ys ih =>
      rw [chain, List.mem_cons] at h
      exact List.mem_cons.mpr (h.imp (fun eq => congrArg Prod.snd eq) (fun h => ih h))
  have instr := member hit
  simp only [ops, List.mem_append, List.mem_map, List.mem_singleton] at instr
  have alive := live.1
  rcases instr with landing | (⟨⟨d, n⟩, _, rfl⟩ | rfl)
  · split at landing
    · obtain rfl := List.mem_singleton.mp landing
      left
      simp only [effect, retire, X86.step, alive, Bool.false_eq_true, ↓reduceIte]
      rfl
    · contradiction
  · refine .inr ⟨rfl, (u.cpus i).arch.isa.regs.get d, ?_⟩
    simp only [effect, retire, push, X86.step, alive, Bool.false_eq_true, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Value.trunc_q, ↓reduceIte]
    rfl
  · exact .inl (reserve_step _ alive r.amount r.width).2.2.2

def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  let code := layout r.pc r.body
  parse f.bytes false = some img ∧ f.function r.table r.symbol r.pc r.extent = true ∧
  r.body.flatten.length ≤ r.extent ∧ r.valid ∧ lift code = some r.graph ∧
  ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
    s.memory = load img before →
    ContractSatisfied (machine p (fromBytes code)) s (contract p) ∧
    ∀ i, let a : State := (s.cpus i).arch
      a.isa.rip = BitVec.ofNat 64 r.pc → a.isa.stopped = false →
      ∃ t, Steps (machine p (fromBytes code)) s
        (List.replicate (r.saves.length + 1 + r.landing.toNat) .tau) t ∧
        r.result a.isa (t.cpus i).arch.isa

theorem batch {f : File} {img : Image} {text : Mapping} {rows : List Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : rows.all (inspect f text) = true) :
    ∀ r ∈ rows, Receipt f img r := by
  intro r hr
  have h := List.all_eq_true.mp ok r hr
  simp only [inspect, LinkedWrites.inspectPrefix, LinkedWrites.inspectWindow, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Option.any_eq_true] at h
  obtain ⟨⟨size, sym⟩, ⟨⟨lo, hi⟩, bytes⟩, _, lifted, good, rfl⟩ := h
  refine ⟨parsed, sym, size, good, lifted, ?_⟩
  intro before p s loaded
  have bound : Bound (layout r.pc r.body) s.memory := by
    rw [loaded]
    exact Control.bound_chunks ((fetch_slice valid mem
      (load_loaded (parse_check parsed) before) lo hi).trans bytes)
  refine ⟨verified lifted p s bound, ?_⟩
  intro i a rip live
  obtain ⟨b, path, post⟩ := entry good i a rip live
  obtain ⟨t, steps, last⟩ := path.steps lifted s bound rfl
  exact ⟨t, steps, by rw [last]; exact post⟩

end Solver.EndToEnd.LinkedAllocation
