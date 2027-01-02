import Solver.Certificate.LinkedImage
import Solver.Llvm.Effect
import EnvSpec.Asm

/-! A constant accumulator at a near return or system entry, or a
fixed direct transfer with an intact stack. The control
state supplies instruction lengths only. Each transition fetches at the
architectural RIP and executes the shared long-mode instruction effect. -/
namespace Solver.Certificate.LinkedValue
open Solver.Core Solver.Machine.Image Solver.Machine.Arch.X86 _root_.X86
open Solver.Binary (Insn)

inductive Setup where
  | literal (wide : Bool) (v : Val)
  | zero (wide : Bool)
  | move (d : GPR) (z : Size) (x : Operand)
  | extend (d : GPR) (k : MovxKind) (z small : Size) (x : Operand)
  | address (d : GPR) (z : Size) (ea : Ea)
  | xor (d : GPR) (z : Size) (x : Operand)
  | landing

def width (wide : Bool) : Size := if wide then .q else .d

def Setup.op : Setup → X86.Op
  | .literal w v => .mov (width w) (.reg .rax) (.imm v)
  | .zero w => .bin .xor (width w) (.reg .rax) (.reg .rax)
  | .move d z x => .mov z (.reg d) x
  | .extend d k z small x => .movx k z small d x
  | .address d z ea => .lea z d ea
  | .xor d z x => .bin .xor z (.reg d) x
  | .landing => .endbr64

def Setup.valid : Setup → Bool
  | .move d .. | .extend d .. | .address d .. | .xor d .. => decide (d ≠ .rsp ∧ d ≠ .rax)
  | _ => true

def Setup.update (v : Option Val) : Setup → Option Val
  | .literal w x => some (Value.trunc (width w) x)
  | .zero _ => some 0
  | _ => v

def classify : X86.Op → Option Setup
  | .mov .q (.reg .rax false) (.imm x) => some (.literal true x)
  | .mov .d (.reg .rax false) (.imm x) => some (.literal false x)
  | .bin .xor .q (.reg .rax false) (.reg .rax false) => some (.zero true)
  | .bin .xor .d (.reg .rax false) (.reg .rax false) => some (.zero false)
  | .mov z (.reg d false) x => some (.move d z x)
  | .movx k z small d x => some (.extend d k z small x)
  | .lea z d ea => some (.address d z ea)
  | .bin .xor z (.reg d false) x => some (.xor d z x)
  | .endbr64 => some .landing
  | _ => none

def known (c : Cpu) (v : Option Val) : Prop := ∀ x, v = some x → c.regs.get .rax = x

set_option maxHeartbeats 1200000 in
theorem setup_frame (a : Cpu) (n : Nat) (i : Setup) (v : Option Val)
    (live : a.stopped = false) (val : known a v)
    (legal : i.op.lockIllegal = false) (ok : i.valid = true) :
    let b := X86.step ⟨i.op, n⟩ a
    b.mem = a.mem ∧ b.regs.get .rsp = a.regs.get .rsp ∧ b.stopped = false ∧
      b.rip = a.rip + BitVec.ofNat 64 n ∧ known b (i.update v) := by
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
  cases i with
  | literal w x | zero w =>
    cases w <;> refine ⟨rfl, rfl, live, rfl, ?_⟩ <;> simp [Setup.op, Setup.update, known, width, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.undefBit, Cpu.setFlags,
      Value.writeView, Value.trunc, BitVec.and_assoc]
  | landing => exact ⟨rfl, rfl, live, rfl, val⟩
  | _ =>
    simp only [Setup.valid, decide_eq_true_eq] at ok
    refine ⟨rfl, Regs.get_set_ne _ _ _ _ ok.1, live, rfl, fun x h => ?_⟩
    exact (Regs.get_set_ne _ _ _ _ ok.2).trans (val x h)

inductive Result where
  | enter (number resume : Nat)
  | ret (value : Nat)
  | tail (destination : Nat)
  deriving DecidableEq, Repr

abbrev Chunks := List (List UInt8)

def jump : Insn → Option (Val × Nat)
  | .user ⟨.jmp (.rel k), n⟩ => some (k, n)
  | _ => none

def check (pc : Nat) (v : Option Val) : Chunks → Option Result
  | [] => none
  | bs :: rest => do
    guard (pc + bs.length < 2^64)
    let op ← Solver.Binary.decode bs
    if rest.isEmpty then
      if let some (k, n) := jump op then
        let dst := BitVec.ofNat 64 pc + BitVec.ofNat 64 n + k
        guard (canonical dst)
        return .tail dst.toNat
      let x ← v
      if op = .trap then return .enter x.toNat (pc + 2)
      guard (op = .user ⟨.ret, 1⟩)
      return .ret x.toNat
    let .user u := op | none
    let i ← classify u.op
    guard (u = ⟨i.op, bs.length⟩ ∧ i.op.lockIllegal = false ∧ i.valid = true)
    check (pc + bs.length) (i.update v) rest

def port : Platform := { platform LinkedLeaf.platform with ControlState := List Nat }
abbrev System := MachineState port

def arch (s : System) : State := (s.cpus 0).arch
def widths (s : System) : List Nat := (s.cpus 0).control

def put (s : System) (a : State) (ns : List Nat) : System :=
  { s with cpus := fun j => if j = 0 then { s.cpus 0 with arch := a, control := ns }
                           else s.cpus j }

def issue (s : System) : Option (Label × System) := do
  let n :: ns := widths s | none
  let a := arch s
  guard (!a.isa.stopped)
  let op ← Solver.Binary.decode (fetch s.memory a.isa.rip.toNat n)
  guard (op ≠ .trap ∨ (a.read .efer)[0] = true)
  let (l, b) := Solver.Binary.effect op 0 a
  return (l, put s b ns)

def machine : MachineSemantics port := ⟨fun s l t => issue s = some (l,t)⟩

theorem issue_of_fetch {s : System} {n ns} {bs : List UInt8} {op : Insn}
    (lens : widths s = n :: ns) (live : (arch s).isa.stopped = false)
    (code : fetch s.memory (arch s).isa.rip.toNat n = bs)
    (dec : Solver.Binary.decode bs = some op)
    (ready : op ≠ .trap ∨ ((arch s).read .efer)[0] = true) :
    issue s = some ((Solver.Binary.effect op 0 (arch s)).1,
      put s (Solver.Binary.effect op 0 (arch s)).2 ns) := by
  simp [issue, lens, live, code, dec, ready, guard]

theorem unique {s t : System} (edge : issue s = some (.tau, t)) :
    ∀ l z, machine.step s l z → l = .tau ∧ z = t := by
  intro l z other
  exact Prod.mk.inj (Option.some.inj (other.symm.trans edge))

def Result.label : Result → Label
  | .enter n _ => .vis (.syscallEnter 0 n)
  | .ret _ | .tail _ => .tau

/-- Map integer and pointer parameters to the six integer argument
registers and subsequent eight-byte stack slots, skipping the return PC. -/
def argument (a : X86.Cpu) (i : Nat) : Nat :=
  match ([.rdi, .rsi, .rdx, .rcx, .r8, .r9] : List X86.GPR)[i]? with
  | some reg => (a.regs.get reg).toNat
  | none => (a.readMem .q (a.regs.get .rsp + BitVec.ofNat 64 (8 * (i - 5)))).toNat

def target (a : State) : Val := a.isa.readMem .q (a.isa.regs.get .rsp)

def Result.enabled (r : Result) (a : State) : Prop :=
  match r with
  | .enter .. => (a.read .efer)[0] = true
  | .ret .. => canonical (target a) = true
  | .tail _ => True

def Result.post (r : Result) (a b : State) : Prop :=
  match r with
  | .enter n resume => b.mode = .kernel ∧ b.isa.rip = a.read .lstar ∧
      (b.isa.regs.get .rcx).toNat = resume ∧ (b.isa.regs.get .rax).toNat = n ∧
      b.isa.regs.get .rsp = a.isa.regs.get .rsp
  | .tail dst => b.isa.rip.toNat = dst ∧ b.isa.regs.get .rsp = a.isa.regs.get .rsp
  | .ret v => b.isa.rip = target a ∧ b.isa.regs.get .rsp = a.isa.regs.get .rsp + 8 ∧
      (b.isa.regs.get .rax).toNat = v

def same (s t : System) : Prop :=
  t.memory = s.memory ∧ (arch t).isa.mem = (arch s).isa.mem

inductive Run : System → Trace → System → Prop
  | done {s} : widths s = [] → Run s [] s
  | next {s t z l tr} : issue s = some (l, t) → same s t → Run t tr z → Run s (l :: tr) z

theorem Run.steps {s z tr} (h : Run s tr z) : Steps machine s tr z := by
  induction h with
  | done => exact .refl _
  | next edge _ _ ih => exact .step edge ih

theorem Run.prefix_run {s z tr} (h : Run s tr z) {t ts} (path : Steps machine s ts t) :
    same s t ∧ ∃ rest, tr = ts ++ rest ∧ Run t rest z := by
  induction path generalizing tr with
  | refl => exact ⟨⟨rfl, rfl⟩, tr, rfl, h⟩
  | step edge _ ih =>
    change issue _ = some (_, _) at edge
    cases h with
    | done last => simp [issue, last] at edge
    | next moved frame tail =>
      cases Option.some.inj (moved.symm.trans edge)
      obtain ⟨mem, rest, rfl, next⟩ := ih tail
      exact ⟨⟨mem.1.trans frame.1, mem.2.trans frame.2⟩, rest, rfl, next⟩

theorem Run.terminal {s z tr} (run : Run s tr z) : widths z = [] := by
  induction run with
  | done last => exact last
  | next _ _ _ ih => exact ih

def contract (s : System) (tr : Trace) (r : Result) : Contract port where
  pre t := (arch t).isa.stopped = false ∧ r.enabled (arch t)
  post t := same s t ∧ ((widths t = [] ∧ r.post (arch s) (arch t)) ∨
    ∃ l u, issue t = some (l,u))
  rely _ _ := True
  guarantee := same
  traceSafe ts := ∃ rest, tr = ts ++ rest

theorem Run.satisfies {s z tr} {r : Result} (h : Run s tr z)
    (live : (arch s).isa.stopped = false) (can : r.enabled (arch s))
    (post : r.post (arch s) (arch z)) : ContractSatisfied machine s (contract s tr r) := by
  refine ⟨⟨live, can⟩, ?_, ?_, ?_⟩
  · rintro t l u ⟨_, path⟩ edge
    obtain ⟨_, _, tail⟩ := (h.prefix_run path).2
    exact (tail.prefix_run (Steps.single edge)).1
  · rintro t ⟨_, path⟩
    obtain ⟨mem, _, _, tail⟩ := h.prefix_run path
    refine ⟨mem, ?_⟩
    cases tail with
    | done last => exact .inl ⟨last, post⟩
    | next edge _ _ => exact .inr ⟨_, _, edge⟩
  · intro ts t path
    obtain ⟨_, rest, eq, _⟩ := h.prefix_run path
    exact ⟨rest, eq⟩

def Covers (read : Nat → Nat → Option (List UInt8)) (pc : Nat) : Chunks → Prop
  | [] => True
  | bs :: rest => read pc bs.length = some bs ∧ Covers read (pc + bs.length) rest

def bytes (s : System) (pc n : Nat) := some (fetch s.memory pc n)

theorem covers_fetch {s : System} {pc : Nat} {xs : Chunks}
    (h : fetch s.memory pc xs.flatten.length = xs.flatten) : Covers (bytes s) pc xs := by
  induction xs generalizing pc with
  | nil => trivial
  | cons bs xs ih =>
    rw [List.flatten_cons, List.length_append] at h
    have split := List.take_append_drop bs.length (fetch s.memory pc (bs.length + xs.flatten.length))
    rw [fetch_take _ _ _ _ (Nat.le_add_right ..), fetch_drop, Nat.add_sub_cancel_left, h] at split
    obtain ⟨front, back⟩ := List.append_inj split (fetch_length ..)
    exact ⟨congrArg some front, ih back⟩

def trace (xs : Chunks) (r : Result) : Trace :=
  List.replicate (xs.length - 1) .tau ++ [r.label]

private theorem trap_bytes {bs : List UInt8} (dec : Solver.Binary.decode bs = some .trap) :
    bs = [0x0f, 0x05] := by
  unfold Solver.Binary.decode at dec
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at dec
  obtain ⟨_, _, dec⟩ := dec
  split at dec
  · next h => exact eq_of_beq h
  simp [Option.bind_eq_some_iff, pure] at dec

theorem execute {pc : Nat} {v : Option Val} {xs : Chunks} {s : System} {r : Result}
    (ok : check pc v xs = some r) (bound : Covers (bytes s) pc xs)
    (lens : widths s = xs.map List.length)
    (live : (arch s).isa.stopped = false) (can : r.enabled (arch s))
    (rip : (arch s).isa.rip.toNat = pc) (val : known (arch s).isa v) :
    ∃ z, Run s (trace xs r) z ∧ r.post (arch s) (arch z) := by
  induction xs generalizing pc s v with
  | nil => simp [check] at ok
  | cons bs rest ih =>
    obtain ⟨code, more⟩ := bound
    have fetched := Option.some.inj code
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at ok
    obtain ⟨_, fits, op, dec, ok⟩ := ok
    have fit : pc + bs.length < 2^64 := by split at fits <;> first | assumption | contradiction
    have edge : (op ≠ .trap ∨ ((arch s).read .efer)[0] = true) →
        issue s = some ((Solver.Binary.effect op 0 (arch s)).1,
          put s (Solver.Binary.effect op 0 (arch s)).2 (rest.map List.length)) := by
      intro ready
      exact issue_of_fetch lens live (by rw [rip]; exact fetched) dec ready
    cases rest with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at ok
      split at ok
      · next k n hj =>
        unfold jump at hj
        split at hj <;> try contradiction
        cases hj
        simp only [Option.bind_eq_some_iff, pure] at ok
        obtain ⟨_, h, eq⟩ := ok
        split at h <;> try contradiction
        next canon =>
          cases eq
          rw [← rip, BitVec.ofNat_toNat, BitVec.setWidth_eq] at canon
          have issued := edge (.inl (by simp))
          simp only [Solver.Binary.effect, X86.step, live, Cpu.setRipChecked, canon, ↓reduceIte] at issued
          refine ⟨_, .next issued ⟨rfl, ?_⟩ (.done ?_), ?_⟩
          · simp [arch, put]; rfl
          · simp [widths, put]
          · rw [← rip, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            simp [Result.post, arch, put, retire]
      simp only [Option.bind_eq_some_iff] at ok
      obtain ⟨x, hx, ok⟩ := ok
      have value := val x hx
      split at ok
      · next trap =>
        subst op
        cases ok
        have two : bs.length = 2 := by rw [trap_bytes dec]; rfl
        have enters := edge (.inr can)
        simp only [Solver.Binary.effect, value] at enters
        refine ⟨_, .next enters ⟨rfl, ?_⟩ (.done ?_), ?_⟩
        · simp [arch, put]; rfl
        · simp [widths, put]
        · rw [List.map_nil, show arch (put s (syscall (arch s)) []) = syscall (arch s) by simp [arch, put]]
          unfold Result.post
          have frame := Solver.Isa.Syscall.entry_frame (arch s)
          obtain ⟨mode, dest, _, _, rcx, _, _, _, _, _, keep⟩ := frame
          refine ⟨mode, dest, ?_, ?_, keep .rsp (by decide) (by decide)⟩
          · rw [rcx, BitVec.toNat_add, rip, show (2 : Val).toNat = 2 by decide, Nat.mod_eq_of_lt (by omega)]
          · rw [keep .rax (by decide) (by decide), value]
      · simp only [Option.bind_eq_some_iff, pure] at ok
        obtain ⟨_, h, eq⟩ := ok
        split at h <;> try contradiction
        next ret =>
          subst op
          cases eq
          have canon : canonical (target (arch s)) = true := can
          unfold target at canon
          unfold arch at live canon value
          refine ⟨_, .next (edge (.inl (by decide))) ⟨rfl, ?_⟩ (.done ?_), ?_⟩
          · simp [arch, put, Solver.Binary.effect, X86.step, live, canon]; rfl
          · simp [widths, put]
          · simp [Result.post, arch, put, Solver.Binary.effect, X86.step, live, canon,
              retire, Cpu.setReg, Value.writeView, value, target]
    | cons b tail =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at ok
      cases op with
      | trap => contradiction
      | user u =>
        simp only [Option.bind_eq_some_iff] at ok
        obtain ⟨i, _, _, good, next⟩ := ok
        split at good <;> try contradiction
        next h =>
          obtain ⟨rfl, legal, valid⟩ := h
          let a := arch s
          let c := X86.step ⟨i.op, bs.length⟩ a.isa
          let t := put s (retire a c) ((b :: tail).map List.length)
          have after : arch t = retire a c := by simp [t, arch, put]
          obtain ⟨mem, sp, alive, pc', val'⟩ := setup_frame a.isa bs.length i v live val legal valid
          have nextPC : (arch t).isa.rip.toNat = pc + bs.length := by
            rw [after]
            change c.rip.toNat = _
            rw [pc', BitVec.toNat_add, rip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bs.length < 2^64 by omega),
              Nat.mod_eq_of_lt fit]
          change c.mem = a.isa.mem at mem
          change c.regs.get .rsp = a.isa.regs.get .rsp at sp
          have enabled : r.enabled (arch t) := by
            rw [after]
            cases r <;> simp only [Result.enabled, target, Cpu.readMem, retire, sp, mem, a] at can ⊢
            all_goals exact can
          obtain ⟨z, run, post⟩ := ih next more (s := t) (by simp [t, widths, put])
            (after.symm ▸ alive) enabled nextPC (after.symm ▸ val')
          refine ⟨z, ?_, ?_⟩
          · rw [trace, List.length_cons, Nat.add_sub_cancel, List.length_cons,
              List.replicate_succ, List.cons_append]
            exact .next (edge (.inl (by simp))) ⟨rfl, after.symm ▸ mem⟩ run
          · rw [after] at post
            cases r <;> simp only [Result.post, target, Cpu.readMem, retire, sp, mem, a] at post ⊢
            all_goals exact post

open Solver.Machine.Relocation

theorem loaded {pc : Nat} {l : LinkedImage.Layout} {xs : Chunks} (s : System)
    (values : Nat → Val) (valid : LinkedImage.valid l (fun _ => 0) = true)
    (span : Covers (LinkedImage.project l) pc xs) :
    Covers (bytes { s with memory := load (patch l.img (l.fixes values)) s.memory }) pc xs := by
  rw [LinkedImage.valid_values l _ values] at valid
  obtain ⟨layout, clear⟩ := Bool.and_eq_true_iff.mp valid
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp layout).1).1
  have sealed := (load_loaded (patch_check ok (l.fixes values)) s.memory).sealed (LinkedLeaf.text l.img)
  have before : Sealed l.img (LinkedLeaf.text l.img) (load (patch l.img (l.fixes values)) s.memory) := by
    intro a b h
    exact sealed a b ((sealedByte_untouched layout (avoids_sound clear) a).trans h)
  induction xs generalizing pc with
  | nil => trivial
  | cons bs rest ih => exact ⟨congrArg some (before.fetch_eq span.1), ih span.2⟩

/-- Keep the ELF, initial-state and postcondition obligations common to
both the complete trace and witnesses that expose its final transition. -/
def VerifiedBy (addr bias : Nat) (xs : Chunks) (r : Result) (path : System → System → Prop) : Prop :=
  ∀ file l, LinkedImage.layout file bias = some l →
    LinkedImage.valid l (fun _ => 0) = true → Covers (LinkedImage.project l) (addr + bias) xs →
    ∀ (values : Nat → Val) (s : System), (arch s).isa.stopped = false →
    r.enabled (arch s) → (arch s).isa.rip.toNat = addr + bias →
    let t := put { s with memory := load (patch l.img (l.fixes values)) s.memory }
      (arch s) (xs.map List.length)
    ContractSatisfied machine t (contract t (trace xs r) r) ∧
      ∃ z, path t z ∧ r.post (arch s) (arch z)

def Verified (addr bias : Nat) (xs : Chunks) (r : Result) : Prop :=
  VerifiedBy addr bias xs r fun t z => Steps machine t (trace xs r) z

theorem verified {addr bias : Nat} {xs : Chunks} {r : Result}
    (ok : check (addr + bias) none xs = some r) : Verified addr bias xs r := by
  intro file l _ valid span values s live can rip t
  have eq : arch t = arch s := by simp [arch, t, put]; rfl
  rw [← eq] at live can rip
  obtain ⟨z, run, post⟩ := execute ok (s := t) (loaded s values valid span)
    (by simp [t, widths, put]) live can rip (by simp [known])
  exact ⟨run.satisfies live can post, z, run.steps, eq ▸ post⟩

/-- A linked witness for the register just before SYSCALL. Instruction
fetch uses the same physical memory and RIP as the replaying machine. -/
def Entry (pre : Trace) (n : Nat) (s z : System) : Prop :=
  ∃ u, Steps machine s pre u ∧ machine.step u (.vis (.syscallEnter 0 n)) z ∧
    (arch u).isa.stopped = false ∧ ((arch u).read .efer)[0] = true ∧
    fetch u.memory (arch u).isa.rip.toNat 2 = [0x0f, 0x05] ∧
    ((arch u).isa.regs.get .rax).toNat = n ∧ arch z = syscall (arch u)

theorem entry {s z : System} {pre : Trace} {n : Nat}
    (run : Steps machine s (pre ++ [.vis (.syscallEnter 0 n)]) z) : Entry pre n s z := by
  induction pre generalizing s with
  | cons _ _ ih =>
    cases run with
    | step edge tail =>
      obtain ⟨u, path, rest⟩ := ih tail
      exact ⟨u, .step edge path, rest⟩
  | nil =>
    cases run with
    | step edge tail =>
      cases tail
      refine ⟨s, .refl _, edge, ?_⟩
      change issue s = some (_, _) at edge
      cases lens : widths s with
      | nil => simp [issue, lens] at edge
      | cons k ks =>
        simp only [issue, lens, Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at edge
        obtain ⟨_, live, op, dec, _, can, eq⟩ := edge
        cases op with
        | user => simp [Solver.Binary.effect, pure] at eq
        | trap =>
          have code := trap_bytes dec
          have two : k = 2 := (fetch_length s.memory (arch s).isa.rip.toNat k).symm.trans
            (congrArg List.length code)
          subst k
          simp [Solver.Binary.effect, pure] at eq
          obtain ⟨rfl, rfl⟩ := eq
          refine ⟨?_, ?_, code, rfl, by simp [arch, put]⟩
          · split at live
            · next h => simpa using h
            contradiction
          · split at can
            · next h => simpa using h
            contradiction

theorem Verified.entry {addr bias n resume : Nat} {xs : Chunks}
    (h : Verified addr bias xs (.enter n resume)) :
    VerifiedBy addr bias xs (.enter n resume) (Entry (List.replicate (xs.length - 1) .tau) n) := by
  intro file l shape valid span values s live can rip
  obtain ⟨sat, z, path, post⟩ := h file l shape valid span values s live can rip
  exact ⟨sat, z, LinkedValue.entry path, post⟩

end Solver.Certificate.LinkedValue

/-! Compare the selected accumulator observation with the emitted SSA.
For a system entry the observation is a fixed accumulator input of the
specified inline statement, independent of every other SSA register.
The handler, the other arguments and the continuation are outside it. -/
namespace Solver.Certificate.LinkedValue
open Klean.Llvm

private def statement (f : Fn) (site : EnvSpec.Asm.Site) : Option (Stmt × Call) := do
  let block ← f.blocks.find? (fun b => b.label == "entry")
  guard (block.label == site.block && !site.callbr && site.text == "syscall" &&
    site.signature == "i64" && site.flags.contains "sideeffect" &&
    "x86_64-".toList.isPrefixOf site.triple.toList)
  let st ← block.body[site.index]?
  let .call c := st.body | none
  let .asm "syscall" true := c.callee | none
  return (st, c)

/-- The original first-operand observation does not check the remaining constraints. -/
def input (f : Fn) (site : EnvSpec.Asm.Site) : Option Val := do
  let (_, c) ← statement f site
  guard ("={ax},{ax},".toList.isPrefixOf site.constraints.toList ||
    "={ax},0,".toList.isPrefixOf site.constraints.toList)
  c.args.head?

def agrees (f : Fn) (site : EnvSpec.Asm.Site) (n : Nat) : Bool :=
  match input f site with
  | some (.int 64 v) => mask 64 v == n
  | _ => false

def PairedEntry (f : Fn) (symbol : String) (site : EnvSpec.Asm.Site)
    (addr bias : Nat) (xs : Chunks) (n resume : Nat) : Prop :=
  f.name = symbol ∧ ∃ operand, input f site = some operand ∧
    ∀ rt, ∃ number, evalVal rt 64 operand = some number ∧ number = n ∧
      Verified addr bias xs (.enter number resume)

theorem pairedEntry {f : Fn} {symbol : String} {site : EnvSpec.Asm.Site}
    {addr bias n resume : Nat} {xs : Chunks}
    (ok : f.name = symbol ∧ agrees f site n = true ∧
      check (addr + bias) none xs = some (.enter n resume)) :
    PairedEntry f symbol site addr bias xs n resume := by
  obtain ⟨name, arg, code⟩ := ok
  unfold agrees at arg
  split at arg <;> try contradiction
  next v eq =>
    rw [← eq_of_beq arg] at code
    exact ⟨name, _, eq, fun _ => ⟨_, rfl, eq_of_beq arg, verified code⟩⟩

/-- Match the ordered constraints and type spellings to the site, and
the selected literal to the call. Other register values are not checked. -/
def numberInput (f : Fn) (site : EnvSpec.Asm.Site) (l : Solver.Isa.Syscall.Layout)
    (slot : Nat) : Option Int := do
  let (st, c) ← statement f site
  let some (.i 64) := c.ret | none
  let clobbers := site.clobbers.map fun r => "~{" ++ r ++ "}"
  let types := site.operands.map fun v => String.ofList (v.toList.takeWhile (!·.isWhitespace))
  guard (site.successors.isEmpty && site.result.isSome && site.result == st.result.map ("%" ++ ·) &&
    c.args.length == site.operands.length &&
    site.clobbers.contains "rcx" && site.clobbers.contains "r11" &&
    site.clobbers.all (fun r => site.clobbers.count r == 1 &&
      ["rcx", "r11", "memory", "cc", "dirflag", "fpsr", "flags"].contains r) &&
    site.constraints == String.intercalate "," (l.output :: l.inputs.map Prod.fst ++ clobbers) &&
    l.inputs.map Prod.snd == types)
  let .int 64 v ← c.args[slot]? | none
  guard (site.operands[slot]? == some ("i64 " ++ toString v))
  return v

def PairedNumber (f : Fn) (symbol : String) (site : EnvSpec.Asm.Site)
    (l : Solver.Isa.Syscall.Layout) (slot addr bias : Nat) (xs : Chunks) (n resume : Nat) : Prop :=
  f.name = symbol ∧ l.check slot = true ∧ ∃ v, numberInput f site l slot = some v ∧
    (∀ rt, evalVal rt 64 (.int 64 v) = some n) ∧
    VerifiedBy addr bias xs (.enter n resume) (Entry (List.replicate (xs.length - 1) .tau) n)

theorem pairedNumber {f : Fn} {symbol : String} {site : EnvSpec.Asm.Site}
    {l : Solver.Isa.Syscall.Layout} {slot addr bias n resume : Nat} {xs : Chunks}
    (ok : f.name = symbol ∧ l.check slot = true ∧
      (numberInput f site l slot).map (mask 64) = some n ∧
      check (addr + bias) none xs = some (.enter n resume)) :
    PairedNumber f symbol site l slot addr bias xs n resume := by
  obtain ⟨name, layout, arg, code⟩ := ok
  obtain ⟨v, value, rfl⟩ := Option.map_eq_some_iff.mp arg
  exact ⟨name, layout, v, value, fun _ => rfl, (verified code).entry⟩

def returns (f : Fn) (value : Nat) : Bool :=
  match f.blocks, f.ret with
  | [⟨"entry", [], .ret (some (.int _ v))⟩], .i w =>
    0 < w && w ≤ 64 && mask w v == maskU w value
  | _, _ => false

def PairedReturn (f : Fn) (symbol : String) (addr bias : Nat) (xs : Chunks) (v : Nat) : Prop :=
  f.name = symbol ∧ Verified addr bias xs (.ret v) ∧
    ∀ rt, runFn f 1 rt = some (.word (maskU f.ret.bits v))

theorem pairedReturn {f : Fn} {symbol : String} {addr bias v : Nat} {xs : Chunks}
    (ok : f.name = symbol ∧ returns f v = true ∧ check (addr + bias) none xs = some (.ret v)) :
    PairedReturn f symbol addr bias xs v := by
  obtain ⟨name, ret, code⟩ := ok
  refine ⟨name, verified code, fun rt => ?_⟩
  unfold returns at ret
  split at ret <;> try contradiction
  next _ val w blocks ty =>
    have eq := eq_of_beq (Bool.and_eq_true_iff.mp ret).2
    simp [runFn, blocks, ty, Ty.bits, runBlock, finish, evalScalar, eq]

/-- Select the first call in the entry block. No assumption about a
callee result, or about the execution after the jump, is required. -/
def callSite (f : Fn) (index : Nat) : Option Block := do
  let b ← f.blocks.find? (fun b => b.label == "entry")
  guard ((b.body.take index).all fun st => match st.body with
    | .call .. | .extram .. => false
    | _ => true)
  return { b with body := b.body.drop index }

def calls (f : Fn) (index : Nat) (name : String) : Bool :=
  match callSite f index with
  | some ⟨_, ⟨_, .call c⟩ :: _, _⟩ =>
    match c.callee with
    | .fn n => n == name && !Effect.localCall c && (memCall c).isNone
    | _ => false
  | _ => false

/-- The symbol-to-address association is part of the input inventory.
The target PC is recomputed from the signed displacement at the loaded PC. -/
def PairedTail (f : Fn) (symbol callee : String) (index addr bias : Nat)
    (xs : Chunks) (destination : Nat) : Prop :=
  f.name = symbol ∧ Verified addr bias xs (.tail (destination + bias)) ∧
  ∃ b, callSite f index = some b ∧ ∀ rt resolve, ∃ reply,
    Effect.next resolve ⟨f, b, rt⟩ = .vis (.call callee) reply

theorem pairedTail {f : Fn} {symbol callee : String} {index addr bias destination : Nat}
    {xs : Chunks}
    (ok : f.name = symbol ∧ calls f index callee = true ∧
      check (addr + bias) none xs = some (.tail (destination + bias))) :
    PairedTail f symbol callee index addr bias xs destination := by
  obtain ⟨name, call, code⟩ := ok
  refine ⟨name, verified code, ?_⟩
  unfold calls at call
  split at call <;> try contradiction
  next label st c rest term eq =>
    split at call <;> try contradiction
    next n target =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at call
      obtain ⟨⟨rfl, ext⟩, bytes⟩ := call
      refine ⟨_, eq, fun rt resolve => ?_⟩
      simp [Effect.next, Effect.internal, Effect.privateMem, ext, bytes, target]

end Solver.Certificate.LinkedValue
