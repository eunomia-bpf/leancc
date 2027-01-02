import Solver.Binary.BlockLift

/-! Linked control flow on the sequential instruction port. Each cutpoint
carries an exact fetch length. Both conditional successors must close.
The nested context checks the actual saved return word across every
callee instruction, including back edges and tail transfers. -/
namespace Solver.Certificate.LinkedFlow
open Solver.Core Solver.Machine.Image X86

inductive Scalar where
  | mov (z : Size) (hi : Bool) (src : Operand)
  | extend (k : MovxKind) (z small : Size) (src : Operand)
  | addr (z : Size) (ea : Ea)
  | alu (k : BinKind) (z : Size) (hi : Bool) (src : Operand)
  | unary (k : UnKind) (z : Size) (hi : Bool)
  | shift (k : ShiftKind) (z : Size) (amt : ShiftAmt)
  | rotate (k : RotKind) (z : Size) (amt : ShiftAmt)
  | set (c : Cc) (hi : Bool)
  | cmov (c : Cc) (z : Size) (src : Operand)
  | compare (test : Bool) (z : Size) (ea : Ea) (src : Operand)
  | bit (z : Size) (r : GPR)
  | multiply (z : Size) (src : Operand) (imm : Option Val)
  | swap (wide : Bool)
  | nop (src : Option Operand)
  | landing
  | flag (k : FlagOp)

def Scalar.op (d : GPR) : Scalar → Op
  | .mov z hi x => .mov z (.reg d hi) x
  | .extend k z small x => .movx k z small d x
  | .addr z ea => .lea z d ea
  | .alu k z hi x => .bin k z (.reg d hi) x
  | .unary k z hi => .un k z (.reg d hi)
  | .shift k z n => .shift k z (.reg d) n
  | .rotate k z n => .rot k z (.reg d) n
  | .set c hi => .setcc c (.reg d hi)
  | .cmov c z x => .cmov c z d x
  | .compare t z ea x => .bin (if t then .test else .cmp) z (.mem ea) x
  | .bit z r => .bit .bt z (.reg d) (.reg r)
  | .multiply z x imm => .imulr z d x imm
  | .swap w => .bswap (if w then .q else .d) d
  | .nop x => .nop x
  | .landing => .endbr64
  | .flag k => .flagop k

def Scalar.valid : Scalar → Bool
  | .multiply z _ _ => decide (z ≠ .b)
  | .compare _ _ _ x => !x.isMem
  | _ => true

set_option maxHeartbeats 3000000 in
theorem scalar_frame (d : GPR) (i : Scalar) (n : Nat) (a : Cpu) (live : a.stopped = false)
    (legal : (i.op d).lockIllegal = false) (valid : i.valid = true)
    (reg : GPR := .rsp) :
    let b := X86.step ⟨i.op d, n⟩ a
    b.mem = a.mem ∧ b.rip = a.rip + BitVec.ofNat 64 n ∧ b.stopped = false ∧
      (d ≠ reg → b.regs.get reg = a.regs.get reg) := by
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
  cases i
  case' alu k _ _ _ => cases k
  case' unary k _ _ => cases k
  case' compare t _ _ x => cases t <;> cases x <;> simp [Scalar.valid, Operand.isMem] at valid
  case' multiply z x imm => cases z <;> cases imm <;> simp [Scalar.valid] at valid
  case' swap wide => cases wide
  case' flag k => cases k
  case' rotate k z amt => cases amt <;> simp only [Scalar.op] <;> split
  case' shift k z amt => cases amt <;> cases k <;> simp only [Scalar.op] <;> split
  all_goals
    refine ⟨rfl, rfl, live, fun h => ?_⟩
    first | exact Regs.get_set_ne _ _ _ _ h | rfl

inductive Action where
  | plain (d : GPR) (i : Scalar)
  | branch (c : Cc) (offset : Val)
  | countZero (addr32 : Bool) (offset : Val)
  | countLoop (k : LoopKind) (addr32 : Bool) (offset : Val)
  | jump (offset : Val)
  | call (offset : Val)
  | push (x : Operand)
  | pop (d : GPR)
  | leave
  | ret

def Action.op : Action → Op
  | .plain d i => i.op d
  | .branch c k => .jcc c k
  | .countZero a k => .jcxz a k
  | .countLoop k a disp => .loop k a disp
  | .jump k => .jmp (.rel k)
  | .call k => .call (.rel k)
  | .push x => .push .q x
  | .pop d => .pop .q (.reg d)
  | .leave => .leave
  | .ret => .ret

def classify : Op → Option Action
  | .mov z (.reg d h) x => some (.plain d (.mov z h x))
  | .movx k z small d x => some (.plain d (.extend k z small x))
  | .lea z d ea => some (.plain d (.addr z ea))
  | .bin k z (.reg d h) x => some (.plain d (.alu k z h x))
  | .bin .cmp z (.mem ea) x => some (.plain .rax (.compare false z ea x))
  | .bin .test z (.mem ea) x => some (.plain .rax (.compare true z ea x))
  | .un k z (.reg d h) => some (.plain d (.unary k z h))
  | .shift k z (.reg d false) n => some (.plain d (.shift k z n))
  | .rot k z (.reg d false) n => some (.plain d (.rotate k z n))
  | .setcc c (.reg d h) => some (.plain d (.set c h))
  | .cmov c z d x => some (.plain d (.cmov c z x))
  | .bit .bt z (.reg d false) (.reg r false) => some (.plain d (.bit z r))
  | .imulr z d x imm => some (.plain d (.multiply z x imm))
  | .bswap .d d => some (.plain d (.swap false))
  | .bswap .q d => some (.plain d (.swap true))
  | .nop x => some (.plain .rax (.nop x))
  | .endbr64 => some (.plain .rax .landing)
  | .flagop k => some (.plain .rax (.flag k))
  | .jcc c k => some (.branch c k)
  | .jcxz a k => some (.countZero a k)
  | .loop k a disp => some (.countLoop k a disp)
  | .jmp (.rel k) => some (.jump k)
  | .call (.rel k) => some (.call k)
  | .push .q x => some (.push x)
  | .pop .q (.reg d false) => some (.pop d)
  | .leave => some .leave
  | .ret => some .ret
  | _ => none

abbrev Code := List ((Nat × Bool) × List UInt8)

def atKey (g : Code) (pc : Val) (nested : Bool) : Bool :=
  (g.lookup (pc.toNat, nested)).isSome

def decode := Solver.Binary.decodeAs classify Action.op

def edges (g : Code) (stack nested : Bool) (next : Val) : Action → Bool
  | .plain d i => i.valid && (!nested || decide (d ≠ .rsp)) && atKey g next nested
  | .jump k => canonical (next+k) && atKey g (next+k) nested
  | .branch _ k => canonical (next+k) && atKey g (next+k) nested && atKey g next nested
  | .countZero _ k => canonical (next+k) && atKey g (next+k) nested && atKey g next nested
  | .countLoop _ _ k => canonical (next+k) && atKey g (next+k) nested && atKey g next nested
  | .call k => stack && !nested && canonical (next+k) && atKey g (next+k) true &&
      canonical next && atKey g next false
  | .push _ => stack && !nested && atKey g next false
  | .pop _ | .leave => !nested && atKey g next false
  | .ret => true

/-- A fetched instruction starts and ends at canonical addresses. The x86 ISA
model halts on a noncanonical taken target and return address. A sequential
successor, including a not-taken branch arm, needs the same check because the
model sets RIP without testing it. -/
def span (pc len : Nat) : Bool :=
  canonical (BitVec.ofNat 64 pc) &&
    canonical (BitVec.ofNat 64 pc + BitVec.ofNat 64 len)

def checkRow (g : Code) (stack : Bool) (pc : Nat) (nested : Bool) (bs : List UInt8) : Bool :=
  decide (pc + bs.length ≤ 2^64) && span pc bs.length &&
    match decode bs with
    | none => false
    | some i => edges g stack nested (BitVec.ofNat 64 pc + BitVec.ofNat 64 bs.length) i

def check (g : Code) (stack : Bool) (entry : Nat) : Bool :=
  (g.lookup (entry, false)).isSome && g.all fun ((pc, ctx), bs) => checkRow g stack pc ctx bs

def saved (a : Cpu) : Val := a.readMem .q (a.regs.get .rsp)

def ready (g : Code) (a : Cpu) : Option Bool → Prop
  | none => True
  | some nested => a.stopped = false ∧ atKey g a.rip nested = true ∧
      (nested = true → canonical (saved a) = true ∧ atKey g (saved a) false = true)

def Action.resume (nested : Bool) : Action → Option Bool
  | .call _ => some true
  | .ret => if nested then some false else none
  | _ => some nested

/-- Stack mode permits exactly a quadword push at the current RSP minus
eight. The caller owns stack allocation. No other data write is allowed. -/
def frame (stack : Bool) (a b : Cpu) : Prop :=
  b.mem = a.mem ∨ (stack = true ∧ ∃ v, b.mem = (a.push .q v).mem)

theorem legal_decode {bs : List UInt8} {i : Action} (h : decode bs = some i) :
    i.op.lockIllegal = false :=
  (Solver.Binary.decodeAs_exact h).2

/-- A LOOP step writes only RCX (at the address-size-selected width) and
moves RIP to one of its two successors; memory and every other register,
RSP included, are untouched on both paths. -/
theorem loop_frame {k : LoopKind} {a32 : Bool} {d : Val} {n : Nat} (a : Cpu)
    (live : a.stopped = false) (legal : (Op.loop k a32 d).lockIllegal = false)
    (canon : canonical (a.rip + BitVec.ofNat 64 n + d) = true) :
    let b := X86.step ⟨Op.loop k a32 d, n⟩ a
    b.mem = a.mem ∧ b.stopped = false ∧ b.regs.get .rsp = a.regs.get .rsp ∧
      (b.rip = a.rip + BitVec.ofNat 64 n + d ∨ b.rip = a.rip + BitVec.ofNat 64 n) := by
  simp only [X86.step, live, legal, Bool.false_eq_true, Cpu.setRipChecked, canon, ↓reduceIte]
  cases k <;> dsimp only <;> split <;> split <;>
    refine ⟨by simp, by simp [Cpu.stopped] at live ⊢; exact live, by simp [Cpu.setReg], ?_⟩ <;>
    first | exact Or.inl rfl | exact Or.inr rfl

set_option maxHeartbeats 1500000 in
theorem advance {g : Code} {stack nested : Bool} (a : Cpu) (i : Action) (n : Nat)
    (h : ready g a (some nested)) (legal : i.op.lockIllegal = false)
    (ok : edges g stack nested (a.rip + BitVec.ofNat 64 n) i = true) :
    let b := X86.step ⟨i.op, n⟩ a
    frame stack a b ∧ ready g b (i.resume nested) := by
  obtain ⟨live, _, keep⟩ := h
  cases i with
  | plain d op =>
    simp only [edges, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨valid, safe⟩, next⟩ := ok
    obtain ⟨mem, rip, alive, sp⟩ := scalar_frame d op n a live legal valid
    refine ⟨.inl mem, alive, ?_, fun inside => ?_⟩
    · simpa only [Action.op, rip] using next
    · have ne := safe.resolve_left (by simp [inside])
      simpa only [saved, Cpu.readMem, Action.op, sp (of_decide_eq_true ne), mem] using keep inside
  | branch c k =>
    simp only [edges, Bool.and_eq_true] at ok
    obtain ⟨⟨canon, taken⟩, skip⟩ := ok
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    simp only [Action.op, Cpu.setRipChecked, canon, ↓reduceIte]
    split
    · exact ⟨.inl rfl, live, taken, keep⟩
    · exact ⟨.inl rfl, live, skip, keep⟩
  | countZero a k =>
    simp only [edges, Bool.and_eq_true] at ok
    obtain ⟨⟨canon, taken⟩, skip⟩ := ok
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    simp only [Action.op, Cpu.setRipChecked, canon, ↓reduceIte]
    split <;> split
    · exact ⟨.inl rfl, live, taken, keep⟩
    · exact ⟨.inl rfl, live, skip, keep⟩
    · exact ⟨.inl rfl, live, taken, keep⟩
    · exact ⟨.inl rfl, live, skip, keep⟩
  | countLoop kind addr32 disp =>
    simp only [edges, Bool.and_eq_true] at ok
    obtain ⟨⟨canon, taken⟩, skip⟩ := ok
    simp only [Action.op]
    have h := loop_frame (k := kind) (a32 := addr32) a live legal canon
    rcases h with ⟨mem, alive, rsp, rip⟩
    refine ⟨.inl mem, alive, ?_, fun inside => ?_⟩
    · cases rip with
      | inl hrip => rw [hrip]; exact taken
      | inr hrip => rw [hrip]; exact skip
    · simpa only [saved, Cpu.readMem, rsp, mem] using keep inside
  | jump k =>
    simp only [edges, Bool.and_eq_true] at ok
    simp only [Action.op, X86.step, live, Cpu.setRipChecked, ok.1, ↓reduceIte]
    exact ⟨.inl rfl, live, ok.2, keep⟩
  | call k =>
    simp only [edges, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, canon⟩, target⟩, resume⟩, cont⟩ := ok
    simp only [Action.op, X86.step, live, canon, ↓reduceIte]
    refine ⟨.inr ⟨rfl, _, rfl⟩, live, target, fun _ => ?_⟩
    simpa [saved, Cpu.push, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Cpu.setReg,
      Value.writeView, Solver.Machine.Arch.X86.readBack] using And.intro resume cont
  | push x =>
    simp only [edges, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨rfl, rfl⟩, cont⟩ := ok
    simp only [Action.op] at legal
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false, Action.op]
    exact ⟨.inr ⟨rfl, _, rfl⟩, live, cont, by simp⟩
  | pop d =>
    simp only [edges, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨rfl, cont⟩ := ok
    simp only [Action.op, X86.step, live, Bool.false_eq_true, ite_false]
    exact ⟨.inl rfl, live, cont, by simp⟩
  | leave =>
    simp only [edges, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨rfl, cont⟩ := ok
    simp only [Action.op, X86.step, live, Bool.false_eq_true, ite_false]
    exact ⟨.inl rfl, live, cont, by simp⟩
  | ret =>
    cases nested
    · simp [Action.op, Action.resume, X86.step, live, ready, frame, Cpu.setReg, Cpu.halt]
      split <;> first | exact .inl rfl | split <;> exact .inl rfl
    · obtain ⟨canon, cont⟩ := keep rfl
      unfold saved at canon cont
      simp only [Action.op, Action.resume, X86.step, live, canon, ↓reduceIte]
      exact ⟨.inl rfl, live, cont, by simp⟩

end Solver.Certificate.LinkedFlow
