import Solver.EndToEnd.PolledRoundtrip
import Solver.EndToEnd.UserSegment

/-! Full synchronous output. A complete poll schedule must account for every
requested byte. A successful replay of a shorter prefix alone is insufficient. -/
namespace Solver.EndToEnd.FullWrite
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath
open TranslatedBlock (tlb Maps)
open LinkedBlock (cpu code)

/-- Evidence at the trap, derived by execution from the import arguments.
The translated source read fixes the request length. -/
structure Call (space : Privilege.Space) (entries : Tlb) (ram : PhysicalMemory)
    (b : Arch.X86.State) (number fd : X86.Val) (payload : List UInt8) : Prop where
  syscall : b.isa.regs.get .rax = number
  descriptor : b.isa.regs.get .rdi = fd
  source : buffer space entries ram b = some payload

theorem read_range {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (read : xs.mapM f = some ys) :
    xs.length = ys.length ∧ ∀ j ∈ xs, (f j).isSome := by
  induction xs generalizing ys with
  | nil => simp at read; simp [read]
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at read
    obtain ⟨_, head, _, tail, rfl⟩ := read
    obtain ⟨len, hits⟩ := ih tail
    refine ⟨by simp [len], fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | h
    · simp [head]
    · exact hits _ h

/-- Invert the physical reads themselves. A matching payload rules out
both a different RDX and any missing effective source translation. -/
theorem Call.readable {space : Privilege.Space} {entries : Tlb} {ram : PhysicalMemory}
    {b : Arch.X86.State} {number fd : X86.Val} {payload : List UInt8}
    (call : Call space entries ram b number fd payload) :
    count b = payload.length ∧ ∀ j < count b, ((userWindow space entries b).resolve j).isSome := by
  have read := (source_eq space entries ram b (userWindow space entries b)).trans call.source
  unfold CopyOut.source at read
  obtain ⟨size, hits⟩ := read_range read
  refine ⟨by simpa using size, fun j hj => ?_⟩
  simpa only [request, Option.isSome_map] using hits j (List.mem_range.mpr hj)

/-- A direct map for a supervisor interval and identity translations for
the rest of user RAM. The interval includes private scratch space. -/
structure Layout where
  va : Nat
  pa : Nat
  limit : Nat
  scratch : Nat
  entry : Nat
  leave : Nat

def Layout.phys (l : Layout) (pc : Nat) := l.pa + (pc - l.va)
def Layout.priv (l : Layout) : Region := fun a => decide (l.pa ≤ a.toNat ∧ a.toNat < l.limit)

def Layout.space (l : Layout) : Privilege.Space where
  kernel v := if v.addr.toNat < l.va then some v.addr else some (l.phys v.addr.toNat).toUInt64
  permitted v := decide (v.addr.toNat < l.va) && !l.priv v.addr

def Layout.dst (l : Layout) : UserCopy.Window :=
  ⟨l.va + (l.scratch - l.pa), l.space.kernel, fun _ => none, fun _ _ => true⟩

theorem Layout.separate (l : Layout) : Separate l.space (fun _ => none) l.priv := by
  intro v pa allowed hit
  simp only [space, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at allowed
  simp [space, allowed.1] at hit
  exact hit ▸ allowed.2

/-- A successful read cannot wrap: it would have to read the last
address, which is outside the user view even on a stale cache hit. -/
theorem Call.fits {l : Layout} {entries : Tlb} {ram : PhysicalMemory}
    {b : Arch.X86.State} {number fd : X86.Val} {payload : List UInt8}
    (call : Call l.space entries ram b number fd payload) (limit : l.va < 2^64) :
    (b.isa.regs.get .rsi).toNat + count b ≤ 2^64 := by
  apply Classical.byContradiction
  intro wrap
  let a := (b.isa.regs.get .rsi).toNat
  have small : a < 2^64 := (b.isa.regs.get .rsi).isLt
  change ¬ a + count b ≤ 2^64 at wrap
  have hit := call.readable.2 (2^64 - 1 - a) (by omega)
  have top : (b.isa.regs.get .rsi).toNat + (2^64 - 1 - a) = 2^64 - 1 := by
    change a + _ = _
    omega
  have denied : l.space.permitted ⟨(2^64 - 1 : Nat).toUInt64⟩ = false := by
    have eq : (2^64 - 1 : Nat).toUInt64.toNat = 2^64 - 1 := by decide
    simp only [Layout.space, show ¬ (2^64 - 1 : Nat).toUInt64.toNat < l.va by omega, decide_false, Bool.false_and]
  simp only [userWindow, UserCopy.Window.resolve, UserCopy.Window.va, top, MMU.translate,
    MMU.walk, Space.user, Space.restrict, denied] at hit
  contradiction

/-- The two sites are fetched from one executable segment of the physical
image. No execution between the landing instruction and SYSRET is implied. -/
def Layout.Text (l : Layout) (ram : PhysicalMemory) : Prop :=
  Image.fetch ram (l.phys l.entry) 4 = [0xf3, 0x0f, 0x1e, 0xfa] ∧
  Image.fetch ram (l.phys l.leave) 3 = [0x48, 0x0f, 0x07]

open Solver.Binary.Artifact in
theorem Layout.loaded {l : Layout} {f : File} {pi vi : Image.Image}
    {v r : Binary.Artifact.Mapping}
    (virt : Image.parse f.bytes false = some vi) (phys : Image.parse f.bytes true = some pi)
    (vv : v.ok f) (vm : v.segment f ∈ vi.segments)
    (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (bounds : v.base = l.va ∧ r.base = l.pa ∧ v.off = r.off ∧
      v.base ≤ l.entry ∧ l.entry + 4 ≤ v.base + v.len ∧
      v.base ≤ l.leave ∧ l.leave + 3 ≤ v.base + v.len ∧
      r.base ≤ l.phys l.entry ∧ l.phys l.entry + 4 ≤ r.base + r.len ∧
      r.base ≤ l.phys l.leave ∧ l.phys l.leave + 3 ≤ r.base + r.len)
    (landing : f.slice (v.off + (l.entry - v.base)) 4 = [0xf3, 0x0f, 0x1e, 0xfa])
    (returning : f.slice (v.off + (l.leave - v.base)) 3 = [0x48, 0x0f, 0x07]) :
    ∀ before, l.Text (Image.load pi before) ∧
      Image.fetch (Image.load vi before) l.entry 4 = [0xf3, 0x0f, 0x1e, 0xfa] ∧
      Image.fetch (Image.load vi before) l.leave 3 = [0x48, 0x0f, 0x07] := by
  intro before
  obtain ⟨va, pa, off, a, b, d, e, g, h, j, k⟩ := bounds
  have V := Image.load_loaded (Image.parse_check virt) before
  have P := Image.load_loaded (Image.parse_check phys) before
  refine ⟨⟨?_, ?_⟩, (fetch_slice vv vm V a b).trans landing,
    (fetch_slice vv vm V d e).trans returning⟩
  · rw [fetch_slice pv pm P g h, ← off, pa, Layout.phys, Nat.add_sub_cancel_left, ← va]
    exact landing
  · rw [fetch_slice pv pm P j k, ← off, pa, Layout.phys, Nat.add_sub_cancel_left, ← va]
    exact returning

/-- Finite checks over the proposed translation and the requested size.
They depend on neither the caller state nor the contents of scratch RAM. -/
def Layout.Valid (l : Layout) (site : UserCopy.Site) (n : Nat) (resume : X86.Val) : Prop :=
  l.va < 2^64 ∧ l.entry + 4 ≤ 2^64 ∧ l.leave + 3 ≤ 2^64 ∧
  _root_.X86.canonical (BitVec.ofNat 64 l.entry) = true ∧
  Maps l.space.kernel (fun _ => none) (BitVec.ofNat 64 l.entry).toNat (l.phys l.entry) 4 ∧
  Maps l.space.kernel (fun _ => none) (BitVec.ofNat 64 l.leave).toNat (l.phys l.leave) 3 ∧
  Maps l.space.user (l.space.restrict (fun _ => none)) resume.toNat resume.toNat 1 ∧
  l.dst.base + n ≤ 2^64 ∧
  (∀ j < n, (l.dst.resolve j).isSome) ∧
  (∀ j < n, ∀ d, l.dst.resolve j = some d → l.priv d = true) ∧
  (∀ j < n, ∀ i < j, ∀ d, l.dst.resolve i = some d → l.dst.resolve j ≠ some d) ∧
  (∀ j < n, ∀ k < 2, l.dst.resolve j ≠ some (site.text+k).toUInt64) ∧
  (∀ j < n, ∀ k < 12, l.dst.resolve j ≠ some (site.record+k).toUInt64) ∧
  (∀ j < n, ∀ k < 3, l.dst.resolve j ≠ some (l.phys l.leave+k).toUInt64) ∧
  (∀ k < 2, l.priv (site.text+k).toUInt64 = true) ∧
  (∀ k < 12, l.priv (site.record+k).toUInt64 = true) ∧
  (∀ k < 4, l.priv (l.phys l.entry+k).toUInt64 = true) ∧
  (∀ k < 3, l.priv (l.phys l.leave+k).toUInt64 = true)

/-- SC and device state supply their own non-RAM components. The output
uses the copy window directly. The handler still supplies its register file. -/
structure Context (p : Platform) (c : Config) where
  i : CpuId
  d : DeviceId
  layout : Layout
  s : LinkedBlock.State p
  sc : Memory.State p .sc
  device : DMA.State p c.bank.spec
  regs : X86.Regs
  cfg : Arch.X86.Config

variable {p : Platform} {c : Config}

def Context.space (x : Context p c) := x.layout.space
def Context.arch (x : Context p c) : Arch.X86.State := (x.s.cpus x.i).arch
def Context.m (x : Context p c) : Memory.State p .sc := { x.sc with memory := x.s.memory }

def Context.copied (x : Context p c) (b : Arch.X86.State) :=
  UserCopy.run (request x.space (tlb x.s x.i) b x.layout.dst) x.s.memory (count b)

def Context.z (x : Context p c) (b : Arch.X86.State) : DMA.State p c.bank.spec :=
  { x.device with memory := (x.copied b).ram }

/-- A synchronous boundary with the trap's system state and translations.
Only the supplied registers and the checked return PC replace CPU fields.
This construction does not establish that a handler reaches this site. -/
def Context.w (x : Context p c) (b : Arch.X86.State) : LinkedBlock.State p :=
  let t := Arch.X86.syscall b
  let a := { t with isa := { t.isa with regs := x.regs, rip := BitVec.ofNat 64 x.layout.leave } }
  { replaceCpu x.s x.i { x.s.cpus x.i with arch := a, control := [] } with
    memory := (x.copied b).ram }

/-- Initialize the architectural inputs of this replay once, before the
first user step. No registers are changed at either library boundary. -/
def launch (s : LinkedBlock.State p) (i : CpuId) (l : Layout) (ram : PhysicalMemory)
    (store : X86.Mem) : LinkedBlock.State p :=
  let a := (s.cpus i).arch
  let arch := { a with mode := .user, isa := { a.isa with mem := store }
                       msrFile := fun
                         | .lstar => BitVec.ofNat 64 l.entry
                         | .efer => a.read .efer ||| 1
                         | r => a.msrFile r }
  let c := { s.cpus i with arch, control := [[0xf3, 0x0f, 0x1e, 0xfa]], tlb := fun _ => none }
  { replaceCpu s i c with memory := ram }

/-- The copy determines the byte count, not the register at SYSRET.
The landing and return sites do not execute the intervening handler:
it must restore the saved frame and put that count in the result register. -/
def Ready (x : Context p c) (b : Arch.X86.State) : Prop :=
  (∀ r, r ≠ X86.GPR.rax → x.regs.get r = (Arch.X86.syscall b).isa.regs.get r) ∧
  x.regs.get .rax = BitVec.ofNat 64 (x.copied b).done

/-! ### The decoded register frame around the handler body -/

open Solver.Binary
open Solver.EndToEnd.UserSegment
open _root_.X86 (GPR Operand Op Ea)

/-- The syscall entry saves a register frame before calling the handler
body, and the exit reloads it through a second stack. Every field is one
fetched instruction. The GS-base exchanges are outside these lists. -/
structure Handler where
  store : Binary.Slice
  load : Binary.Slice
  pushes : List Binary.Slice
  test : Binary.Slice
  branch : Binary.Slice
  pops : List Binary.Slice
  frame : Binary.Slice
  trampoline : Binary.Slice
  pushStack : Binary.Slice
  pushArg : Binary.Slice
  popArg : Binary.Slice
  popStack : Binary.Slice

namespace Handler

def source (q : Binary.Slice) : Operand :=
  match opAt q with
  | some (.push _ o) => o
  | _ => .imm 0

def target (q : Binary.Slice) : GPR :=
  match opAt q with
  | some (.pop _ (.reg r _)) => r
  | _ => .rsp

def operand (q : Binary.Slice) : Ea :=
  match opAt q with
  | some (.mov _ (.mem e) _) => e
  | some (.mov _ _ (.mem e)) => e
  | some (.push _ (.mem e)) => e
  | _ => {}

def after (q : Binary.Slice) : X86.Val := BitVec.ofNat 64 (q.pc + q.bytes.length)

/-- An address which depends on no general-purpose register. -/
def absolute (e : Ea) : Bool := e.base.isNone && e.index.isNone

def words (h : Handler) : Nat := h.pushes.length

/-- The frame slot which the exit reloads into RAX. -/
def result (h : Handler) : Nat := h.words - 1 - (h.pops.map target).idxOf .rax

/-- The first slot left on the kernel stack after the direct pops. -/
def rest (h : Handler) : Nat := h.words - h.pops.length - 1

def save (h : Handler) : List Binary.Slice := h.store :: h.load :: h.pushes

def restore (h : Handler) : List Binary.Slice :=
  h.test :: h.branch :: h.pops ++
    [h.frame, h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack]

def registers : List GPR :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
    .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

instance : LawfulBEq GPR where
  rfl {a} := by cases a <;> rfl
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h

theorem mem_registers (r : GPR) : r ∈ registers := by cases r <;> decide

/-- The saved slot that holds the user's stack pointer. -/
def userStack (h : Handler) : Nat := h.rest - (operand h.pushStack).disp.toNat / 8

/-- Finite checks over the fetched instructions. The exit must reload each
register from the slot its entry push wrote. -/
def Checked (h : Handler) : Prop :=
  opAt h.store = some (.mov .q (.mem (operand h.store)) (.reg .rsp false)) ∧
  opAt h.load = some (.mov .q (.reg .rsp false) (.mem (operand h.load))) ∧
  (∀ q ∈ h.pushes, opAt q = some (.push .q (source q)) ∧ independent (source q) = true) ∧
  (∀ q ∈ h.pushes, (source q).isMem = true → (operand q).seg = (operand h.store).seg ∧
    (operand q).offset {} (after q) = (operand h.store).offset {} (after h.store)) ∧
  absolute (operand h.store) = true ∧ absolute (operand h.load) = true ∧
  absolute (operand h.trampoline) = true ∧
  ((List.range h.words).map slot).Pairwise Save.Separate ∧
  opAt h.test = some (.bin .test .b (.reg .rax false) (.reg .rax false)) ∧
  (match opAt h.branch with
    | some (.jcc .e _) => true
    | _ => false) = true ∧
  (∀ q ∈ h.pops, opAt q = some (.pop .q (.reg (target q)))) ∧
  (h.pops.map target).Nodup ∧ GPR.rsp ∉ h.pops.map target ∧ GPR.rdi ∉ h.pops.map target ∧
  GPR.rax ∈ h.pops.map target ∧ h.pops.length < h.words ∧
  (∀ r ∈ registers, r = .rsp ∨ r = .rdi ∨ r ∈ h.pops.map target) ∧
  (∀ j < h.pops.length, (h.pops.map target)[j]? ≠ some .rax →
    (h.pushes.map source)[h.words - 1 - j]? = (h.pops.map target)[j]?.map (.reg · false)) ∧
  opAt h.frame = some (.mov .q (.reg .rdi false) (.reg .rsp false)) ∧
  opAt h.trampoline = some (.mov .q (.reg .rsp false) (.mem (operand h.trampoline))) ∧
  opAt h.pushStack = some (.push .q (.mem (operand h.pushStack))) ∧
  (operand h.pushStack).base = some .rdi ∧ (operand h.pushStack).index = none ∧
  (operand h.pushStack).seg = none ∧ (operand h.pushStack).ripRel = false ∧
  (operand h.pushStack).disp = BitVec.ofNat 64 (8 * (h.rest - h.userStack)) ∧
  h.userStack < h.rest ∧
  (h.pushes.map source)[h.userStack]? = some (.mem (operand (h.pushes[h.userStack]?.getD h.store))) ∧
  (h.pushes.map source)[h.rest]? = some (.reg .rdi false) ∧
  opAt h.pushArg = some (.push .q (.mem (operand h.pushArg))) ∧
  (operand h.pushArg).base = some .rdi ∧ (operand h.pushArg).index = none ∧
  (operand h.pushArg).seg = none ∧ (operand h.pushArg).ripRel = false ∧
  (operand h.pushArg).disp = 0 ∧
  opAt h.popArg = some (.pop .q (.reg .rdi false)) ∧
  opAt h.popStack = some (.pop .q (.reg .rsp false)) ∧
  Straight h.store.pc h.save ∧ Straight h.test.pc h.restore

set_option synthInstance.maxSize 1024 in
instance (h : Handler) : Decidable h.Checked := by
  unfold Checked
  infer_instance

/-- The kernel stack top and the scratch word, read once at entry. -/
def scratch (h : Handler) (a : _root_.X86.Cpu) := (operand h.store).addr a (after h.store)
def top (h : Handler) (a : _root_.X86.Cpu) :=
  a.mem.readSize .q ((operand h.load).addr a (after h.load))

/-- The layout of the two kernel words and the frame. It is initial kernel
state, fixed before either instruction sequence runs. -/
def Stack (h : Handler) (a : _root_.X86.Cpu) : Prop :=
  Save.Separate ((operand h.load).addr a (after h.load)) (h.scratch a) ∧
  ∀ i < h.words, Save.Separate (h.scratch a) (h.top a + slot i)

/-- What the handler body still owes. It returns to the test instruction
with the same frame pointer and a nonzero success byte, leaves each saved
slot alone, and writes the byte count into the result slot. The body itself
is not executed here. -/
structure Body (h : Handler) (a saved c : _root_.X86.Cpu) (count : X86.Val) : Prop where
  live : c.stopped = false
  pc : c.rip.toNat = h.test.pc
  rsp : c.regs.get .rsp = h.top a - BitVec.ofNat 64 (8 * h.words)
  success : X86.Value.trunc .b (c.regs.get .rax) ≠ 0
  gs : c.gsBase = a.gsBase
  kept : ∀ i < h.words, i ≠ h.result →
    c.mem.readSize .q (h.top a + slot i) = saved.mem.readSize .q (h.top a + slot i)
  value : c.mem.readSize .q (h.top a + slot h.result) = count
  apart : Save.Separate
    (c.mem.readSize .q ((operand h.trampoline).addr c (after h.trampoline)) - 8)
    (h.top a + slot h.rest)

end Handler

open Handler

/-- Retire the first handler instruction even when it falls through to
privileged code outside the terminal-block fragment. -/
theorem enter {stub : Binary.Chunks} {ms : List Binary.Stub.Move} (x : Context p c)
    (decoded : Binary.summarize x.arch.isa.rip.toNat stub = some (.entry ms))
    {seed : LinkedBlock.State p} {ram : PhysicalMemory} {store : X86.Mem}
    {cuts : List Binary.Slice} {tr : Trace} {sealed : Region}
    (run : Steps (UserSegment.machine p x.space x.i cuts sealed)
      (launch seed x.i x.layout ram store) tr x.s)
    (live : x.arch.isa.stopped = false)
    (installed : UserSegment.Frozen sealed x.space (fun _ => none) ram
      (Binary.layout x.arch.isa.rip.toNat stub))
    (target : _root_.X86.canonical (BitVec.ofNat 64 x.layout.entry) = true)
    (mapped : Maps x.space.kernel (fun _ => none) (BitVec.ofNat 64 x.layout.entry).toNat
      (x.layout.phys x.layout.entry) 4)
    (text : x.layout.Text x.s.memory) :
    Entered x.space x.s x.i x.arch stub ms x.m x.layout.dst ∧
    _root_.X86.canonical (x.arch.read .lstar) = true := by
  obtain ⟨cache, _, enabled, memory⟩ := UserSegment.replay run
  obtain ⟨targetPC, blockCode⟩ := UserSegment.handler run
  have sce : (x.arch.read .efer)[0] = true :=
    enabled.trans (by simp [launch, replaceCpu, Arch.X86.State.read])
  have pc : x.arch.read .lstar = BitVec.ofNat 64 x.layout.entry :=
    targetPC.trans (by simp [launch, replaceCpu, Arch.X86.State.read])
  have control : code x.s x.i = [[0xf3, 0x0f, 0x1e, 0xfa]] :=
    blockCode.trans (by simp [launch, code, replaceCpu])
  have cold : tlb x.s x.i = (fun _ => none) :=
    cache.trans (by funext a; simp [launch, tlb, replaceCpu])
  have bound : SyscallEntry.BoundText x.space (tlb x.s x.i) x.s.memory
      (Binary.layout x.arch.isa.rip.toNat stub) := by
    rw [cold]
    exact (installed.agree memory).bound
  have lifted := (Binary.summarize_sound decoded).2
  rw [BitVec.ofNat_toNat] at lifted
  have path := Binary.Stub.enters (g := Binary.chain x.arch.isa.rip (Binary.Stub.entry ms))
    ms x.i x.arch (List.Subset.refl _) live sce
  obtain ⟨t, run, arch, ram, cache, block⟩ :=
    SyscallEntry.translated lifted path (s := x.s) rfl bound
  let b := Binary.Stub.shuffle ms x.arch
  have rip : (cpu t x.i).rip = x.arch.read .lstar := by
    rw [cpu, arch]
    exact (SyscallEntry.shuffle_frame ms x.arch).2.1
  obtain ⟨last, fetch⟩ := TranslatedBlock.read_mapped x.s.memory mapped
  rw [text.1] at fetch
  let h := TranslatedBlock.put t x.i (LinkedBlock.Action.landing.run 4 (cpu t x.i)) [] last
  have step : (TranslatedBlock.machine p x.space.kernel x.i).step t .tau h := by
    refine ⟨rfl, ?_⟩
    rw [block, control]
    have hit : TranslatedBlock.readText x.space.kernel t.memory (tlb t x.i)
        (cpu t x.i).rip.toNat 4 = some ([0xf3, 0x0f, 0x1e, 0xfa], last) := by
      rw [ram, cache, cold, rip, pc]
      exact fetch
    change (match TranslatedBlock.readText x.space.kernel t.memory (tlb t x.i)
        (cpu t x.i).rip.toNat 4 with
      | none => True
      | some (bs, next) => match LinkedBlock.decode bs with
        | none => True
        | some a => (a.run 4 (cpu t x.i)).mem = (cpu t x.i).mem →
            h = TranslatedBlock.put t x.i (a.run 4 (cpu t x.i)) [] next)
    rw [hit]
    exact fun _ => rfl
  refine ⟨⟨t, h, run, arch, rip, ?_, ?_, ?_, ?_, ram⟩, pc ▸ target⟩
  · rw [cache, arch, request, (trapped b).2]
    rfl
  · rw [arch, (trapped b).1]
  · rw [control]
    exact Steps.single step
  · exact TranslatedBlock.code_put ..

/-- Complete older writes to this bank before issuing synchronous requests.
The initial queue may be nonempty. Its effects precede the new payload. -/
def drained (c : Config) (z : DMA.State p c.bank.spec) (d : DeviceId) : DMA.State p c.bank.spec :=
  { z with devices := DMA.update z.devices d (Bus.drain c.bank.spec (z.devices d) (z.bus d))
           bus := DMA.update z.bus d [] }

def Completed (x : Context p c) (stub : Binary.Chunks) (ms : List Binary.Stub.Move)
    (number fd : X86.Val) (payload samples : List UInt8) (u : LinkedBlock.State p) : Prop :=
  let b := Binary.Stub.shuffle ms x.arch
  let i := x.i
  let w := x.w b
  let z := x.z b
  let r := x.copied b
  let tr := trace c i x.d samples payload
  x.arch.mode = .user ∧ _root_.X86.canonical (x.arch.read .lstar) = true ∧
  Entered x.space x.s i x.arch stub ms x.m x.layout.dst ∧
  Call x.space (tlb x.s i) x.s.memory b number fd payload ∧
  r.fault = none ∧ r.done = payload.length ∧
  (∃ path, Steps (Memory.semantics p .sc) x.m path { x.m with memory := r.ram } ∧
    path.length = 2 * payload.length) ∧
  (∃ used, PolledCopy.replay c i x.d x.layout.dst r tr = some used) ∧
  observe c i x.d tr = payload ∧
  (∃ f, Steps (DMA.machine p c.bank.spec) z
      (List.replicate (z.bus x.d).length .tau ++ tr) f ∧ f.bus x.d = [] ∧ f.memory = w.memory ∧
    f.devices x.d = payload.foldl (applyByte c) ((drained c z x.d).devices x.d)) ∧
  (SyscallEntry.returnMachine p x.space x.cfg i).step w (.vis (.syscallReturn i)) u ∧
  u.memory = r.ram ∧ (u.cpus i).arch.mode = .user ∧ (cpu u i).rip = b.isa.rip + 2 ∧
  ((cpu u i).regs.get .rax).toNat = payload.length ∧
  userRead x.space (tlb x.s i) r.ram = userRead x.space (tlb x.s i) x.s.memory ∧
  buffer x.space (tlb u i) u.memory (u.cpus i).arch = some payload

theorem direct (dst : UserCopy.Window) {n : Nat} (fit : dst.base + n ≤ 2^64) :
    CopyOut.Alias dst.table dst.permit dst.cache dst.base dst n := by
  refine ⟨fit, fun j _ b hit => ?_⟩
  simp only [UserCopy.Window.resolve, UserCopy.Window.va] at hit
  cases h : (MMU.translate dst.table dst.cache ⟨(dst.base + j).toUInt64⟩).1 with
  | none => rw [h] at hit; contradiction
  | some a =>
    rw [h] at hit
    by_cases allow : dst.permit (dst.base + j).toUInt64 a = true
    · simp only [Option.bind_eq_bind, Option.bind_some, guard, allow, ↓reduceIte, pure, Option.some.injEq] at hit
      subst a
      exact ⟨rfl, allow⟩
    · simp only [Option.bind_eq_bind, Option.bind_some, guard, allow] at hit
      contradiction

theorem shuffle_efer (ms : List Binary.Stub.Move) (a : Arch.X86.State) :
    (Binary.Stub.shuffle ms a).read .efer = a.read .efer := by
  induction ms generalizing a with
  | nil => rfl
  | cons m ms ih =>
    rcases m with ⟨_, _, act, _⟩
    cases act <;> exact ih _

/-- Generate the accepted capture, run the physical copy and device, and
return through the instruction preserved in the same RAM. -/
theorem execute {stub : Binary.Chunks} {ms : List Binary.Stub.Move} {site : UserCopy.Site}
    {number fd : X86.Val} {payload samples : List UInt8} (x : Context p c)
    (valid : c.valid = true) (enough : payload.length ≤ samples.countP c.ready)
    (decoded : Binary.summarize x.arch.isa.rip.toNat stub = some (.entry ms))
    {seed wrapper : LinkedBlock.State p} {image : PhysicalMemory} {store : X86.Mem}
    {cuts route : List Binary.Slice} {tr : Trace} {sealed : Region}
    (left : Steps (UserSegment.machine p x.space x.i cuts sealed)
      (launch seed x.i x.layout image store) tr wrapper)
    (follow : UserSegment.follow x.space sealed x.i route wrapper = some x.s)
    (copy : UserCopy.Verified site x.s.memory)
    (guarded : ∀ pa, x.layout.priv pa = true → sealed pa = true)
    (routeText : UserSegment.Frozen sealed x.space (fun _ => none) image route)
    (installed : UserSegment.Frozen sealed x.space (fun _ => none) image
      (Binary.layout x.arch.isa.rip.toNat stub))
    (descriptor : (cpu wrapper x.i).regs.get .rdi = fd)
    (source : buffer x.space (tlb wrapper x.i) x.s.memory (wrapper.cpus x.i).arch = some payload)
    (transfer : ∀ (a : _root_.X86.Cpu) (z : Arch.X86.State), a.regs.get .rdi = fd →
      (a.regs.get .rdx).toNat = payload.length →
      route.foldl UserSegment.project { a with rip := 0 } = { z.isa with rip := 0 } →
      z.isa.stopped = false ∧ SyscallEntry.args (Binary.Stub.shuffle ms z) =
        (number, fd, a.regs.get .rsi, a.regs.get .rdx))
    (canonical : _root_.X86.canonical ((Binary.Stub.shuffle ms x.arch).isa.rip + 2) = true)
    (text : x.layout.Text image)
    (layout : x.layout.Valid site payload.length ((Binary.Stub.shuffle ms x.arch).isa.rip + 2))
    (ready : (Binary.Stub.shuffle ms x.arch).isa.regs.get .rax = number →
      Ready x (Binary.Stub.shuffle ms x.arch)) :
    Steps (UserSegment.machine p x.space x.i (cuts ++ route) sealed)
      (launch seed x.i x.layout image store) (tr ++ List.replicate route.length .tau) x.s ∧
    ∃ u, Completed x stub ms number fd payload samples u := by
  let b := Binary.Stub.shuffle ms x.arch
  let dst := x.layout.dst
  let r := x.copied b
  let w := x.w b
  obtain ⟨cacheW, _, _, ramW⟩ := UserSegment.replay left
  have initial : tlb (launch seed x.i x.layout image store) x.i = (fun _ => none) := by
    funext a; simp [launch, tlb, replaceCpu]
  have boundW : UserSegment.Frozen sealed x.space (tlb wrapper x.i) wrapper.memory route := by
    rw [cacheW, initial]
    exact routeText.agree ramW
  obtain ⟨right, effect⟩ := UserSegment.follow_sound (cuts := cuts ++ route)
    follow boundW (fun _ h => List.mem_append_right _ h)
  have run := (UserSegment.append_cuts route left).trans right
  refine ⟨run, ?_⟩
  obtain ⟨cache, mode, enabled, memory⟩ := UserSegment.replay run
  have user : x.arch.mode = .user := mode.trans (by simp [launch, replaceCpu])
  have sce : (x.arch.read .efer)[0] = true :=
    enabled.trans (by simp [launch, replaceCpu, Arch.X86.State.read])
  have cold := cache.trans initial
  have n : ((cpu wrapper x.i).regs.get .rdx).toNat = payload.length := by
    have read := source
    unfold buffer prefixBytes at read
    simpa [count, cpu] using (read_range read).1
  obtain ⟨live, args⟩ := transfer (cpu wrapper x.i) x.arch descriptor n effect
  simp only [SyscallEntry.args, Prod.mk.injEq] at args
  obtain ⟨num, desc, addr, size⟩ := args
  obtain ⟨same, _⟩ := UserSegment.replay right
  have call : Call x.space (tlb x.s x.i) x.s.memory b number fd payload := by
    refine ⟨num, desc, ?_⟩
    unfold b buffer prefixBytes count
    rw [addr, size, same]
    exact source
  obtain ⟨len, srcMapped⟩ := call.readable
  rw [← len] at layout
  obtain ⟨limit, _, _, target, mapped, leave, back, fit, mappedDst, owned, distinct, codeSafe, table,
    retSafe, _, _, entryOwned, leaveOwned⟩ := layout
  have held : x.layout.Text x.s.memory := by
    have kept (base len : Nat) (own : ∀ k < len, x.layout.priv (base+k).toUInt64 = true) :
        Image.fetch x.s.memory base len = Image.fetch image base len :=
      Image.fetch_congr fun k hk => (memory _ (guarded _ (own k hk))).trans rfl
    exact ⟨(kept _ _ entryOwned).trans text.1, (kept _ _ leaveOwned).trans text.2⟩
  obtain ⟨entered, entryPC⟩ := enter x decoded run live installed target mapped held
  obtain ⟨frame, result⟩ := ready call.syscall
  have sep : Separate x.space (tlb x.s x.i) x.layout.priv := by
    rw [cold]; exact x.layout.separate
  have bounds : CopyBounds x.layout.priv b dst :=
    ⟨call.fits limit, fit, owned, fun i j d lt hj => distinct j hj i lt d⟩
  have ok := UserCopy.exact_copy _ x.s.memory _ (safe sep bounds)
  obtain ⟨fault, length⟩ := ok.complete fun j hj => ⟨srcMapped j hj, mappedDst j hj⟩
  have size := length.trans len
  have alias := direct dst (n := r.done) (by unfold r Context.copied; rw [length]; exact fit)
  have src := (source_eq x.space (tlb x.s x.i) x.s.memory b dst).trans call.source
  let tr := trace c x.i x.d samples payload
  obtain ⟨used, replay, _⟩ := replay_generated c x.i x.d samples payload
  have accepted : PolledCopy.replay c x.i x.d dst r tr = some used := by
    unfold PolledCopy.replay CopyOut.withPayload
    erw [CopyOut.buffered_prefix ok alias, length, src]
    exact replay
  have observed : observe c x.i x.d tr = payload := complete c x.i x.d samples payload enough
  have flush := DMA.flush_queue (x.z b) x.d
  have empty : (drained c (x.z b) x.d).bus x.d = [] := by simp [drained, DMA.update]
  obtain ⟨_, _, ⟨path, physical, steps⟩, _, rest, _, _, f, dma, drained, ram, bank, returns⟩ :=
    PolledReturn.execute x.m x.i copy sep bounds codeSafe table c x.d valid dst tr used
      alias accepted (drained c (x.z b) x.d) rfl empty
  have saved : Saved b (w.cpus x.i).arch := by
    simp only [w, Context.w, replaceCpu, ↓reduceIte]; exact frame
  have amount : (cpu w x.i).regs.get .rax = BitVec.ofNat 64 (observe c x.i x.d tr).length := by
    rw [observed, ← size]
    simp only [cpu, w, Context.w, replaceCpu, ↓reduceIte]; exact result
  have cache : tlb w x.i = tlb x.s x.i := by
    funext v; simp [tlb, w, Context.w, replaceCpu]
  have mapping : SameBufferMapping x.space (tlb x.s x.i) (tlb w x.i) b := by
    rw [cache]; exact fun _ _ => rfl
  have bytes : Image.fetch w.memory (x.layout.phys x.layout.leave) 3 = [0x48, 0x0f, 0x07] :=
    (UserCopy.preserved ok retSafe).trans held.2
  have active : (cpu w x.i).stopped = false := by
    simp only [cpu, w, Context.w, replaceCpu, ↓reduceIte]
    exact (SyscallEntry.shuffle_frame ms x.arch).2.2.trans live
  have pc : (cpu w x.i).rip = BitVec.ofNat 64 x.layout.leave := by
    simp only [cpu, w, Context.w, replaceCpu, ↓reduceIte]
  obtain ⟨u, ret, mode, resumed, countEq, _⟩ := returns x.cfg w ram.symm saved amount active
    (by simp only [w, Context.w, replaceCpu, ↓reduceIte]; rfl)
    (by simp only [w, Context.w, replaceCpu, ↓reduceIte]
        change (b.read .efer)[0] = true
        rw [shuffle_efer]; exact sce)
    canonical (x.layout.phys x.layout.leave) (b.isa.rip + 2).toNat
    (by rw [pc, cache, cold]; exact leave)
    (by change (Image.fetch w.memory _ 3).map _ = _; rw [bytes]; rfl)
    (by rw [cache, cold]; exact back) (by rw [cache]; exact sep)
    (by erw [length]; exact mapping)
  rw [observed] at bank countEq
  refine ⟨u, user, entryPC, entered, call, fault, size,
    ⟨path, physical, steps.trans (congrArg (2 * ·) size)⟩, ⟨used, accepted⟩, observed,
    ⟨f, flush.trans dma, drained, ram, bank⟩, ret, ?_, mode, resumed, countEq, unchanged sep bounds _, ?_⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := ret
    rfl
  · rw [returned_buffer ret saved mapping]
    change buffer x.space (tlb x.s x.i) r.ram b = _
    unfold buffer prefixBytes r Context.copied
    rw [unchanged sep bounds]
    exact call.source

private theorem addr_absolute {e : Ea} (free : absolute e = true) {s t : _root_.X86.Cpu}
    (gs : s.gsBase = t.gsBase) (fs : s.fsBase = t.fsBase) (nr : X86.Val) :
    e.addr s nr = e.addr t nr := by
  simp only [absolute, Bool.and_eq_true, Option.isNone_iff_eq_none] at free
  simp only [_root_.X86.Ea.addr, _root_.X86.Ea.offset, free.1, free.2]
  cases e.seg with
  | none => rfl
  | some g => cases g <;> simp only [_root_.X86.Cpu.segBase, gs, fs]

private theorem read_reg (a : _root_.X86.Cpu) (nr : X86.Val) (r : GPR) :
    a.readOperand .q nr (.reg r false) = a.regs.get r := by
  change a.regs.get r &&& BitVec.allOnes 64 = _
  exact BitVec.and_allOnes

private theorem next_eq {a : _root_.X86.Cpu} {q : Binary.Slice} (pc : a.rip.toNat = q.pc) :
    a.rip + BitVec.ofNat 64 q.bytes.length = after q := by
  rw [after, BitVec.ofNat_add, ← pc, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem after_nat {q : Binary.Slice} (fits : q.pc + q.bytes.length < 2^64) :
    (after q).toNat = q.pc + q.bytes.length := by
  rw [after, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

/-- One fetched MOV from memory into a register. -/
private theorem load_step {q : Binary.Slice} {d : GPR} {e : Ea} {qs : List Binary.Slice}
    (dec : opAt q = some (.mov .q (.reg d false) (.mem e))) {a : _root_.X86.Cpu}
    (pc : a.rip.toNat = q.pc) (live : a.stopped = false) :
    run (q :: qs) a = run qs { a with
      regs := a.regs.set d (a.mem.readSize .q (e.addr a (after q))), rip := after q } := by
  rw [run_one dec pc live]
  congr 1
  simp only [_root_.X86.step, live, (opAt_decode dec).2, Bool.false_eq_true, ↓reduceIte,
    next_eq pc]
  rfl

private theorem push_step {q : Binary.Slice} {e : Ea} {qs : List Binary.Slice}
    (dec : opAt q = some (.push .q (.mem e))) {a : _root_.X86.Cpu}
    (pc : a.rip.toNat = q.pc) (live : a.stopped = false) :
    run (q :: qs) a = run qs { a with
      regs := a.regs.set .rsp (a.regs.get .rsp - 8)
      mem := a.mem.writeSize .q (a.regs.get .rsp - 8) (a.mem.readSize .q (e.addr a (after q)))
      rip := after q } := by
  rw [run_one dec pc live]
  congr 1
  simp only [_root_.X86.step, live, (opAt_decode dec).2, Bool.false_eq_true, ↓reduceIte,
    next_eq pc]
  rfl

private theorem pop_step {q : Binary.Slice} {d : GPR} {qs : List Binary.Slice}
    (dec : opAt q = some (.pop .q (.reg d false))) {a : _root_.X86.Cpu}
    (pc : a.rip.toNat = q.pc) (live : a.stopped = false) :
    run (q :: qs) a = run qs { a with
      regs := (a.regs.set .rsp (a.regs.get .rsp + 8)).set d (a.mem.readSize .q (a.regs.get .rsp))
      rip := after q } := by
  rw [run_one dec pc live]
  congr 1
  simp only [_root_.X86.step, live, (opAt_decode dec).2, Bool.false_eq_true, ↓reduceIte,
    next_eq pc]
  rfl

private theorem frame_addr (sp : X86.Val) {n j : Nat} (lt : j < n) :
    sp - BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 (8 * j) = sp + slot (n - 1 - j) := by
  have split : 8 * n = 8 * (n - 1 - j + 1) + 8 * j := by omega
  rw [slot, ← BitVec.sub_eq_add_neg, split, BitVec.ofNat_add, ← BitVec.sub_sub,
    BitVec.sub_add_cancel]

private theorem below (x : X86.Val) : Save.Separate (x - 8) (x - 8 - 8) := by
  unfold Save.Separate
  generalize x - 8 = y
  constructor <;> bv_omega

private theorem keep_word (m : X86.Mem) (x y v : X86.Val) (apart : Save.Separate x y) :
    (m.writeSize .q y v).readSize .q x = m.readSize .q x := by
  have := Save.preserved m x y 0 v (by simpa using apart)
  simpa using this

/-- The value which the entry leaves in the slot pushed from `o`. -/
def Handler.held (a : _root_.X86.Cpu) : Operand → X86.Val
  | .reg r _ => a.regs.get r
  | .imm v => v
  | .mem _ => a.regs.get .rsp

/-- The state after the decoded entry: which registers it keeps and what each
frame word holds. Every other data word away from the frame is unchanged. -/
theorem Handler.entered (h : Handler) (ok : h.Checked) (a : _root_.X86.Cpu)
    (live : a.stopped = false) (start : a.rip.toNat = h.store.pc) (stack : h.Stack a) :
    ∃ saved, run h.save a = some saved ∧
      saved.regs.get .rsp = h.top a - BitVec.ofNat 64 (8 * h.words) ∧
      (∀ r, r ≠ GPR.rsp → saved.regs.get r = a.regs.get r) ∧
      saved.gsBase = a.gsBase ∧ saved.rip.toNat = stop h.store.pc h.save ∧
      saved.stopped = false ∧
      (∀ q, Save.Separate q (h.scratch a) → (∀ i < h.words, Save.Separate q (h.top a + slot i)) →
        saved.mem.readSize .q q = a.mem.readSize .q q) ∧
      ∀ i < h.words, ∀ o, (h.pushes.map source)[i]? = some o →
        saved.mem.readSize .q (h.top a + slot i) = held a o := by
  obtain ⟨store, load, pushes, sources, scratchFree, loadFree, trampFree, apart, test, branch,
    pops, nodup, noStack, noArg, hasResult, short, cover, paired, frame, trampoline, pushStack,
    base1, index1, seg1, rel1, disp1, low, userSource, argSource, pushArg, base2, index2, seg2,
    rel2, disp2, popArg, popStack, straightSave, straightRestore⟩ := ok
  -- entry
  obtain ⟨_, fit1, atLoad, fit2, straightPush⟩ := straightSave
  rw [← atLoad] at fit2 straightPush
  let a1 : _root_.X86.Cpu := { a with
    mem := a.mem.writeSize .q (h.scratch a) (a.regs.get .rsp), rip := after h.store }
  have first : run h.save a = run (h.load :: h.pushes) a1 := by
    rw [Handler.save, run_one store start live]
    congr 1
    simp only [_root_.X86.step, live, (opAt_decode store).2, Bool.false_eq_true, ↓reduceIte,
      next_eq start]
    have value := read_reg a (after h.store) .rsp
    change ({ a with
      mem := a.mem.writeSize .q (h.scratch a) (a.readOperand .q (after h.store) (.reg .rsp false))
      rip := after h.store } : _root_.X86.Cpu) = a1
    rw [value]
  have pc1 : a1.rip.toNat = h.load.pc := by
    rw [show a1.rip = after h.store from rfl, after_nat fit1, atLoad]
  let a2 : _root_.X86.Cpu := { a1 with regs := a1.regs.set .rsp (h.top a), rip := after h.load }
  have topRead : a1.mem.readSize .q ((operand h.load).addr a1 (after h.load)) = h.top a := by
    rw [addr_absolute loadFree (s := a1) (t := a) rfl rfl]
    exact keep_word _ _ _ _ stack.1
  have second : run (h.load :: h.pushes) a1 = run h.pushes a2 := by
    rw [load_step load pc1 live, topRead]
  have topReg : a2.regs.get .rsp = h.top a := by
    change (a1.regs.set .rsp (h.top a)).get .rsp = _
    exact X86.Regs.get_set_same ..
  have others2 : ∀ r, r ≠ GPR.rsp → a2.regs.get r = a.regs.get r :=
    fun r ne => X86.Regs.get_set_ne _ _ _ _ (Ne.symm ne)
  have scratchAt : ∀ q ∈ h.pushes, ∀ e, source q = .mem e →
      e.addr a2 (after q) = h.scratch a := by
    intro q hq e eq
    have same : operand q = e := by
      have dec := (pushes q hq).1
      rw [eq] at dec
      simp only [operand, dec]
    obtain ⟨seg, off⟩ := sources q hq (by rw [eq]; rfl)
    rw [same] at seg off
    have free := (pushes q hq).2
    rw [eq] at free
    have indep : ∀ (f : Ea), absolute f = true → ∀ (s : _root_.X86.Cpu) (nr : X86.Val),
        f.offset s nr = f.offset {} nr := by
      intro f ok s nr
      simp only [absolute, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
      simp only [_root_.X86.Ea.offset, ok.1, ok.2]
    rw [Handler.scratch, _root_.X86.Ea.addr_eq_segBase_add, _root_.X86.Ea.addr_eq_segBase_add,
      indep e free, indep _ scratchFree a, off, seg]
    rfl
  let xs := h.pushes.map fun q => (q, source q)
  have slices : xs.map Prod.fst = h.pushes := by simp [xs, Function.comp_def]
  have pc2 : a2.rip.toNat = h.load.pc + h.load.bytes.length := after_nat fit2
  obtain ⟨saved, path, out⟩ := UserSegment.pushes (h.top a) h.words xs [] 0
    (by simp [xs, Handler.words])
    (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact pushes q hq)
    (by rw [slices]; exact straightPush) a2 live pc2
    (by rw [topReg]; exact (BitVec.sub_zero _).symm)
    (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      cases eq : source q with
      | reg r high => trivial
      | imm v => trivial
      | mem e =>
        intro i lt
        change Save.Separate (e.addr a2 (after q)) (h.top a + slot i)
        rw [scratchAt q hq e eq]
        exact stack.2 i lt)
  rw [slices, List.append_nil] at path
  let values := xs.map (pushValue a2)
  have size : values.length = h.words := by simp [values, xs, Handler.words]
  have heldAt : ∀ i (lt : i < values.length),
      saved.mem.readSize .q (h.top a + slot i) = values[i] := by
    intro i lt
    rw [out.mem]
    have offsets : (UserSegment.words 0 values).map Prod.fst = (List.range h.words).map slot := by
      rw [UserSegment.words, List.map_map, List.range_eq_range', ← size,
        ← List.zipIdx_map_snd 0 values, List.map_map]
      rfl
    refine Save.readWord (h.top a) a2.mem (UserSegment.words 0 values) (offsets ▸ apart) (slot i, values[i]) ?_
    refine List.mem_map.mpr ⟨(values[i], i), List.mem_zipIdx_iff_getElem?.mpr ?_, rfl⟩
    exact List.getElem?_eq_getElem lt
  have valueAt : ∀ i (lt : i < h.words) (o : Operand), (h.pushes.map source)[i]? = some o →
      ∃ q ∈ h.pushes, source q = o ∧
        saved.mem.readSize .q (h.top a + slot i) = a2.readOperand .q (after q) o := by
    intro i lt o eq
    have lt' : i < h.pushes.length := lt
    rw [List.getElem?_map, List.getElem?_eq_getElem lt', Option.map_some, Option.some.injEq] at eq
    refine ⟨h.pushes[i], List.getElem_mem lt', eq, ?_⟩
    rw [heldAt i (size.symm ▸ lt)]
    simp only [values, xs, List.map_map, List.getElem_map, Function.comp_apply, pushValue, eq]
    rfl
  have whole : ∀ v : X86.Val, X86.Value.trunc .q v = v := fun v => BitVec.and_allOnes
  have topEq : h.top a - BitVec.ofNat 64 (8 * h.words) = saved.regs.get .rsp := by
    rw [out.rsp]
    simp [xs, Handler.words]
  refine ⟨saved, by rw [first, second, path]; rfl, topEq.symm, ?_, out.gs, ?_, out.live, ?_, ?_⟩
  · intro r ne
    rw [out.regs r ne, others2 r ne]
  · rw [out.rip, slices, Handler.save]
    simp only [stop, List.foldl_cons, atLoad]
  · intro q scratch frameWords
    rw [out.mem]
    have outside : ∀ (ws : Save.Words) (m : X86.Mem),
        (∀ w ∈ ws, Save.Separate q (h.top a + w.1)) →
        (Save.write (h.top a) m ws).readSize .q q = m.readSize .q q := by
      intro ws
      induction ws with
      | nil => intros; rfl
      | cons w ws ih =>
        intro m apart'
        rw [Save.write, ih _ (fun x hx => apart' x (.tail _ hx))]
        exact Save.preserved m q (h.top a) w.1 w.2 (apart' w (.head _))
    rw [outside _ _ (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      have lt := List.snd_lt_of_mem_zipIdx hv
      refine frameWords _ ?_
      simpa [xs, Handler.words] using lt)]
    exact keep_word _ _ _ _ scratch
  · intro i lt o eq
    obtain ⟨q, hq, same, got⟩ := valueAt i lt o eq
    refine got.trans ?_
    have free := (pushes q hq).2
    rw [same] at free
    cases o with
    | reg r high =>
      simp only [independent, Bool.and_eq_true, Bool.not_eq_true'] at free
      have other : r ≠ .rsp := of_decide_eq_true free.1
      simp only [_root_.X86.Cpu.readOperand, free.2, _root_.X86.Cpu.getReg, held,
        Bool.false_eq_true, ↓reduceIte, whole, others2 r other]
    | imm v => exact whole v
    | mem e =>
      change a2.mem.readSize .q (e.addr a2 (after q)) = _
      rw [scratchAt q hq e same]
      exact UserSegment.read_written ..

/-- Replay the entry, then any body that meets its frame obligation, then
the exit. Every register except RAX has its value from the trap. -/
theorem Handler.restores (h : Handler) (ok : h.Checked) (a : _root_.X86.Cpu)
    (live : a.stopped = false) (start : a.rip.toNat = h.store.pc) (stack : h.Stack a) :
    ∃ saved, run h.save a = some saved ∧ ∀ c count, h.Body a saved c count →
      ∃ z, run h.restore c = some z ∧
        ∀ r, z.regs.get r = if r = .rax then count else a.regs.get r := by
  obtain ⟨saved, path, savedRSP, savedRegs, savedGS, _, _, _, values⟩ := h.entered ok a live start stack
  obtain ⟨store, load, pushes, sources, scratchFree, loadFree, trampFree, apart, test, branch,
    pops, nodup, noStack, noArg, hasResult, short, cover, paired, frame, trampoline, pushStack,
    base1, index1, seg1, rel1, disp1, low, userSource, argSource, pushArg, base2, index2, seg2,
    rel2, disp2, popArg, popStack, straightSave, straightRestore⟩ := ok
  refine ⟨saved, path, ?_⟩
  intro c count body
  -- exit
  obtain ⟨_, fitTest, atBranch, fitBranch, straightExit⟩ := straightRestore
  rw [← atBranch] at fitBranch straightExit
  have step1 : ∃ t, run h.restore c = run (h.branch :: h.pops ++
      [h.frame, h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack]) t ∧
      t.regs = c.regs ∧ t.mem = c.mem ∧ t.gsBase = c.gsBase ∧ t.fsBase = c.fsBase ∧
      t.stopped = false ∧ t.rip = after h.test ∧ t.flags.zf = false := by
    refine ⟨_, run_one test body.pc body.live, ?_⟩
    simp only [_root_.X86.step, body.live, (opAt_decode test).2, Bool.false_eq_true, ↓reduceIte,
      next_eq body.pc, _root_.X86.wellFormed2, _root_.X86.Operand.isMem, Bool.and_false,
      Bool.not_false, Bool.not_true, _root_.X86.Cpu.readOperand, _root_.X86.Cpu.getReg]
    refine ⟨rfl, rfl, rfl, rfl, body.live, rfl, ?_⟩
    simp only [_root_.X86.Flags.logic, _root_.X86.Flags.fromResult, _root_.X86.Cpu.setFlags,
      _root_.X86.Cpu.setRip]
    have idem : ∀ v : X86.Val, X86.Value.trunc .b (X86.Value.trunc .b v) = X86.Value.trunc .b v :=
      fun v => by simp only [X86.Value.trunc, BitVec.and_assoc, BitVec.and_self]
    simp only [BitVec.and_self, idem]
    exact beq_false_of_ne fun e => body.success ((idem (c.regs.get .rax)).symm.trans e)
  obtain ⟨t, run1, regs1, mem1, gs1, fs1, live1, rip1, zf⟩ := step1
  have pcBranch : t.rip.toNat = h.branch.pc := by rw [rip1, after_nat fitTest, atBranch]
  obtain ⟨d, branchOp⟩ : ∃ d, opAt h.branch = some (.jcc .e d) := by
    split at branch
    · exact ⟨_, by assumption⟩
    · contradiction
  let u : _root_.X86.Cpu := { t with rip := after h.branch }
  have run2 : run (h.branch :: h.pops ++
      [h.frame, h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack]) t =
      run (h.pops ++
        [h.frame, h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack]) u := by
    rw [List.cons_append, run_one branchOp pcBranch live1]
    congr 1
    simp only [_root_.X86.step, live1, (opAt_decode branchOp).2, Bool.false_eq_true, ↓reduceIte,
      next_eq pcBranch, _root_.X86.Cc.eval, zf]
    rfl
  let ys := h.pops.map fun q => (q, target q)
  have popSlices : ys.map Prod.fst = h.pops := by simp [ys, Function.comp_def]
  have popRegs : ys.map Prod.snd = h.pops.map target := by simp [ys, Function.comp_def]
  have pc3 : u.rip.toNat = h.branch.pc + h.branch.bytes.length := after_nat fitBranch
  have split : ∀ (ps tail : List Binary.Slice) (pc : Nat), Straight pc (ps ++ tail) →
      Straight pc ps ∧ Straight (stop pc ps) tail := by
    intro ps tail
    induction ps with
    | nil => exact fun _ s => ⟨trivial, s⟩
    | cons q ps ih =>
      intro pc s
      exact ⟨⟨s.1, s.2.1, (ih _ s.2.2).1⟩, (ih _ s.2.2).2⟩
  obtain ⟨straightPops, straightTail⟩ := split _ _ _ straightExit
  obtain ⟨m, run3, popped⟩ := UserSegment.pops ys
    [h.frame, h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack]
    (by
      intro y hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      exact pops q hq)
    (popRegs ▸ nodup) (popRegs ▸ noStack) (by rw [popSlices]; exact straightPops) u live1 pc3
  rw [popSlices] at run3
  rw [popSlices] at popped
  rw [popRegs] at popped
  let rs := h.pops.map target
  have count_ : rs.length = h.pops.length := by simp [rs]
  have umem : u.mem = c.mem := mem1
  have ursp : u.regs.get .rsp = h.top a - BitVec.ofNat 64 (8 * h.words) := by
    change t.regs.get .rsp = _
    rw [regs1]
    exact body.rsp
  have restLt : h.rest < h.words := by unfold Handler.rest; omega
  have mrsp : m.regs.get .rsp = h.top a + slot h.rest := by
    rw [popped.rsp, ursp, count_, frame_addr _ short, Handler.rest]
    congr 2
    omega
  have loaded : ∀ j (hj : j < rs.length),
      m.regs.get rs[j] = c.mem.readSize .q (h.top a + slot (h.words - 1 - j)) := by
    intro j hj
    rw [popped.loaded j hj, umem, ursp, frame_addr _ (by omega)]
  obtain ⟨atFrame, fitFrame, atTramp, fitTramp, atPush, fitPush, atArg, fitArg, atPop, fitPop,
    atStack, fitStack, _⟩ := straightTail
  have pcm : m.rip.toNat = h.frame.pc := popped.rip.trans atFrame.symm
  rw [← atFrame] at fitFrame atTramp fitTramp atPush
  rw [← atFrame] at fitPush atArg fitArg atPop
  rw [← atFrame] at fitPop atStack fitStack
  rw [← atTramp] at fitTramp atPush fitPush atArg
  rw [← atTramp] at fitArg atPop fitPop atStack
  rw [← atTramp] at fitStack
  rw [← atPush] at fitPush atArg fitArg atPop
  rw [← atPush] at fitPop atStack fitStack
  rw [← atArg] at fitArg atPop fitPop atStack
  rw [← atArg] at fitStack
  rw [← atPop] at fitPop atStack fitStack
  rw [← atStack] at fitStack
  -- keep the kernel frame pointer, switch stacks
  let f1 : _root_.X86.Cpu := { m with
    regs := m.regs.set .rdi (m.regs.get .rsp), rip := after h.frame }
  have run4 : run (h.frame :: [h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack]) m =
      run [h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack] f1 := by
    rw [run_one frame pcm popped.live]
    congr 1
    simp only [_root_.X86.step, popped.live, (opAt_decode frame).2, Bool.false_eq_true,
      ↓reduceIte, next_eq pcm, _root_.X86.wellFormed2, _root_.X86.Operand.isMem, Bool.and_false,
      Bool.not_false, Bool.not_true]
    change ({ m with regs := m.regs.set .rdi (m.readOperand .q (after h.frame)
      (.reg .rsp false)), rip := after h.frame } : _root_.X86.Cpu) = f1
    rw [read_reg]
  have pcf1 : f1.rip.toNat = h.trampoline.pc := (after_nat fitFrame).trans atTramp.symm
  have mmem : m.mem = c.mem := popped.mem.trans umem
  let T := c.mem.readSize .q ((operand h.trampoline).addr c (after h.trampoline))
  have tramp : f1.mem.readSize .q ((operand h.trampoline).addr f1 (after h.trampoline)) = T := by
    rw [show f1.mem = c.mem from mmem, addr_absolute trampFree (s := f1) (t := c)
      (popped.gs.trans gs1) (popped.fs.trans fs1)]
  let f2 : _root_.X86.Cpu := { f1 with
    regs := f1.regs.set .rsp T, rip := after h.trampoline }
  have run5 : run [h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack] f1 =
      run [h.pushStack, h.pushArg, h.popArg, h.popStack] f2 := by
    rw [load_step trampoline pcf1 popped.live, tramp]
  have pcf2 : f2.rip.toNat = h.pushStack.pc := (after_nat fitTramp).trans atPush.symm
  have rdi2 : f2.regs.get .rdi = h.top a + slot h.rest := by
    change ((m.regs.set .rdi (m.regs.get .rsp)).set .rsp T).get .rdi = _
    rw [X86.Regs.get_set_ne _ _ _ _ (by decide), X86.Regs.get_set_same, mrsp]
  have based : ∀ (e : Ea), e.base = some .rdi → e.index = none → e.seg = none →
      e.ripRel = false → ∀ (s : _root_.X86.Cpu) (nr : X86.Val),
      e.addr s nr = s.regs.get .rdi + e.disp := by
    intro e eb ei es er s nr
    rw [_root_.X86.Ea.addr_eq_segBase_add, es, _root_.X86.Cpu.segBase_none]
    simp only [_root_.X86.Ea.offset, er, eb, ei, Bool.false_eq_true, ↓reduceIte]
    exact (BitVec.zero_add _).trans (congrArg (· + e.disp) (BitVec.add_zero _))
  have userLt : h.userStack < h.words := Nat.lt_trans low restLt
  have userAddr : (h.top a + slot h.rest) + (operand h.pushStack).disp =
      h.top a + slot h.userStack := by
    have parts : 8 * (h.rest + 1) = 8 * (h.userStack + 1) + 8 * (h.rest - h.userStack) := by
      omega
    rw [disp1, slot, slot, BitVec.add_assoc, parts, BitVec.ofNat_add, BitVec.neg_add,
      BitVec.sub_add_cancel]
  let v := c.mem.readSize .q (h.top a + slot h.userStack)
  let f3 : _root_.X86.Cpu := { f2 with
    regs := f2.regs.set .rsp (T - 8), mem := c.mem.writeSize .q (T - 8) v, rip := after h.pushStack }
  have run6 : run [h.pushStack, h.pushArg, h.popArg, h.popStack] f2 =
      run [h.pushArg, h.popArg, h.popStack] f3 := by
    rw [push_step pushStack pcf2 popped.live]
    have sp : f2.regs.get .rsp = T := X86.Regs.get_set_same f1.regs .rsp T
    rw [sp, based _ base1 index1 seg1 rel1, rdi2, userAddr, show f2.mem = c.mem from mmem]
  have pcf3 : f3.rip.toNat = h.pushArg.pc := (after_nat fitPush).trans atArg.symm
  have rdi3 : f3.regs.get .rdi = h.top a + slot h.rest :=
    (X86.Regs.get_set_ne _ _ _ _ (by decide)).trans rdi2
  let w := c.mem.readSize .q (h.top a + slot h.rest)
  have clear : Save.Separate (h.top a + slot h.rest) (T - 8) :=
    ⟨body.apart.2, body.apart.1⟩
  let f4 : _root_.X86.Cpu := { f3 with
    regs := f3.regs.set .rsp (T - 8 - 8), mem := f3.mem.writeSize .q (T - 8 - 8) w
    rip := after h.pushArg }
  have run7 : run [h.pushArg, h.popArg, h.popStack] f3 = run [h.popArg, h.popStack] f4 := by
    rw [push_step pushArg pcf3 popped.live]
    have sp : f3.regs.get .rsp = T - 8 := X86.Regs.get_set_same f2.regs .rsp (T - 8)
    have read : f3.mem.readSize .q (h.top a + slot h.rest) = w := keep_word _ _ _ _ clear
    have addr : f3.regs.get .rdi + (operand h.pushArg).disp = h.top a + slot h.rest := by
      rw [rdi3, disp2]
      exact BitVec.add_zero _
    rw [sp, based _ base2 index2 seg2 rel2, addr, read]
  have pcf4 : f4.rip.toNat = h.popArg.pc := (after_nat fitArg).trans atPop.symm
  let f5 : _root_.X86.Cpu := { f4 with
    regs := (f4.regs.set .rsp (T - 8)).set .rdi w, rip := after h.popArg }
  have run8 : run [h.popArg, h.popStack] f4 = run [h.popStack] f5 := by
    rw [pop_step popArg pcf4 popped.live]
    have sp : f4.regs.get .rsp = T - 8 - 8 :=
      X86.Regs.get_set_same f3.regs .rsp (T - 8 - 8)
    have read : f4.mem.readSize .q (T - 8 - 8) = w := UserSegment.read_written ..
    rw [sp, read, BitVec.sub_add_cancel]
  have pcf5 : f5.rip.toNat = h.popStack.pc := (after_nat fitPop).trans atStack.symm
  have sp5 : f5.regs.get .rsp = T - 8 := by
    change ((f4.regs.set .rsp (T - 8)).set .rdi w).get .rsp = _
    rw [X86.Regs.get_set_ne _ _ _ _ (by decide), X86.Regs.get_set_same]
  have read5 : f5.mem.readSize .q (T - 8) = v := by
    change ((c.mem.writeSize .q (T - 8) v).writeSize .q (T - 8 - 8) w).readSize .q (T - 8) = v
    rw [keep_word _ _ _ _ (below T), UserSegment.read_written]
  let z : _root_.X86.Cpu := { f5 with
    regs := (f5.regs.set .rsp (T - 8 + 8)).set .rsp v, rip := after h.popStack }
  have run9 : run [h.popStack] f5 = some z := by
    rw [pop_step popStack pcf5 popped.live, sp5, read5]
    rfl
  refine ⟨z, ?_, ?_⟩
  · rw [run1, run2, run3, run4, run5, run6, run7, run8, run9]
  -- every register
  have resultGe : h.rest < h.result := by
    have := List.idxOf_lt_length_of_mem hasResult
    rw [show (h.pops.map target).length = h.pops.length from count_] at this
    unfold Handler.result Handler.rest
    omega
  have kernel : ∀ i < h.words, i ≠ h.result → ∀ o, (h.pushes.map source)[i]? = some o →
      c.mem.readSize .q (h.top a + slot i) = held a o := by
    intro i lt ne o eq
    rw [body.kept i lt ne]
    exact values i lt o eq
  have user : v = a.regs.get .rsp :=
    kernel h.userStack userLt (by omega) _ userSource
  have arg : w = a.regs.get .rdi := kernel h.rest restLt (by omega) _ argSource
  intro r
  by_cases isStack : r = .rsp
  · subst r
    rw [ite_eq_right (by decide), ← user]
    exact X86.Regs.get_set_same (f5.regs.set .rsp (T - 8 + 8)) .rsp v
  have zr : z.regs.get r = f5.regs.get r := by
    change ((f5.regs.set .rsp (T - 8 + 8)).set .rsp v).get r = _
    rw [X86.Regs.get_set_ne _ _ _ _ (Ne.symm isStack), X86.Regs.get_set_ne _ _ _ _ (Ne.symm isStack)]
  by_cases isArg : r = .rdi
  · subst r
    rw [zr, ite_eq_right (by decide), ← arg]
    exact X86.Regs.get_set_same (f4.regs.set .rsp (T - 8)) .rdi w
  have member : r ∈ rs := by
    rcases cover r (mem_registers r) with h' | h' | h'
    · exact absurd h' isStack
    · exact absurd h' isArg
    · exact h'
  have keep : z.regs.get r = m.regs.get r := by
    rw [zr]
    change ((f4.regs.set .rsp (T - 8)).set .rdi w).get r = _
    rw [X86.Regs.get_set_ne _ _ _ _ (Ne.symm isArg), X86.Regs.get_set_ne _ _ _ _ (Ne.symm isStack)]
    change ((((m.regs.set .rdi (m.regs.get .rsp)).set .rsp T).set .rsp (T - 8)).set .rsp
      (T - 8 - 8)).get r = _
    rw [X86.Regs.get_set_ne _ _ _ _ (Ne.symm isStack),
      X86.Regs.get_set_ne _ _ _ _ (Ne.symm isStack),
      X86.Regs.get_set_ne _ _ _ _ (Ne.symm isStack), X86.Regs.get_set_ne _ _ _ _ (Ne.symm isArg)]
  have hj : rs.idxOf r < rs.length := List.idxOf_lt_length_of_mem member
  have at_ : rs[rs.idxOf r] = r := List.getElem_idxOf hj
  have value := loaded _ hj
  rw [at_] at value
  rw [keep, value]
  by_cases isResult : r = .rax
  · subst r
    rw [ite_eq_left rfl]
    exact body.value
  rw [ite_eq_right isResult]
  have jlt : rs.idxOf r < h.pops.length := count_ ▸ hj
  have distinct : h.words - 1 - rs.idxOf r ≠ h.result := by
    intro eq
    have other := List.idxOf_lt_length_of_mem hasResult
    rw [show (h.pops.map target).length = h.pops.length from count_] at other
    unfold Handler.result at eq
    have same : rs.idxOf r = rs.idxOf .rax := by
      change _ = (h.pops.map target).idxOf .rax
      omega
    have back : rs[rs.idxOf .rax]'(List.idxOf_lt_length_of_mem hasResult) = .rax :=
      List.getElem_idxOf _
    simp only [← same, at_] at back
    exact isResult back
  have pair := paired _ jlt (by
    rw [show (h.pops.map target)[rs.idxOf r]? = some r from
      (List.getElem?_eq_getElem hj).trans (congrArg some at_)]
    exact fun eq => isResult (Option.some.inj eq))
  rw [show (h.pops.map target)[rs.idxOf r]? = some r from
    (List.getElem?_eq_getElem hj).trans (congrArg some at_), Option.map_some] at pair
  exact kernel _ (by omega) distinct _ pair

namespace Handler

/-- The GS-base exchange, which changes no register in this frame. -/
def swapgs : List UInt8 := [0x0f, 0x01, 0xf8]

/-- Every handler byte outside the body: both sequences and the two gaps
next to the landing instruction and SYSRET. -/
def cuts (h : Handler) (l : Layout) : List Binary.Slice :=
  ⟨l.entry + 4, swapgs⟩ ::
    ⟨stop h.test.pc h.restore, swapgs ++ List.replicate 7 0x90⟩ :: (h.save ++ h.restore)

def Placed (h : Handler) (l : Layout) : Prop :=
  h.store.pc = l.entry + 7 ∧ stop h.test.pc h.restore + 10 = l.leave ∧
  ∀ q ∈ h.cuts l, TranslatedBlock.Maps l.space.kernel (fun _ => none)
    (BitVec.ofNat 64 q.pc).toNat (l.phys q.pc) q.bytes.length

def Text (h : Handler) (l : Layout) (ram : PhysicalMemory) : Prop :=
  ∀ q ∈ h.cuts l, Image.fetch ram (l.phys q.pc) q.bytes.length = q.bytes

open Solver.Binary.Artifact in
theorem loaded {h : Handler} {l : Layout} {f : File} {pi : Image.Image} {r : Solver.Binary.Artifact.Mapping}
    (phys : Image.parse f.bytes true = some pi) (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (bytes : ∀ q ∈ h.cuts l, r.base ≤ l.phys q.pc ∧
      l.phys q.pc + q.bytes.length ≤ r.base + r.len ∧
      f.slice (r.off + (l.phys q.pc - r.base)) q.bytes.length = q.bytes) :
    ∀ before, h.Text l (Image.load pi before) := by
  intro before q hq
  obtain ⟨low, high, slice⟩ := bytes q hq
  exact (fetch_slice pv pm (Image.load_loaded (Image.parse_check phys) before) low high).trans slice

/-- Kernel state just after the entry's GS exchange. Data memory and the
GS base are arbitrary; registers are those left by the trap. -/
def start (h : Handler) (b : Arch.X86.State) (data : X86.Mem) (gs : X86.Val) : _root_.X86.Cpu :=
  { (Arch.X86.syscall b).isa with
    rip := BitVec.ofNat 64 h.store.pc, mem := data, gsBase := gs, ms := none }

end Handler

/-! ### The decoded handler body

The instructions between the register save and the test run on symbolic
values: caller registers, constants, kernel stack words and kernel data words
which are fixed before entry. One soundness theorem covers every instruction
form. The proposed slices are checked by computation. Two calls leave this
code, the system call service and the exit work; each is only assumed to
return under the calling convention. STI and CLI change RFLAGS.IF, which this
register replay does not carry, so they only advance RIP. -/

namespace Dispatch

/-- A kernel data word: at a GS offset, or at an offset from the pointer held
at a GS offset. -/
inductive Addr where
  | gs (off : X86.Val)
  | via (pointer off : X86.Val)
  | abs (addr : X86.Val)
  deriving DecidableEq

/-- Stack word `n` counts up from a base below the saved register frame. -/
inductive Term where
  | reg (r : GPR)
  | lit (v : X86.Val)
  | stack (n : Nat)
  | cell (a : Addr)
  | part (t : Term) (byte : Nat) (size : X86.Size)
  | count
  deriving DecidableEq

structure Env where
  regs : X86.Regs
  mem : X86.Mem
  gs : X86.Val
  base : X86.Val
  count : X86.Val

def Env.slot (e : Env) (n : Nat) : X86.Val := e.base + BitVec.ofNat 64 (8 * n)

def Env.loc (e : Env) : Addr → X86.Val
  | .gs off => e.gs + off
  | .via pointer off => e.mem.readSize .q (e.gs + pointer) + off
  | .abs addr => addr

def Env.eval (e : Env) : Term → X86.Val
  | .reg r => e.regs.get r
  | .lit v => v
  | .stack n => e.slot n
  | .cell a => e.mem.readSize .q (e.loc a)
  | .part t byte size => X86.Value.trunc size (e.eval t >>> (8 * byte))
  | .count => e.count

/-- Conditions on the state before entry which the replay may use. -/
structure Facts where
  data : List (Addr × Option X86.Val)
  zero : List (Term × X86.Val)
  below : List (Term × X86.Val)
  words : Nat

structure Sound (e : Env) (f : Facts) : Prop where
  known : ∀ d ∈ f.data, ∀ v, d.2 = some v → e.mem.readSize .q (e.loc d.1) = v
  apart : ∀ d ∈ f.data, ∀ n < f.words, Save.Separate (e.loc d.1) (e.slot n)
  zero : ∀ z ∈ f.zero, e.eval z.1 &&& z.2 = 0
  below : ∀ b ∈ f.below, (e.eval b.1).toNat < b.2.toNat
  small : f.words ≤ 2^32

structure Sym where
  pc : X86.Val
  regs : List (GPR × Option Term)
  cells : List (Nat × Term)
  zf : Option Bool := none
  cf : Option Bool := none
  sf : Option Bool := none
  of : Option Bool := none

def Sym.get (σ : Sym) (r : GPR) : Option Term :=
  match σ.regs.find? (fun p => decide (p.1 = r)) with
  | some p => p.2
  | none => some (.reg r)

def Sym.set (σ : Sym) (r : GPR) (t : Option Term) : Sym := { σ with regs := (r, t) :: σ.regs }

def Sym.cell (σ : Sym) (n : Nat) : Option Term :=
  (σ.cells.find? (fun p => decide (p.1 = n))).map Prod.snd

def cut (t : Term) (byte : Nat) (size : X86.Size) : Term :=
  match t with
  | .lit v => .lit (X86.Value.trunc size (v >>> (8 * byte)))
  | .part _ _ s => if byte = 0 ∧ s.bytes ≤ size.bytes then t else .part t byte size
  | _ => if byte = 0 ∧ size = .q then t else .part t byte size

inductive Loc where
  | stack (n byte : Nat)
  | data (a : Addr)

def Env.place (e : Env) : Loc → X86.Val
  | .stack n byte => e.slot n + BitVec.ofNat 64 byte
  | .data a => e.loc a

def Sym.at (σ : Sym) (ea : Ea) (nr : X86.Val) : Option Loc :=
  match ea.index, ea.base with
  | some _, _ => none
  | none, none =>
    if ea.seg = some .gs then
      some (.data (.gs (if ea.ripRel then nr + ea.disp else ea.disp)))
    else if ea.seg = none ∧ ea.ripRel = false then some (.data (.abs ea.disp))
    else none
  | none, some r =>
    if ea.seg = none ∧ ea.ripRel = false then
      match σ.get r with
      | some (.stack n) => some (.stack (n + ea.disp.toNat / 8) (ea.disp.toNat % 8))
      | some (.cell (.gs pointer)) => some (.data (.via pointer ea.disp))
      | _ => none
    else none

def narrow (size : X86.Size) (byte : Nat) : Bool :=
  (size = .q ∧ byte = 0) ∨ (size = .d ∧ byte = 0) ∨ (size = .w ∧ byte ≤ 1) ∨
    (size = .b ∧ byte = 0)

def load (f : Facts) (σ : Sym) (size : X86.Size) : Loc → Option Term
  | .stack n byte =>
    if narrow size byte then (σ.cell n).map (cut · byte size) else none
  | .data a =>
    if narrow size 0 then
      (f.data.find? (fun d => decide (d.1 = a))).map fun d =>
        cut ((d.2.map Term.lit).getD (.cell a)) 0 size
    else none

def operandValue (f : Facts) (σ : Sym) (size : X86.Size) (nr : X86.Val) : Operand → Option Term
  | .reg r false => (σ.get r).map (cut · 0 size)
  | .reg _ true => none
  | .imm v => some (.lit (X86.Value.trunc size v))
  | .mem ea => (σ.at ea nr).bind (load f σ size)

def put (σ : Sym) (size : X86.Size) (r : GPR) (t : Term) : Option Sym :=
  match size with
  | .q => some (σ.set r (some t))
  | .d => some (σ.set r (some (cut t 0 .d)))
  | .b =>
    match σ.get r, t with
    | some (.lit old), .lit v => some (σ.set r (some (.lit (X86.Value.writeView .b old v))))
    | _, _ => some (σ.set r none)
  | .w => none

def storeSym (f : Facts) (σ : Sym) (n : Nat) (t : Term) : Option Sym :=
  if n < f.words then some { σ with cells := (n, t) :: σ.cells } else none

def known (σ : Sym) (x : X86.Flags) : Sym :=
  { σ with zf := some x.zf, cf := some x.cf, sf := some x.sf, of := some x.of }

def unknown (σ : Sym) : Sym := { σ with zf := none, cf := none, sf := none, of := none }

def compare (f : Facts) (σ : Sym) (size : X86.Size) (a b : Term) : Sym :=
  match a, b with
  | .lit x, .lit y => known σ (X86.Flags.sub size x y {})
  | _, _ =>
    if a = b then { σ with zf := some true, cf := some false, sf := some false, of := some false }
    else match b with
      | .lit limit =>
        if size = .q ∧ (a, limit) ∈ f.below then
          { unknown σ with zf := some false, cf := some true }
        else unknown σ
      | _ => unknown σ

def test (f : Facts) (σ : Sym) (size : X86.Size) (a b : Term) : Sym :=
  match a, b with
  | .lit x, .lit y => known σ (X86.Flags.logic size (X86.Value.trunc size (x &&& y)) false {})
  | _, .lit mask =>
    if (a, mask) ∈ f.zero then { unknown σ with zf := some true, cf := some false }
    else unknown σ
  | _, _ => unknown σ

def condition (σ : Sym) : X86.Cc → Option Bool
  | .b => σ.cf
  | .ae => σ.cf.map (!·)
  | .e => σ.zf
  | .ne => σ.zf.map (!·)
  | .a => σ.cf.bind fun c => σ.zf.map fun z => !c && !z
  | .le => σ.zf.bind fun z => σ.sf.bind fun s => σ.of.map fun o => z || (s != o)
  | .g => σ.zf.bind fun z => σ.sf.bind fun s => σ.of.map fun o => !z && (s == o)
  | _ => none

/-- A legal branch target, or no successor. -/
def jump (σ : Sym) (target : X86.Val) : Option Sym :=
  if _root_.X86.canonical target then some { σ with pc := target } else none

def binary (f : Facts) (σ : Sym) (k : _root_.X86.BinKind) (size : X86.Size) (nr : X86.Val)
    (dst src : Operand) : Option Sym :=
  if _root_.X86.wellFormed2 dst src = false then none else
  -- XOR of a register with itself does not read its value.
  if k = .xor ∧ dst = src then
    match dst with
    | .reg r false => (put (unknown σ) size r (.lit 0)).map ({ · with pc := nr })
    | _ => none
  else
  (operandValue f σ size nr dst).bind fun a =>
  (operandValue f σ size nr src).bind fun b =>
  match k, dst with
  | .cmp, _ => some { compare f σ size a b with pc := nr }
  | .test, _ => some { test f σ size a b with pc := nr }
  | .sbb, .reg r false =>
    if a = b then
      σ.cf.bind fun c =>
        (put (unknown σ) size r
          (.lit (X86.Value.trunc size (if c then -1 else 0)))).map ({ · with pc := nr })
    else none
  | .and, .reg r false =>
    match a, b with
    | .lit x, .lit y =>
      (put (unknown σ) size r (.lit (X86.Value.trunc size (x &&& y)))).map ({ · with pc := nr })
    | _, _ => none
  | _, _ => none

/-- The instruction forms the replay supports. -/
inductive Kind where
  | endbr
  | nop (operand : Option Operand)
  | movR (size : X86.Size) (r : GPR) (src : Operand)
  | movM (ea : Ea) (r : GPR)
  | movzx (r : GPR) (src : Operand)
  | movsx (r : GPR) (src : Operand)
  | bin (k : _root_.X86.BinKind) (size : X86.Size) (dst src : Operand)
  | setcc (c : X86.Cc) (r : GPR)
  | push (r : GPR)
  | pop (r : GPR)
  | call (d : X86.Val)
  | ret
  | jmp (d : X86.Val)
  | jcc (c : X86.Cc) (d : X86.Val)

def Kind.op : Kind → Op
  | .endbr => .endbr64
  | .nop o => .nop o
  | .movR size r src => .mov size (.reg r false) src
  | .movM ea r => .mov .q (.mem ea) (.reg r false)
  | .movzx r src => .movx .zero .d .w r src
  | .movsx r src => .movx .sign .q .d r src
  | .bin k size dst src => .bin k size dst src
  | .setcc c r => .setcc c (.reg r false)
  | .push r => .push .q (.reg r false)
  | .pop r => .pop .q (.reg r false)
  | .call d => .call (.rel d)
  | .ret => .ret
  | .jmp d => .jmp (.rel d)
  | .jcc c d => .jcc c d

/-- A proposal only: `symStep` accepts it when it rebuilds the instruction. -/
def classify : Op → Option Kind
  | .endbr64 => some .endbr
  | .nop o => some (.nop o)
  | .mov size (.reg r _) src => some (.movR size r src)
  | .mov _ (.mem ea) (.reg r _) => some (.movM ea r)
  | .movx .zero _ _ r src => some (.movzx r src)
  | .movx .sign _ _ r src => some (.movsx r src)
  | .bin k size dst src => some (.bin k size dst src)
  | .setcc c (.reg r _) => some (.setcc c r)
  | .push _ (.reg r _) => some (.push r)
  | .pop _ (.reg r _) => some (.pop r)
  | .call (.rel d) => some (.call d)
  | .ret => some .ret
  | .jmp (.rel d) => some (.jmp d)
  | .jcc c d => some (.jcc c d)
  | _ => none

def exec1 (f : Facts) (σ : Sym) (kind : Kind) (nr : X86.Val) : Option Sym :=
  match kind with
  | .endbr => some { σ with pc := nr }
  | .nop _ => some { σ with pc := nr }
  | .movR size r src =>
    (operandValue f σ size nr src).bind fun t => (put σ size r t).map ({ · with pc := nr })
  | .movM ea r =>
    (σ.at ea nr).bind fun
      | .stack n 0 => (σ.get r).bind fun t => (storeSym f σ n t).map ({ · with pc := nr })
      | _ => none
  | .movzx r src =>
    (operandValue f σ .w nr src).bind fun t => (put σ .d r t).map ({ · with pc := nr })
  | .movsx r src =>
    (operandValue f σ .d nr src).bind fun
      | .lit v => (put σ .q r (.lit (X86.Value.sext .d v))).map ({ · with pc := nr })
      | _ => none
  | .bin k size dst src => binary f σ k size nr dst src
  | .setcc c r =>
    (condition σ c).bind fun v =>
      (put σ .b r (.lit (if v then 1 else 0))).map ({ · with pc := nr })
  | .push r =>
    (σ.get .rsp).bind fun
      | .stack (n+1) => (σ.get r).bind fun t =>
          (storeSym f σ n t).map fun u => { u.set .rsp (some (.stack n)) with pc := nr }
      | _ => none
  | .pop r =>
    (σ.get .rsp).bind fun
      | .stack n => (σ.cell n).map fun t =>
          { (σ.set .rsp (some (.stack (n+1)))).set r (some t) with pc := nr }
      | _ => none
  | .call d =>
    (σ.get .rsp).bind fun
      | .stack (n+1) => (storeSym f σ n (.lit nr)).bind fun u =>
          jump (u.set .rsp (some (.stack n))) (nr + d)
      | _ => none
  | .ret =>
    (σ.get .rsp).bind fun
      | .stack n => (σ.cell n).bind fun
          | .lit target => jump (σ.set .rsp (some (.stack (n+1)))) target
          | _ => none
      | _ => none
  | .jmp d => jump σ (nr + d)
  | .jcc c d =>
    (condition σ c).bind fun v => if v then jump σ (nr + d) else some { σ with pc := nr }

def masked (q : Binary.Slice) : Bool := q.bytes = [0xfa] ∨ q.bytes = [0xfb]

def symStep (f : Facts) (σ : Sym) (q : Binary.Slice) : Option Sym :=
  if σ.pc.toNat = q.pc then
    if masked q then some { σ with pc := σ.pc + 1 }
    else (opAt q).bind fun op => (classify op).bind fun k =>
      if op = k.op then exec1 f σ k (σ.pc + BitVec.ofNat 64 q.bytes.length) else none
  else none

def symRun (f : Facts) : List Binary.Slice → Sym → Option Sym
  | [], σ => some σ
  | q :: qs, σ => (symStep f σ q).bind (symRun f qs)

def kstep (q : Binary.Slice) (a : _root_.X86.Cpu) : Option _root_.X86.Cpu :=
  if a.rip.toNat = q.pc ∧ a.stopped = false then
    if masked q then some { a with rip := a.rip + 1 }
    else match Binary.decode q.bytes with
      | some (.user op) => some (_root_.X86.step op a)
      | _ => none
  else none

def exec : List Binary.Slice → _root_.X86.Cpu → Option _root_.X86.Cpu
  | [], a => some a
  | q :: qs, a => (kstep q a).bind (exec qs)

structure Models (e : Env) (f : Facts) (σ : Sym) (a : _root_.X86.Cpu) : Prop where
  pc : a.rip = σ.pc
  live : a.stopped = false
  gs : a.gsBase = e.gs
  regs : ∀ r t, σ.get r = some t → a.regs.get r = e.eval t
  cells : ∀ n t, σ.cell n = some t → n < f.words ∧ a.mem.readSize .q (e.slot n) = e.eval t
  data : ∀ d ∈ f.data, a.mem.readSize .q (e.loc d.1) = e.mem.readSize .q (e.loc d.1)
  zf : ∀ v, σ.zf = some v → a.flags.zf = v
  cf : ∀ v, σ.cf = some v → a.flags.cf = v
  sf : ∀ v, σ.sf = some v → a.flags.sf = v
  of : ∀ v, σ.of = some v → a.flags.of = v

theorem slots_apart (base : X86.Val) {n m : Nat} (hn : n < 2^32) (hm : m < 2^32) (ne : n ≠ m) :
    Save.Separate (base + BitVec.ofNat 64 (8 * n)) (base + BitVec.ofNat 64 (8 * m)) := by
  unfold Save.Separate
  constructor <;> bv_omega

theorem read_part (m : X86.Mem) (a : X86.Val) (size : X86.Size) (byte : Nat)
    (ok : narrow size byte = true) :
    m.readSize size (a + BitVec.ofNat 64 byte) =
      X86.Value.trunc size (m.readSize .q a >>> (8 * byte)) := by
  have cases : (size = .q ∧ byte = 0) ∨ (size = .d ∧ byte = 0) ∨ (size = .w ∧ byte = 0) ∨
      (size = .w ∧ byte = 1) ∨ (size = .b ∧ byte = 0) := by
    simp only [narrow, decide_eq_true_eq] at ok
    rcases ok with h | h | ⟨h, le⟩ | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with rfl | rfl
      · exact .inr (.inr (.inl ⟨h, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨h, rfl⟩)))
    · exact .inr (.inr (.inr (.inr h)))
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a, Nat.mul_zero,
      BitVec.ushiftRight_zero]
    exact (BitVec.and_allOnes (x := m.readSize .q a)).symm
  all_goals
    simp only [X86.Mem.readSize, show X86.Size.q.bytes = 8 by rfl, show X86.Size.d.bytes = 4 by rfl,
      show X86.Size.w.bytes = 2 by rfl, show X86.Size.b.bytes = 1 by rfl, X86.Mem.readN,
      X86.Value.trunc, show X86.Size.b.mask = (BitVec.allOnes 8).setWidth 64 by rfl,
      show X86.Size.d.mask = (BitVec.allOnes 32).setWidth 64 by rfl,
      show X86.Size.w.mask = (BitVec.allOnes 16).setWidth 64 by rfl, BitVec.add_assoc, Nat.mul_zero, BitVec.ushiftRight_zero,
      show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a,
      show (1 : BitVec 64) + 1 = 2 from rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    have range : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
        (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega
    rcases range with h | h | h | h | h | h | h | h <;>
      simp (disch := omega) [decide_eq_true, decide_eq_false]

theorem Env.eval_cut (e : Env) (t : Term) (byte : Nat) (size : X86.Size) :
    e.eval (cut t byte size) = X86.Value.trunc size (e.eval t >>> (8 * byte)) := by
  have whole (v : X86.Val) (z : byte = 0 ∧ size = .q) :
      v = X86.Value.trunc size (v >>> (8 * byte)) := by
    obtain ⟨rfl, rfl⟩ := z
    exact (BitVec.and_allOnes (x := v)).symm
  unfold cut
  split
  · rfl
  · rename_i u k s
    split
    · rename_i h
      obtain ⟨rfl, le⟩ := h
      have masks : s.mask &&& size.mask = s.mask := by
        cases s <;> cases size <;> first | rfl | (exact absurd le (by decide))
      simp only [Env.eval, X86.Value.trunc, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.and_assoc,
        masks]
    · rfl
  · split
    · exact whole _ ‹_›
    · rfl

theorem get_set (σ : Sym) (r r' : GPR) (t : Option Term) :
    (σ.set r t).get r' = if r = r' then t else σ.get r' := by
  by_cases h : r = r' <;> simp [Sym.get, Sym.set, h]

section
variable {e : Env} {f : Facts} {σ σ' : Sym} {a : _root_.X86.Cpu}

theorem Models.setReg (m : Models e f σ a) (r : GPR) (ot : Option Term) (v : X86.Val)
    (value : ∀ t, ot = some t → v = e.eval t) :
    Models e f (σ.set r ot) { a with regs := a.regs.set r v } := by
  refine ⟨m.pc, m.live, m.gs, fun r' t h => ?_, m.cells, m.data, m.zf, m.cf, m.sf, m.of⟩
  rw [get_set] at h
  change (a.regs.set r v).get r' = _
  split at h
  · subst r'
    rw [X86.Regs.get_set_same]
    exact value t h
  · rename_i ne
    rw [X86.Regs.get_set_ne _ _ _ _ ne]
    exact m.regs r' t h

theorem Models.setPC (m : Models e f σ a) (pc : X86.Val) :
    Models e f { σ with pc := pc } { a with rip := pc } :=
  ⟨rfl, m.live, m.gs, m.regs, m.cells, m.data, m.zf, m.cf, m.sf, m.of⟩

/-- The oracle only supplies undefined flag bits. -/
theorem Models.undefined (m : Models e f σ a) : Models e f σ a.undefBit.2 :=
  ⟨m.pc, m.live, m.gs, m.regs, m.cells, m.data, m.zf, m.cf, m.sf, m.of⟩

theorem Models.unknown (m : Models e f σ a) (x : X86.Flags) :
    Models e f (Dispatch.unknown σ) { a with flags := x } :=
  ⟨m.pc, m.live, m.gs, m.regs, m.cells, m.data, fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem Models.known (m : Models e f σ a) (x : X86.Flags) :
    Models e f (Dispatch.known σ x) { a with flags := x } :=
  ⟨m.pc, m.live, m.gs, m.regs, m.cells, m.data, fun _ h => Option.some.inj h,
    fun _ h => Option.some.inj h, fun _ h => Option.some.inj h, fun _ h => Option.some.inj h⟩

theorem Models.store (m : Models e f σ a) (sound : Sound e f) {n : Nat} {t : Term} {v : X86.Val}
    (value : v = e.eval t) (done : storeSym f σ n t = some σ') :
    Models e f σ' { a with mem := a.mem.writeSize .q (e.slot n) v } := by
  unfold storeSym at done
  split at done <;> try contradiction
  rename_i bound
  cases done
  have small := sound.small
  refine ⟨m.pc, m.live, m.gs, m.regs, fun k u h => ?_, fun d hd => ?_, m.zf, m.cf, m.sf, m.of⟩
  · change Sym.cell { σ with cells := (n, t) :: σ.cells } k = some u at h
    by_cases eq : n = k
    · subst k
      simp only [Sym.cell, List.find?_cons_of_pos, decide_true, Option.map_some,
        Option.some.injEq] at h
      subst u
      exact ⟨bound, (UserSegment.read_written ..).trans value⟩
    · have old : σ.cell k = some u := by
        simpa only [Sym.cell, List.find?_cons_of_neg, decide_eq_true_eq, eq, not_false_eq_true]
          using h
      obtain ⟨lt, read⟩ := m.cells k u old
      refine ⟨lt, Eq.trans ?_ read⟩
      have apart := slots_apart e.base (n := k) (m := n) (by omega) (by omega) (Ne.symm eq)
      exact keep_word _ _ _ _ apart
  · refine Eq.trans ?_ (m.data d hd)
    exact keep_word _ _ _ _ (sound.apart d hd n bound)

theorem address {ea : Ea} {nr : X86.Val} {l : Loc} (m : Models e f σ a)
    (found : σ.at ea nr = some l) : ea.addr a nr = e.place l := by
  rw [_root_.X86.Ea.addr_eq_segBase_add]
  unfold Sym.at at found
  split at found <;> try contradiction
  · rename_i index base
    split at found
    · rename_i seg
      cases found
      rw [seg, _root_.X86.Cpu.segBase_gs, m.gs]
      simp only [_root_.X86.Ea.offset, index, base]
      cases h : ea.ripRel <;> simp [Env.place, Env.loc]
    · split at found <;> try contradiction
      rename_i plain
      cases found
      rw [plain.1, _root_.X86.Cpu.segBase_none]
      simp [_root_.X86.Ea.offset, plain.2, base, index, Env.place, Env.loc]
  · rename_i r index base
    split at found <;> try contradiction
    rename_i plain
    have offset : a.segBase ea.seg + ea.offset a nr = a.regs.get r + ea.disp := by
      rw [plain.1, _root_.X86.Cpu.segBase_none]
      simp [_root_.X86.Ea.offset, plain.2, base, index]
    rw [offset]
    split at found <;> try contradiction
    · rename_i n hit
      cases found
      rw [m.regs r _ hit]
      simp only [Env.eval, Env.place, Env.slot]
      have split : ea.disp = BitVec.ofNat 64 (8 * (ea.disp.toNat / 8)) +
          BitVec.ofNat 64 (ea.disp.toNat % 8) := by
        rw [← BitVec.ofNat_add, Nat.div_add_mod, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      conv => lhs; rw [split]
      rw [Nat.mul_add, BitVec.ofNat_add]
      simp only [BitVec.add_assoc]
    · rename_i pointer hit
      cases found
      rw [m.regs r _ hit]
      rfl

theorem load_sound {size : X86.Size} {l : Loc} {t : Term} (m : Models e f σ a) (sound : Sound e f)
    (done : load f σ size l = some t) : a.mem.readSize size (e.place l) = e.eval t := by
  cases l with
  | stack n byte =>
    simp only [load] at done
    split at done <;> try contradiction
    rename_i ok
    rw [Option.map_eq_some_iff] at done
    obtain ⟨u, hit, rfl⟩ := done
    rw [Env.place, read_part _ _ _ _ ok, (m.cells n u hit).2, Env.eval_cut]
  | data d =>
    simp only [load] at done
    split at done <;> try contradiction
    rename_i ok
    rw [Option.map_eq_some_iff] at done
    obtain ⟨x, hit, rfl⟩ := done
    have member := List.mem_of_find?_eq_some hit
    have name : x.1 = d := by simpa using List.find?_some hit
    have whole : a.mem.readSize size (e.loc d) =
        X86.Value.trunc size (a.mem.readSize .q (e.loc d)) := by
      have := read_part a.mem (e.loc d) size 0 ok
      simpa using this
    have read : a.mem.readSize .q (e.loc d) = e.eval ((x.2.map Term.lit).getD (.cell d)) := by
      rw [← name, m.data x member]
      cases h : x.2 with
      | none => rfl
      | some v => exact sound.known x member v h
    rw [Env.place, whole, read, Env.eval_cut, Nat.mul_zero, BitVec.ushiftRight_zero]

theorem operand_sound {size : X86.Size} {nr : X86.Val} {o : Operand} {t : Term}
    (m : Models e f σ a) (sound : Sound e f) (done : operandValue f σ size nr o = some t) :
    a.readOperand size nr o = e.eval t ∧ X86.Value.trunc size (e.eval t) = e.eval t := by
  have twice (v : X86.Val) :
      X86.Value.trunc size (X86.Value.trunc size v) = X86.Value.trunc size v := by
    simp only [X86.Value.trunc, BitVec.and_assoc, BitVec.and_self]
  cases o with
  | reg r high =>
    cases high <;> simp only [operandValue] at done <;> try contradiction
    rw [Option.map_eq_some_iff] at done
    obtain ⟨u, hit, rfl⟩ := done
    rw [Env.eval_cut, Nat.mul_zero, BitVec.ushiftRight_zero]
    refine ⟨?_, twice _⟩
    change X86.Value.trunc size (a.regs.get r) = _
    rw [m.regs r u hit]
  | imm v =>
    cases done
    exact ⟨rfl, twice _⟩
  | mem ea =>
    simp only [operandValue, Option.bind_eq_some_iff] at done
    obtain ⟨l, found, done⟩ := done
    have read : a.readOperand size nr (.mem ea) = e.eval t := by
      change a.mem.readSize size (ea.addr a nr) = _
      rw [address m found]
      exact load_sound m sound done
    refine ⟨read, ?_⟩
    cases l with
    | stack n byte =>
      simp only [load] at done
      split at done <;> try contradiction
      rw [Option.map_eq_some_iff] at done
      obtain ⟨u, _, rfl⟩ := done
      rw [Env.eval_cut, twice]
    | data d =>
      simp only [load] at done
      split at done <;> try contradiction
      rw [Option.map_eq_some_iff] at done
      obtain ⟨x, _, rfl⟩ := done
      rw [Env.eval_cut, twice]

/-- A register write of the value a term names. -/
theorem put_sound {size : X86.Size} {r : GPR} {t : Term} (m : Models e f σ a)
    (done : put σ size r t = some σ') : Models e f σ' (a.setReg size r (e.eval t)) := by
  have form : a.setReg size r (e.eval t) =
      { a with regs := a.regs.set r (X86.Value.writeView size (a.regs.get r) (e.eval t)) } := rfl
  rw [form]
  cases size with
  | q =>
    cases done
    exact m.setReg r _ _ fun _ h => by cases h; rfl
  | d =>
    cases done
    refine m.setReg r _ _ fun _ h => ?_
    cases h
    rw [Env.eval_cut, Nat.mul_zero, BitVec.ushiftRight_zero]
    rfl
  | w => cases done
  | b =>
    simp only [put] at done
    split at done
    · rename_i old v hit
      cases done
      refine m.setReg r _ _ fun _ h => ?_
      cases h
      rw [m.regs r _ hit]
      rfl
    · cases done
      exact m.setReg r _ _ fun _ h => by cases h

theorem compare_sound {size : X86.Size} {x y : Term} (m : Models e f σ a) (sound : Sound e f)
    (tx : X86.Value.trunc size (e.eval x) = e.eval x) :
    Models e f (compare f σ size x y)
      { a with flags := X86.Flags.sub size (e.eval x) (e.eval y) a.flags } := by
  have exact_ : ∀ u v : X86.Val, Models e f (Dispatch.known σ (X86.Flags.sub size u v {}))
      { a with flags := X86.Flags.sub size u v a.flags } := by
    intro u v
    refine ⟨m.pc, m.live, m.gs, m.regs, m.cells, m.data, ?_, ?_, ?_, ?_⟩ <;>
      exact fun _ h => Option.some.inj h
  unfold compare
  split
  · exact exact_ _ _
  · split
    · rename_i same
      subst y
      refine ⟨m.pc, m.live, m.gs, m.regs, m.cells, m.data, ?_, ?_, ?_, ?_⟩ <;>
        intro v h <;> cases h <;>
        simp [X86.Flags.sub, X86.Flags.fromResult, X86.Flags.subResult, X86.Flags.subCF,
          X86.Flags.subOF, X86.Value.trunc, X86.Value.isZero, X86.Value.msb]
    · cases y with
      | lit limit =>
        simp only
        split
        · rename_i h
          obtain ⟨rfl, member⟩ := h
          have lt := sound.below _ member
          refine ⟨m.pc, m.live, m.gs, m.regs, m.cells, m.data, ?_, ?_,
            fun _ h => (by cases h), fun _ h => (by cases h)⟩
          · intro v h
            cases h
            change X86.Value.isZero .q (X86.Flags.subResult .q (e.eval x) limit) = false
            have ne : e.eval x - limit ≠ 0 := by
              intro zero
              have eq : e.eval x = limit := by
                rw [← BitVec.sub_add_cancel (e.eval x) limit, zero]
                exact BitVec.zero_add _
              simp only [eq] at lt
              omega
            have whole : ∀ w : X86.Val, X86.Value.trunc .q w = w := fun w => BitVec.and_allOnes
            simp only [X86.Value.isZero, X86.Flags.subResult, whole]
            exact beq_false_of_ne ne
          · intro v h
            cases h
            have whole : ∀ w : X86.Val, X86.Value.trunc .q w = w := fun w => BitVec.and_allOnes
            change decide (X86.Value.uval .q (e.eval x) < X86.Value.uval .q limit) = true
            simp only [X86.Value.uval, whole]
            exact decide_eq_true lt
        · exact m.unknown _
      | _ => exact m.unknown _

theorem test_sound {size : X86.Size} {x y : Term} (m : Models e f σ a) (sound : Sound e f)
    (af : Bool) :
    Models e f (test f σ size x y)
      { a with flags := (X86.Flags.logic size (X86.Value.trunc size (e.eval x &&& e.eval y))
          af a.flags) } := by
  unfold test
  split
  · refine ⟨m.pc, m.live, m.gs, m.regs, m.cells, m.data, ?_, ?_, ?_, ?_⟩ <;>
      exact fun _ h => Option.some.inj h
  · split
    · rename_i mask _ member
      have zero := sound.zero _ member
      refine ⟨m.pc, m.live, m.gs, m.regs, m.cells, m.data, ?_, ?_,
        fun _ h => (by cases h), fun _ h => (by cases h)⟩
      · intro v h
        cases h
        change X86.Value.isZero size (X86.Value.trunc size (e.eval x &&& mask)) = true
        rw [zero]
        cases size <;> rfl
      · intro v h
        cases h
        rfl
    · exact m.unknown _
  · exact m.unknown _

theorem condition_sound {c : X86.Cc} {v : Bool} (m : Models e f σ a)
    (done : condition σ c = some v) : c.eval a.flags = v := by
  cases c <;> simp only [condition] at done <;> try contradiction
  case b => exact m.cf _ done
  case e => exact m.zf _ done
  case ae =>
    rw [Option.map_eq_some_iff] at done
    obtain ⟨x, h, rfl⟩ := done
    exact congrArg (!·) (m.cf _ h)
  case ne =>
    rw [Option.map_eq_some_iff] at done
    obtain ⟨x, h, rfl⟩ := done
    exact congrArg (!·) (m.zf _ h)
  case a =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at done
    obtain ⟨x, hx, y, hy, rfl⟩ := done
    simp only [_root_.X86.Cc.eval, m.cf _ hx, m.zf _ hy]
  case le =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at done
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := done
    simp only [_root_.X86.Cc.eval, m.zf _ hx, m.sf _ hy, m.of _ hz]
  case g =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at done
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := done
    simp only [_root_.X86.Cc.eval, m.zf _ hx, m.sf _ hy, m.of _ hz]

theorem jump_sound {target : X86.Val} (m : Models e f σ a) (done : jump σ target = some σ') :
    _root_.X86.canonical target = true ∧ Models e f σ' { a with rip := target } := by
  unfold jump at done
  split at done <;> try contradiction
  rename_i legal
  cases done
  exact ⟨legal, m.setPC target⟩

end
theorem find_above {cells : List (Nat × Term)} {n k : Nat} {p : Nat × Term}
    (found : (cells.filter fun q => decide (n < q.1)).find? (fun q => decide (q.1 = k)) = some p) :
    n < k ∧ cells.find? (fun q => decide (q.1 = k)) = some p := by
  induction cells with
  | nil => cases found
  | cons c cells ih =>
    rw [List.filter_cons] at found
    split at found
    · rename_i gt
      rw [List.find?_cons] at found ⊢
      split at found
      · rename_i eq
        cases found
        rw [decide_eq_true_eq] at gt eq
        exact ⟨eq ▸ gt, rfl⟩
      · exact ih found
    · rename_i low
      obtain ⟨gt, rest⟩ := ih found
      rw [List.find?_cons]
      split
      · rename_i eq
        rw [decide_eq_true_eq] at low eq
        omega
      · exact ⟨gt, rest⟩

def Sym.returns (σ : Sym) (result : Option Term) : Option Sym :=
  (σ.get .rsp).bind fun
    | .stack n => (σ.cell n).bind fun
        | .lit target =>
          let clobbered := [GPR.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11].foldl
            (fun u r => u.set r none) σ
          some { unknown ((clobbered.set .rax result).set .rsp (some (.stack (n+1)))) with
            pc := target, cells := σ.cells.filter fun p => decide (n < p.1) }
        | _ => none
    | _ => none

/-- The calling convention of a function which leaves this code. It returns
through the pushed address, keeps the callee-saved registers, the frame words
above that address and the named data words. Nothing else is assumed. -/
structure Returns (e : Env) (f : Facts) (c d : _root_.X86.Cpu) : Prop where
  live : d.stopped = false
  pc : d.rip = c.mem.readSize .q (c.regs.get .rsp)
  rsp : d.regs.get .rsp = c.regs.get .rsp + 8
  saved : ∀ r ∈ [GPR.rbx, .rbp, .r12, .r13, .r14, .r15], d.regs.get r = c.regs.get r
  gs : d.gsBase = c.gsBase
  stack : ∀ n k, c.regs.get .rsp = e.slot n → n < k → k < f.words →
    d.mem.readSize .q (e.slot k) = c.mem.readSize .q (e.slot k)
  data : ∀ x ∈ f.data, d.mem.readSize .q (e.loc x.1) = c.mem.readSize .q (e.loc x.1)

theorem returns_sound {e : Env} {f : Facts} {σ σ' : Sym} {a b : _root_.X86.Cpu}
    {result : Option Term} (m : Models e f σ a) (done : σ.returns result = some σ')
    (back : Returns e f a b) (value : ∀ t, result = some t → b.regs.get .rax = e.eval t) :
    Models e f σ' b := by
  unfold Sym.returns at done
  rw [Option.bind_eq_some_iff] at done
  obtain ⟨sp, top, done⟩ := done
  split at done <;> try contradiction
  rename_i n
  rw [Option.bind_eq_some_iff] at done
  obtain ⟨ra, link, done⟩ := done
  split at done <;> try contradiction
  rename_i target
  cases done
  have rsp : a.regs.get .rsp = e.slot n := m.regs _ _ top
  have popped : e.slot n + 8 = e.slot (n+1) := by
    rw [Env.slot, Env.slot, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  refine ⟨?_, back.live, back.gs.trans m.gs, fun r t h => ?_, fun k t h => ?_, fun x hx => ?_,
    fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h)⟩
  · rw [back.pc, rsp]
    exact (m.cells _ _ link).2
  · change Sym.get (Sym.set (Sym.set _ .rax result) .rsp (some (.stack (n+1)))) r = some t at h
    rw [get_set] at h
    split at h
    · subst r
      cases h
      rw [back.rsp, rsp, popped]
      rfl
    · rename_i notSP
      rw [get_set] at h
      split at h
      · subst r
        exact value t h
      · rename_i notAX
        simp only [List.foldl_cons, List.foldl_nil, get_set] at h
        repeat' (split at h; · contradiction)
        have kept : r ∈ [GPR.rbx, .rbp, .r12, .r13, .r14, .r15] := by
          cases r <;> first | (exact absurd rfl ‹_›) | decide
        rw [back.saved r kept]
        exact m.regs r t h
  · change ((σ.cells.filter fun p => decide (n < p.1)).find? fun p => decide (p.1 = k)).map
      Prod.snd = some t at h
    have above : n < k ∧ σ.cell k = some t := by
      rw [Option.map_eq_some_iff] at h
      obtain ⟨p, found, eq⟩ := h
      obtain ⟨gt, whole⟩ := find_above found
      exact ⟨gt, by rw [Sym.cell, whole, Option.map_some, eq]⟩
    obtain ⟨lt, read⟩ := m.cells k t above.2
    exact ⟨lt, (back.stack n k rsp above.1 lt).trans read⟩
  · exact (back.data x hx).trans (m.data x hx)

theorem binary_sound {e : Env} {f : Facts} {σ σ' : Sym} {a : _root_.X86.Cpu}
    {k : _root_.X86.BinKind} {size : X86.Size} {dst src : Operand} {len : Nat} {nr : X86.Val}
    (m : Models e f σ a) (sound : Sound e f)
    (legal : (Op.bin k size dst src).lockIllegal = false)
    (next : a.rip + BitVec.ofNat 64 len = nr)
    (done : binary f σ k size nr dst src = some σ') :
    Models e f σ' (_root_.X86.step ⟨.bin k size dst src, len⟩ a) := by
  unfold binary at done
  split at done <;> try contradiction
  rename_i form
  rw [Bool.not_eq_false] at form
  split at done
  · rename_i self
    obtain ⟨rfl, rfl⟩ := self
    cases dst with
    | reg r high =>
      cases high <;> simp only at done <;> try contradiction
      rw [Option.map_eq_some_iff] at done
      obtain ⟨u, wrote, rfl⟩ := done
      have zero : ∀ v : X86.Val, X86.Value.trunc size (v ^^^ v) = e.eval (.lit 0) := fun v => by
        rw [BitVec.xor_self]
        exact BitVec.zero_and
      simp only [_root_.X86.step, m.live, legal, Bool.false_eq_true, ↓reduceIte, next, form,
        Bool.not_true, zero, _root_.X86.Cpu.writeOperand]
      exact (put_sound (m.undefined.unknown _) wrote).setPC _
    | _ => cases done
  rename_i other
  simp only [Option.bind_eq_some_iff] at done
  obtain ⟨x, left, y, right, done⟩ := done
  have vx := operand_sound m sound left
  have vy := operand_sound m sound right
  simp only [_root_.X86.step, m.live, legal, Bool.false_eq_true, ↓reduceIte, next, form,
    Bool.not_true, vx.1, vy.1]
  cases k <;> try (cases dst <;> cases done; done)
  case cmp =>
    cases done
    exact (compare_sound m sound vx.2).setPC _
  case test =>
    cases done
    exact (test_sound m.undefined sound _).setPC _
  case sbb =>
    cases dst with
    | reg r high =>
      cases high <;> simp only at done <;> try contradiction
      split at done <;> try contradiction
      rename_i same
      subst same
      rw [Option.bind_eq_some_iff] at done
      obtain ⟨c, carry, done⟩ := done
      rw [Option.map_eq_some_iff] at done
      obtain ⟨u, wrote, rfl⟩ := done
      have flag := m.cf _ carry
      have result : _root_.X86.Flags.sbbResult size (e.eval x) (e.eval x) a.flags.cf =
          e.eval (.lit (X86.Value.trunc size (if c then -1 else 0))) := by
        rw [flag]
        change X86.Value.trunc size (e.eval x - e.eval x - _) = X86.Value.trunc size _
        rw [BitVec.sub_self]
        cases c <;> rfl
      simp only [result, _root_.X86.Cpu.writeOperand]
      exact (put_sound (m.unknown _) wrote).setPC _
    | _ => cases done
  case and =>
    cases dst with
    | reg r high =>
      cases high <;> simp only at done <;> try contradiction
      split at done <;> try contradiction
      rename_i p q
      rw [Option.map_eq_some_iff] at done
      obtain ⟨u, wrote, rfl⟩ := done
      simp only [Env.eval, _root_.X86.Cpu.writeOperand]
      exact (put_sound (m.undefined.unknown _) wrote).setPC _
    | _ => cases done

theorem exec1_sound {e : Env} {f : Facts} {σ σ' : Sym} {a : _root_.X86.Cpu} {kind : Kind}
    {len : Nat} (m : Models e f σ a) (sound : Sound e f) (legal : kind.op.lockIllegal = false)
    (done : exec1 f σ kind (σ.pc + BitVec.ofNat 64 len) = some σ') :
    Models e f σ' (_root_.X86.step ⟨kind.op, len⟩ a) := by
  have next : a.rip + BitVec.ofNat 64 len = σ.pc + BitVec.ofNat 64 len := by rw [m.pc]
  generalize σ.pc + BitVec.ofNat 64 len = nr at done next
  have rsp_of {n : Nat} (h : σ.get .rsp = some (.stack n)) : a.regs.get .rsp = e.slot n :=
    m.regs _ _ h
  have down (n : Nat) : e.slot (n+1) - BitVec.ofNat 64 X86.Size.q.bytes = e.slot n := by
    rw [show X86.Size.q.bytes = 8 by rfl, Env.slot, Env.slot, Nat.mul_add, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have up (n : Nat) : e.slot n + BitVec.ofNat 64 X86.Size.q.bytes = e.slot (n+1) := by
    rw [show X86.Size.q.bytes = 8 by rfl, Env.slot, Env.slot, Nat.mul_add, BitVec.ofNat_add,
      BitVec.add_assoc]
  unfold exec1 at done
  cases kind
  case bin k size dst src => exact binary_sound m sound legal next done
  all_goals
    simp only [Kind.op] at legal ⊢
    simp only [_root_.X86.step, m.live, legal, Bool.false_eq_true, ↓reduceIte, next]
  case endbr => cases done; exact m.setPC _
  case nop => cases done; exact m.setPC _
  case movR size r src =>
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨t, got, done⟩ := done
    rw [Option.map_eq_some_iff] at done
    obtain ⟨u, wrote, rfl⟩ := done
    have form : _root_.X86.wellFormed2 (.reg r false) src = true := by
      simp [_root_.X86.wellFormed2, _root_.X86.Operand.isMem]
    have value := (operand_sound m sound got).1
    simp only [form, Bool.not_true, Bool.false_eq_true, ↓reduceIte, value,
      _root_.X86.Cpu.writeOperand]
    exact (put_sound m wrote).setPC _
  case movM ea r =>
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨l, found, done⟩ := done
    split at done <;> try contradiction
    rename_i n
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨t, got, done⟩ := done
    rw [Option.map_eq_some_iff] at done
    obtain ⟨u, wrote, rfl⟩ := done
    have form : _root_.X86.wellFormed2 (.mem ea) (.reg r false) = true := by
      simp [_root_.X86.wellFormed2, _root_.X86.Operand.isMem]
    have value : a.readOperand .q nr (.reg r false) = e.eval t := by
      change a.regs.get r &&& BitVec.allOnes 64 = _
      rw [BitVec.and_allOnes, m.regs r t got]
    have place : ea.addr a nr = e.slot n := by
      rw [address m found, Env.place]
      exact BitVec.add_zero _
    simp only [form, Bool.not_true, Bool.false_eq_true, ↓reduceIte, value,
      _root_.X86.Cpu.writeOperand, _root_.X86.Cpu.writeMem, place]
    exact (m.store sound rfl wrote).setPC _
  case movzx r src =>
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨t, got, done⟩ := done
    rw [Option.map_eq_some_iff] at done
    obtain ⟨u, wrote, rfl⟩ := done
    have value := operand_sound m sound got
    have ext : X86.Value.zext .w (a.readOperand .w nr src) = e.eval t := by
      rw [value.1]
      exact value.2
    simp only [ext]
    exact (put_sound m wrote).setPC _
  case movsx r src =>
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨t, got, done⟩ := done
    split at done <;> try contradiction
    rename_i v
    rw [Option.map_eq_some_iff] at done
    obtain ⟨u, wrote, rfl⟩ := done
    have value : a.readOperand .d nr src = v := (operand_sound m sound got).1
    simp only [value]
    exact (put_sound m wrote).setPC _
  case setcc c r =>
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨v, cond, done⟩ := done
    rw [Option.map_eq_some_iff] at done
    obtain ⟨u, wrote, rfl⟩ := done
    simp only [condition_sound m cond, _root_.X86.Cpu.writeOperand]
    exact (put_sound m wrote).setPC _
  case push r =>
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨sp, top, done⟩ := done
    split at done <;> try contradiction
    rename_i n
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨t, got, done⟩ := done
    rw [Option.map_eq_some_iff] at done
    obtain ⟨u, wrote, rfl⟩ := done
    have value : a.readOperand .q nr (.reg r false) = e.eval t := by
      change a.regs.get r &&& BitVec.allOnes 64 = _
      rw [BitVec.and_allOnes, m.regs r t got]
    have sp' : a.regs.get .rsp - BitVec.ofNat 64 X86.Size.q.bytes = e.slot n := by
      rw [rsp_of top, down]
    have form : a.push .q (e.eval t) =
        { a with mem := a.mem.writeSize .q (e.slot n) (e.eval t)
                 regs := a.regs.set .rsp (e.slot n) } := by
      unfold _root_.X86.Cpu.push
      rw [sp']
      rfl
    rw [value, form]
    have stored := (m.store sound (t := t) rfl wrote).setReg .rsp (some (.stack n)) (e.slot n)
      fun _ h => by cases h; rfl
    exact stored.setPC _
  case pop r =>
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨sp, top, done⟩ := done
    split at done <;> try contradiction
    rename_i n
    rw [Option.map_eq_some_iff] at done
    obtain ⟨t, got, rfl⟩ := done
    have form : a.popValue .q =
        (e.eval t, { a with regs := a.regs.set .rsp (e.slot (n+1)) }) := by
      change (a.readMem .q (a.regs.get .rsp),
        a.setReg .q .rsp (a.regs.get .rsp + BitVec.ofNat 64 X86.Size.q.bytes)) = _
      rw [rsp_of top, up]
      exact Prod.ext (m.cells n t got).2 rfl
    simp only [form, _root_.X86.Cpu.writeOperand]
    have popped := (m.setReg .rsp (some (.stack (n+1))) (e.slot (n+1))
      fun _ h => by cases h; rfl).setReg r (some t) (e.eval t) fun _ h => by cases h; rfl
    exact popped.setPC _
  case call d =>
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨sp, top, done⟩ := done
    split at done <;> try contradiction
    rename_i n
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨u, wrote, done⟩ := done
    have sp' : a.regs.get .rsp - BitVec.ofNat 64 X86.Size.q.bytes = e.slot n := by
      rw [rsp_of top, down]
    have form : a.push .q nr =
        { a with mem := a.mem.writeSize .q (e.slot n) nr
                 regs := a.regs.set .rsp (e.slot n) } := by
      unfold _root_.X86.Cpu.push
      rw [sp']
      rfl
    have stored := (m.store sound (t := .lit nr) (v := nr) rfl wrote).setReg .rsp
      (some (.stack n)) (e.slot n) fun _ h => by cases h; rfl
    obtain ⟨legalTarget, after⟩ := jump_sound stored done
    simp only [legalTarget, ↓reduceIte, form]
    exact after
  case ret =>
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨sp, top, done⟩ := done
    split at done <;> try contradiction
    rename_i n
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨t, got, done⟩ := done
    split at done <;> try contradiction
    rename_i target
    have read : a.readMem .q (a.regs.get .rsp) = target := by
      rw [rsp_of top]
      exact (m.cells n _ got).2
    have popped := m.setReg .rsp (some (.stack (n+1))) (a.regs.get .rsp + 8) fun _ h => by
      cases h
      rw [rsp_of top]
      exact up n
    obtain ⟨legalTarget, after⟩ := jump_sound popped done
    simp only [read, legalTarget, ↓reduceIte]
    exact after
  case jmp d =>
    obtain ⟨legalTarget, after⟩ := jump_sound m done
    simp only [_root_.X86.Cpu.setRipChecked, legalTarget, ↓reduceIte]
    exact after
  case jcc c d =>
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨v, cond, done⟩ := done
    rw [condition_sound m cond]
    cases v with
    | true =>
      obtain ⟨legalTarget, after⟩ := jump_sound m done
      simp only [↓reduceIte, _root_.X86.Cpu.setRipChecked, legalTarget]
      exact after
    | false =>
      cases done
      exact m.setPC _

theorem symStep_sound {e : Env} {f : Facts} {σ σ' : Sym} {a : _root_.X86.Cpu}
    {q : Binary.Slice} (m : Models e f σ a) (sound : Sound e f)
    (done : symStep f σ q = some σ') : ∃ b, kstep q a = some b ∧ Models e f σ' b := by
  unfold symStep at done
  split at done <;> try contradiction
  rename_i here
  have at_ : a.rip.toNat = q.pc ∧ a.stopped = false := ⟨by rw [m.pc]; exact here, m.live⟩
  rw [kstep, ite_eq_left at_]
  split at done
  · rename_i cli
    cases done
    rw [ite_eq_left cli, m.pc]
    exact ⟨_, rfl, m.setPC _⟩
  · rename_i plain
    rw [ite_eq_right plain]
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨op, dec, done⟩ := done
    obtain ⟨decoded, legal⟩ := opAt_decode dec
    rw [decoded]
    rw [Option.bind_eq_some_iff] at done
    obtain ⟨k, _, done⟩ := done
    split at done <;> try contradiction
    rename_i same
    subst op
    exact ⟨_, rfl, exec1_sound m sound legal done⟩

theorem symRun_sound {e : Env} {f : Facts} {qs : List Binary.Slice} {σ σ' : Sym}
    {a : _root_.X86.Cpu} (m : Models e f σ a) (sound : Sound e f)
    (done : symRun f qs σ = some σ') : ∃ b, exec qs a = some b ∧ Models e f σ' b := by
  induction qs generalizing σ a with
  | nil => cases done; exact ⟨a, rfl, m⟩
  | cons q qs ih =>
    rw [symRun, Option.bind_eq_some_iff] at done
    obtain ⟨u, first, rest⟩ := done
    obtain ⟨b, ran, next⟩ := symStep_sound m sound first
    obtain ⟨c, tail, last⟩ := ih next rest
    exact ⟨c, by rw [exec, ran]; exact tail, last⟩

/-- The proposed body: the instructions up to the call into the dispatcher,
the dispatcher up to its jump into the system call service, then everything
after the service returns, including the calls made on the way out. -/
structure Code where
  facts : Facts
  setup : List Binary.Slice
  route : List Binary.Slice
  leave : List Binary.Slice
  service : X86.Val

def Code.cuts (c : Code) : List Binary.Slice := c.setup ++ c.route ++ c.leave

end Dispatch

/-! ### The frame obligation, derived from the decoded body -/

namespace Dispatch

/-- Words below the register frame which the body may use. -/
def depth : Nat := 8

/-- The stack word which push number `i` filled. -/
def frameWord (h : Handler) (i : Nat) : Nat := depth + (h.words - 1 - i)

def slotTerm (q : Binary.Slice) : Term :=
  match Handler.source q with
  | .reg r _ => .reg r
  | .imm v => .lit v
  | .mem _ => .reg .rsp

/-- The symbolic state after the decoded register save, for system call
`number`. -/
def Code.start (h : Handler) (number : X86.Val) : Sym :=
  { pc := BitVec.ofNat 64 (stop h.store.pc h.save)
    regs := [(.rsp, some (.stack depth)), (.rax, some (.lit number))]
    cells := h.pushes.zipIdx.map fun q => (frameWord h q.2, slotTerm q.1) }

/-- Run the three parts. The code leaves only once, for the system call
service. The states returned are those at the entry of the body, at the jump
into the service and after the final return. -/
def Code.replay (c : Code) (h : Handler) (number : X86.Val) : Option (Sym × Sym × Sym) :=
  (symRun c.facts c.setup (Code.start h number)).bind fun called =>
  (symRun c.facts c.route called).bind fun entry =>
  if entry.pc = c.service then
    (entry.returns (some .count)).bind fun served =>
    (symRun c.facts c.leave served).map fun last => (called, entry, last)
  else none

/-- The service receives the caller's three arguments. The body returns to
the test with the frame pointer and a nonzero success byte, keeps every saved
slot but the result, writes the byte count there and keeps the callee-saved
registers it was given. -/
def Code.Good (c : Code) (h : Handler) (number : X86.Val) (called entry last : Sym) : Prop :=
  c.facts.words = depth + h.words ∧
  entry.get .rdi = some (.part (.reg .rdi) 0 .d) ∧
  entry.get .rsi = some (.reg .rsi) ∧ entry.get .rdx = some (.reg .rdx) ∧
  last.pc = BitVec.ofNat 64 h.test.pc ∧ last.get .rsp = some (.stack depth) ∧
  (match last.get .rax with
    | some (.lit v) => X86.Value.trunc .b v ≠ 0
    | _ => False) ∧
  (∀ i < h.words, last.cell (frameWord h i) =
    if i = h.result then some .count else (Code.start h number).cell (frameWord h i)) ∧
  (∀ r ∈ [GPR.rbx, .rbp, .r12, .r13, .r14, .r15], last.get r = called.get r) ∧
  (Handler.operand h.trampoline).seg = some .gs ∧
  (match last.at (Handler.operand h.trampoline) (Handler.after h.trampoline) with
    | some (.data a) => a ∈ c.facts.data.map Prod.fst
    | _ => False)

instance (c : Code) (h : Handler) (number : X86.Val) (called entry last : Sym) :
    Decidable (c.Good h number called entry last) := by
  unfold Code.Good
  have : Decidable (match last.get .rax with
      | some (.lit v) => X86.Value.trunc .b v ≠ 0
      | _ => False) := by split <;> infer_instance
  have : Decidable (match last.at (Handler.operand h.trampoline) (Handler.after h.trampoline) with
      | some (.data a) => a ∈ c.facts.data.map Prod.fst
      | _ => False) := by split <;> infer_instance
  infer_instance

def Code.Checked (c : Code) (h : Handler) (number : X86.Val) : Prop :=
  match c.replay h number with
  | some (called, entry, last) => c.Good h number called entry last
  | none => False

instance (c : Code) (h : Handler) (number : X86.Val) : Decidable (c.Checked h number) := by
  unfold Code.Checked
  split <;> infer_instance

/-- The environment named by the state at entry. -/
def env (h : Handler) (a : _root_.X86.Cpu) (count : X86.Val) : Env :=
  ⟨a.regs, a.mem, a.gsBase, h.top a - BitVec.ofNat 64 (8 * (depth + h.words)), count⟩

/-- Initial kernel state, fixed before the first handler instruction. The
named data words have their stated values and lie away from the stack, and
the trampoline stack lies away from the slot left on the kernel stack. The
facts also constrain the caller's registers. -/
structure Code.Quiet (c : Code) (h : Handler) (a : _root_.X86.Cpu) (count : X86.Val) : Prop where
  sound : Sound (env h a count) c.facts
  scratch : ∀ d ∈ c.facts.data, Save.Separate ((env h a count).loc d.1) (h.scratch a)
  trampoline : Save.Separate
    (a.mem.readSize .q ((Handler.operand h.trampoline).addr a (Handler.after h.trampoline)) - 8)
    (h.top a + slot h.rest)

private theorem frame_slot (h : Handler) (a : _root_.X86.Cpu) (count : X86.Val) {i : Nat}
    (lt : i < h.words) : (env h a count).slot (frameWord h i) = h.top a + slot i := by
  have split : 8 * (depth + h.words) = 8 * frameWord h i + 8 * (i + 1) := by
    unfold frameWord
    omega
  change h.top a - BitVec.ofNat 64 (8 * (depth + h.words)) +
    BitVec.ofNat 64 (8 * frameWord h i) = _
  rw [split, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (8 * frameWord h i)),
    ← BitVec.sub_sub, BitVec.sub_add_cancel]
  exact BitVec.sub_eq_add_neg _ _

private theorem frame_base (h : Handler) (a : _root_.X86.Cpu) (count : X86.Val) :
    (env h a count).slot depth = h.top a - BitVec.ofNat 64 (8 * h.words) := by
  change h.top a - BitVec.ofNat 64 (8 * (depth + h.words)) + BitVec.ofNat 64 (8 * depth) = _
  rw [Nat.add_comm depth, Nat.mul_add, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

/-- The decoded register save establishes the symbolic start state. -/
theorem Code.models {c : Code} {h : Handler} {a : _root_.X86.Cpu} {number count : X86.Val}
    (ok : h.Checked) (live : a.stopped = false) (start : a.rip.toNat = h.store.pc)
    (stack : h.Stack a) (quiet : c.Quiet h a count) (size : c.facts.words = depth + h.words)
    (call : a.regs.get .rax = number) :
    ∃ saved, run h.save a = some saved ∧
      Models (env h a count) c.facts (Code.start h number) saved := by
  obtain ⟨saved, path, rsp, regs, gs, pc, running, data, values⟩ := h.entered ok a live start stack
  refine ⟨saved, path, ?_, running, gs, ?_, ?_, ?_, fun _ h => (by cases h),
    fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · change saved.rip = BitVec.ofNat 64 (stop h.store.pc h.save)
    rw [← pc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · intro r t got
    have unfolded : Sym.get (Code.start h number) r =
        if r = .rsp then some (.stack depth) else if r = .rax then some (.lit number)
        else some (.reg r) := by
      cases r <;> rfl
    rw [unfolded] at got
    split at got
    · rename_i eq
      subst r
      cases got
      rw [rsp]
      exact (frame_base h a count).symm
    · rename_i other
      split at got
      · rename_i eq
        subst r
        cases got
        exact (regs _ other).trans call
      · cases got
        exact regs _ other
  · intro n t got
    change ((h.pushes.zipIdx.map fun q => (frameWord h q.2, slotTerm q.1)).find?
      fun p => decide (p.1 = n)).map Prod.snd = some t at got
    rw [Option.map_eq_some_iff] at got
    obtain ⟨p, found, rfl⟩ := got
    have name : p.1 = n := by simpa using List.find?_some found
    obtain ⟨⟨q, i⟩, member, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have hit := List.mem_zipIdx_iff_getElem?.mp member
    have lt : i < h.words := (List.getElem?_eq_some_iff.mp hit).1
    subst n
    refine ⟨by change frameWord h i < _; rw [size]; unfold frameWord; omega, ?_⟩
    change saved.mem.readSize .q ((env h a count).slot (frameWord h i)) =
      (env h a count).eval (slotTerm q)
    have source : (h.pushes.map Handler.source)[i]? = some (Handler.source q) := by
      rw [List.getElem?_map, hit]
      rfl
    rw [frame_slot h a count lt, values i lt _ source]
    unfold slotTerm Handler.held
    cases Handler.source q <;> rfl
  · intro d hd
    refine data _ (quiet.scratch d hd) fun i lt => ?_
    have apart := quiet.sound.apart d hd (frameWord h i) (by rw [size]; unfold frameWord; omega)
    rwa [frame_slot h a count lt] at apart

/-- The decoded body, returning from the system call service, meets the frame
obligation which the decoded exit needs. -/
theorem Code.body {c : Code} {h : Handler} {a saved called entry served last :
    _root_.X86.Cpu} {number count : X86.Val} (ok : h.Checked) (checked : c.Checked h number)
    (live : a.stopped = false) (start : a.rip.toNat = h.store.pc) (stack : h.Stack a)
    (quiet : c.Quiet h a count) (call : a.regs.get .rax = number)
    (save : run h.save a = some saved) (setup : exec c.setup saved = some called)
    (route : exec c.route called = some entry)
    (service : Returns (env h a count) c.facts entry served)
    (result : served.regs.get .rax = count)
    (leave : exec c.leave served = some last) :
    h.Body a saved last count := by
  unfold Code.Checked at checked
  split at checked <;> try contradiction
  rename_i σc σe σl replayed
  obtain ⟨size, _, _, _, pc, rsp, success, cells, _, segment, trampoline⟩ := checked
  unfold Code.replay at replayed
  simp only [Option.bind_eq_some_iff] at replayed
  obtain ⟨s1, first, s2, second, replayed⟩ := replayed
  split at replayed <;> try contradiction
  simp only [Option.bind_eq_some_iff] at replayed
  simp only [Option.map_eq_some_iff] at replayed
  obtain ⟨s3, returned, s4, third, same⟩ := replayed
  cases same
  have sound := quiet.sound
  obtain ⟨saved', save', m0⟩ := Code.models ok live start stack quiet size call
  cases save.symm.trans save'
  obtain ⟨b1, run1, m1⟩ := symRun_sound m0 sound first
  cases setup.symm.trans run1
  obtain ⟨b2, run2, m2⟩ := symRun_sound m1 sound second
  cases route.symm.trans run2
  have m3 := returns_sound m2 returned service fun t h => by cases h; exact result
  obtain ⟨b4, run4, m6⟩ := symRun_sound m3 sound third
  cases leave.symm.trans run4
  have frameAt (i : Nat) (lt : i < h.words) (t : Term)
      (cell : σl.cell (frameWord h i) = some t) :
      last.mem.readSize .q (h.top a + slot i) = (env h a count).eval t := by
    rw [← frame_slot h a count lt]
    exact (m6.cells _ _ cell).2
  have resultLt : h.result < h.words := by
    have short : h.pops.length < h.words := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, short, _⟩ := ok
      exact short
    unfold Handler.result
    omega
  refine ⟨m6.live, ?_, ?_, ?_, m6.gs, ?_, ?_, ?_⟩
  · rw [m6.pc, pc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, straight⟩ := ok
    have := straight.2.1
    omega
  · rw [m6.regs _ _ rsp]
    exact frame_base h a count
  · split at success
    · rename_i v got
      rw [m6.regs _ _ got]
      exact success
    · contradiction
  · intro i lt other
    have cell := cells i lt
    rw [ite_eq_right other] at cell
    obtain ⟨t, initial⟩ : ∃ t, (Code.start h number).cell (frameWord h i) = some t := by
      have member : (frameWord h i, slotTerm (h.pushes[i]'lt)) ∈ (Code.start h number).cells :=
        List.mem_map.mpr ⟨(h.pushes[i]'lt, i),
          List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt), rfl⟩
      have some_ : ((Code.start h number).cells.find?
          fun p => decide (p.1 = frameWord h i)).isSome :=
        List.find?_isSome.mpr ⟨_, member, by simp⟩
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp some_
      exact ⟨p.2, by rw [Sym.cell, hp]; rfl⟩
    rw [initial] at cell
    rw [frameAt i lt t cell, ← frame_slot h a count lt]
    exact ((m0.cells _ _ initial).2).symm
  · have cell := cells h.result resultLt
    rw [ite_eq_left rfl] at cell
    exact frameAt _ resultLt _ cell
  · split at trampoline
    · rename_i d found
      have place := address m6 found
      have same : (Handler.operand h.trampoline).addr last (Handler.after h.trampoline) =
          (Handler.operand h.trampoline).addr a (Handler.after h.trampoline) := by
        have free : Handler.absolute (Handler.operand h.trampoline) = true := by
          obtain ⟨_, _, _, _, _, _, free, _⟩ := ok
          exact free
        simp only [Handler.absolute, Bool.and_eq_true, Option.isNone_iff_eq_none] at free
        rw [_root_.X86.Ea.addr_eq_segBase_add, _root_.X86.Ea.addr_eq_segBase_add, segment,
          _root_.X86.Cpu.segBase_gs, _root_.X86.Cpu.segBase_gs, show last.gsBase = a.gsBase from m6.gs]
        simp only [_root_.X86.Ea.offset, free.1, free.2]
      obtain ⟨x, member, name⟩ := List.mem_map.mp trampoline
      have kept := m6.data x member
      rw [name] at kept
      rw [place, Env.place] at same ⊢
      rw [kept, same]
      exact quiet.trampoline
    · contradiction

end Dispatch

namespace Dispatch

def Code.Placed (k : Code) (l : Layout) : Prop :=
  ∀ q ∈ k.cuts, TranslatedBlock.Maps l.space.kernel (fun _ => none)
    (BitVec.ofNat 64 q.pc).toNat (l.phys q.pc) q.bytes.length

def Code.Text (k : Code) (l : Layout) (ram : PhysicalMemory) : Prop :=
  ∀ q ∈ k.cuts, Image.fetch ram (l.phys q.pc) q.bytes.length = q.bytes

open Solver.Binary.Artifact in
/-- The body may span several loadable segments, such as the text segment and
the one holding out-of-line alternative stubs. The latter need not be marked
executable by the file: the booted kernel installs its own permissions. -/
theorem Code.loaded {k : Code} {l : Layout} {f : File} {pi : Image.Image}
    {rs : List Solver.Binary.Artifact.Mapping}
    (phys : Image.parse f.bytes true = some pi)
    (mapped : ∀ r ∈ rs, r.ok f ∧ ∃ exec, r.segment f exec ∈ pi.segments)
    (bytes : ∀ q ∈ k.cuts, ∃ r ∈ rs, r.base ≤ l.phys q.pc ∧
      l.phys q.pc + q.bytes.length ≤ r.base + r.len ∧
      f.slice (r.off + (l.phys q.pc - r.base)) q.bytes.length = q.bytes) :
    ∀ before, k.Text l (Image.load pi before) := by
  intro before q hq
  obtain ⟨r, member, low, high, slice⟩ := bytes q hq
  obtain ⟨pv, _, pm⟩ := mapped r member
  exact (fetch_slice pv pm (Image.load_loaded (Image.parse_check phys) before) low high).trans slice

end Dispatch

/-- The register file at SYSRET is the output of the decoded save, body and
exit, including the exit work. Only the system call service is assumed: that it
returns under the calling convention with the copied byte count. -/
def Handled (x : Context p c) (b : Arch.X86.State) (h : Handler) (k : Dispatch.Code) : Prop :=
  let count := BitVec.ofNat 64 (x.copied b).done
  ∃ data gs saved called entry served body z,
    let a := h.start b data gs
    let e := Dispatch.env h a count
    h.Stack a ∧ k.Quiet h a count ∧ UserSegment.run h.save a = some saved ∧
    Dispatch.exec k.setup saved = some called ∧ Dispatch.exec k.route called = some entry ∧
    Dispatch.Returns e k.facts entry served ∧ served.regs.get .rax = count ∧
    Dispatch.exec k.leave served = some body ∧
    UserSegment.run h.restore body = some z ∧ x.regs = z.regs

private theorem start_pc {h : Handler} (ok : h.Checked) (b : Arch.X86.State) (data : X86.Mem)
    (gs : X86.Val) : (h.start b data gs).rip.toNat = h.store.pc := by
  have small : h.store.pc < 2^64 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, straight, _⟩ := ok
    have := straight.2.1
    omega
  change (BitVec.ofNat 64 h.store.pc).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem start_number (h : Handler) (b : Arch.X86.State) (data : X86.Mem) (gs : X86.Val) :
    (h.start b data gs).regs.get .rax = b.isa.regs.get .rax := by
  change ((b.isa.regs.set .rcx (b.isa.rip + 2)).set .r11 _).get .rax = _
  rw [X86.Regs.get_set_ne _ _ _ _ (by decide), X86.Regs.get_set_ne _ _ _ _ (by decide)]

theorem Handled.ready {x : Context p c} {b : Arch.X86.State} {h : Handler} {k : Dispatch.Code}
    {number : X86.Val} (ok : h.Checked) (checked : k.Checked h number)
    (call : b.isa.regs.get .rax = number) (handled : Handled x b h k) : Ready x b := by
  obtain ⟨data, gs, saved, called, entry, served, body, z, stack, quiet, save,
    setup, route, service, result, leave, restore, regs⟩ := handled
  have start := start_pc ok b data gs
  have live : (h.start b data gs).stopped = false := rfl
  have frame := Dispatch.Code.body ok checked live start stack quiet
    ((start_number h b data gs).trans call) save setup route service result leave
  obtain ⟨saved', save', after'⟩ := h.restores ok (h.start b data gs) live start stack
  cases save.symm.trans save'
  obtain ⟨z', restore', restored⟩ := after' body _ frame
  cases restore.symm.trans restore'
  refine ⟨fun r ne => ?_, ?_⟩
  · rw [regs, restored r, ite_eq_right ne]
    rfl
  · rw [regs, restored, ite_eq_left rfl]

/-- The premises of `Handled` are satisfiable by any quiet initial state: the
checked code runs to its end, and returning from the service with the stated
register effect meets its calling convention. -/
theorem Handled.feasible (x : Context p c) (b : Arch.X86.State) {h : Handler} {k : Dispatch.Code}
    {number : X86.Val} (ok : h.Checked) (checked : k.Checked h number)
    (call : b.isa.regs.get .rax = number) (data : X86.Mem) (gs : X86.Val)
    (stack : h.Stack (h.start b data gs))
    (quiet : k.Quiet h (h.start b data gs) (BitVec.ofNat 64 (x.copied b).done)) :
    ∃ regs, Handled { x with regs } b h k := by
  have size : k.facts.words = Dispatch.depth + h.words ∧
      ∃ s, k.replay h number = some s := by
    unfold Dispatch.Code.Checked at checked
    split at checked <;> try contradiction
    exact ⟨checked.1, _, by assumption⟩
  obtain ⟨size, ⟨σc, σe, σl⟩, replayed⟩ := size
  unfold Dispatch.Code.replay at replayed
  simp only [Option.bind_eq_some_iff] at replayed
  obtain ⟨s1, first, s2, second, replayed⟩ := replayed
  split at replayed <;> try contradiction
  simp only [Option.bind_eq_some_iff] at replayed
  simp only [Option.map_eq_some_iff] at replayed
  obtain ⟨s3, returned, s4, third, _⟩ := replayed
  have start := start_pc ok b data gs
  have live : (h.start b data gs).stopped = false := rfl
  have number' := (start_number h b data gs).trans call
  generalize hn : BitVec.ofNat 64 (x.copied b).done = count at quiet
  have sound := quiet.sound
  obtain ⟨saved, save, m0⟩ := Dispatch.Code.models ok live start stack quiet size number'
  obtain ⟨called, run1, m1⟩ := Dispatch.symRun_sound m0 sound first
  obtain ⟨entry, run2, m2⟩ := Dispatch.symRun_sound m1 sound second
  let back (a : _root_.X86.Cpu) (value : X86.Val) : _root_.X86.Cpu :=
    { a with rip := a.mem.readSize .q (a.regs.get .rsp)
             regs := (a.regs.set .rsp (a.regs.get .rsp + 8)).set .rax value }
  have returns {a : _root_.X86.Cpu} (running : a.stopped = false) (value : X86.Val) :
      Dispatch.Returns (Dispatch.env h (h.start b data gs) count) k.facts a (back a value) := by
    refine ⟨running, rfl, ?_, fun r member => ?_, rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
    · change ((a.regs.set .rsp _).set .rax value).get .rsp = _
      rw [X86.Regs.get_set_ne _ _ _ _ (by decide), X86.Regs.get_set_same]
    · have other : GPR.rax ≠ r ∧ GPR.rsp ≠ r := by
        constructor <;> rintro rfl <;> revert member <;> decide
      change ((a.regs.set .rsp _).set .rax value).get r = _
      rw [X86.Regs.get_set_ne _ _ _ _ other.1, X86.Regs.get_set_ne _ _ _ _ other.2]
  have result : (back entry count).regs.get .rax = count := by
    change ((entry.regs.set .rsp (entry.regs.get .rsp + 8)).set .rax count).get .rax = count
    exact X86.Regs.get_set_same ..
  have m3 := Dispatch.returns_sound m2 returned (returns m2.live count)
    fun t eq => by cases eq; exact result
  obtain ⟨body, run4, _⟩ := Dispatch.symRun_sound m3 sound third
  have frame := Dispatch.Code.body ok checked live start stack quiet number' save run1 run2
    (returns m2.live count) result run4
  obtain ⟨saved', save', after'⟩ := h.restores ok (h.start b data gs) live start stack
  cases save.symm.trans save'
  obtain ⟨z, restore, _⟩ := after' body _ frame
  subst hn
  exact ⟨z.regs, data, gs, saved, called, entry, _, body, z, stack, quiet, save,
    run1, run2, returns m2.live _, result, run4, restore, rfl⟩

/-- With one quiet initial state, `Handled` holds exactly when `Ready` does:
its states are existential and tied to no kernel execution. The checked slices
show that this register file is what the decoded code computes under the service
contract. The premise itself is not evidence that a kernel ran them. -/
theorem Handled.iff_ready {x : Context p c} {b : Arch.X86.State} {h : Handler}
    {k : Dispatch.Code} {number : X86.Val} (ok : h.Checked) (checked : k.Checked h number)
    (call : b.isa.regs.get .rax = number) {data : X86.Mem} {gs : X86.Val}
    (stack : h.Stack (h.start b data gs))
    (quiet : k.Quiet h (h.start b data gs) (BitVec.ofNat 64 (x.copied b).done)) :
    Handled x b h k ↔ Ready x b := by
  refine ⟨Handled.ready ok checked call, fun ready => ?_⟩
  obtain ⟨regs, handled⟩ := Handled.feasible x b ok checked call data gs stack quiet
  have got : Ready { x with regs := regs } b := Handled.ready ok checked call handled
  have same : ∀ r, x.regs.get r = regs.get r := by
    intro r
    by_cases result : r = .rax
    · subst r
      exact ready.2.trans got.2.symm
    · exact (ready.1 r result).trans (got.1 r result).symm
  have eq : x.regs = regs := by
    generalize x.regs = u at same
    generalize regs = v at same
    cases u
    cases v
    rw [X86.Regs.mk.injEq]
    exact ⟨same .rax, same .rcx, same .rdx, same .rbx, same .rsp, same .rbp, same .rsi,
      same .rdi, same .r8, same .r9, same .r10, same .r11, same .r12, same .r13, same .r14,
      same .r15⟩
  subst eq
  exact handled

/-! ### A returning service on a single translated machine -/

open UserSegment.Physical (Map)
open LinkedBlock (State)

/-- The trace is part of the check: no extra trap, return or other
observable action can be hidden inside a proposed silent segment. -/
def leg (m : Map) (i : CpuId) (ns : List Nat) (trace : Trace) (s : State p) :
    Option (State p) := do
  let (ls, t) ← Physical.run m i ns s
  guard (ls = trace)
  return t

theorem leg_sound {m : Map} {i : CpuId} {ns : List Nat} {trace : Trace} {s t : State p}
    (h : leg m i ns trace s = some t) : Steps (Physical.machine p m i) s trace t := by
  cases e : Physical.run m i ns s with
  | none => simp [leg, e] at h
  | some pair =>
    obtain ⟨ls, u⟩ := pair
    by_cases eq : ls = trace
    · subst ls
      simp [leg, e, guard] at h
      subst u
      exact Physical.sound e
    · simp [leg, e, eq, guard, failure] at h

def silent (ns : List Nat) : Trace := List.replicate ns.length .tau

structure ServicePath where
  target : Nat
  dispatch : List Nat
  perform : List Nat
  restore : List Nat

def ServicePath.enter (q : ServicePath) (i : CpuId) (number : X86.Val) : Trace :=
  .vis (.syscallEnter i number.toNat) :: List.replicate (q.dispatch.length - 1) .tau

def ServicePath.leave (q : ServicePath) (i : CpuId) : Trace :=
  List.replicate (q.restore.length - 1) .tau ++ [.vis (.syscallReturn i)]

/-- Actual machine steps from the user trap through the selected service
and back to the next user instruction. The count is observed twice. -/
structure ServicePath.Handled (m : Map) (i : CpuId) (q : ServicePath) (number count : X86.Val)
    (s u : State p) : Prop where
  execution : ∃ a b : State p,
    Steps (Physical.machine p m i) s (q.enter i number) a ∧
    (cpu a i).rip.toNat = q.target ∧ (cpu a i).regs.get .rdx = count ∧
    Steps (Physical.machine p m i) a (silent q.perform) b ∧ (cpu b i).regs.get .rax = count ∧
    Steps (Physical.machine p m i) b (q.leave i) u
  user : (u.cpus i).arch.mode = .user
  resume : (cpu u i).rip = (cpu s i).rip + 2
  regs : ∀ r, (cpu u i).regs.get r = if r = .rax then count
    else (Arch.X86.syscall (s.cpus i).arch).isa.regs.get r

def ServicePath.check (q : ServicePath) (m : Map) (i : CpuId) (number count : X86.Val)
    (s : State p) : Option (State p) := do
  let a ← leg m i q.dispatch (q.enter i number) s
  guard ((cpu a i).rip.toNat = q.target ∧ (cpu a i).regs.get .rdx = count)
  let b ← leg m i q.perform (silent q.perform) a
  guard ((cpu b i).regs.get .rax = count)
  let u ← leg m i q.restore (q.leave i) b
  guard ((u.cpus i).arch.mode = .user ∧ (cpu u i).rip = (cpu s i).rip + 2)
  guard (Handler.registers.all fun r => decide ((cpu u i).regs.get r =
    if r = .rax then count else (Arch.X86.syscall (s.cpus i).arch).isa.regs.get r))
  return u

theorem ServicePath.sound {q : ServicePath} {m : Map} {i : CpuId} {number count : X86.Val}
    {s u : State p} (h : q.check m i number count s = some u) :
    q.Handled m i number count s u := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure,
    Option.some.injEq] at h
  obtain ⟨a, first, _, atA, b, second, _, atB, t, third, _, atT, _, regs, rfl⟩ := h
  split at atA <;> try contradiction
  split at atB <;> try contradiction
  split at atT <;> try contradiction
  split at regs <;> try contradiction
  rename_i ha hb ht hr
  refine ⟨⟨a, b, leg_sound first, ha.1, ha.2, leg_sound second, hb, leg_sound third⟩,
    ht.1, ht.2, fun r => ?_⟩
  exact of_decide_eq_true (List.all_eq_true.mp hr r (Handler.mem_registers r))

/-- Each cut observes the successor of the preceding leg. Neither addresses
nor register and memory observations are installed into the execution. -/
structure Checkpoint (p : Platform) where
  widths : List Nat
  trace : Trace
  holds : State p → Prop
  dec : DecidablePred holds

namespace Checkpoint

def observe (ns : List Nat) (ls : Trace) (post : State p → Prop)
    [d : DecidablePred post] : Checkpoint p := ⟨ns, ls, post, d⟩

def quiet (ns : List Nat) (post : State p → Prop) [DecidablePred post] : Checkpoint p :=
  observe ns (silent ns) post

def check (m : Map) (i : CpuId) : List (Checkpoint p) → State p → Option (State p)
  | [], s => some s
  | c :: cs, s => do
    let u ← leg m i c.widths c.trace s
    if @decide (c.holds u) (c.dec u) then check m i cs u else none

/-- Every intermediate observation holds on the very same chain of steps. -/
def Chain (m : Map) (i : CpuId) : List (Checkpoint p) → State p → State p → Prop
  | [], s, t => s = t
  | c :: cs, s, t => ∃ u, Steps (Physical.machine p m i) s c.trace u ∧
      c.holds u ∧ Chain m i cs u t

theorem sound {m : Map} {i : CpuId} {cs : List (Checkpoint p)} {s t : State p}
    (ok : check m i cs s = some t) :
    Chain m i cs s t ∧ Steps (Physical.machine p m i) s (cs.flatMap trace) t := by
  induction cs generalizing s with
  | nil => cases ok; exact ⟨rfl, .refl _⟩
  | cons c cs ih =>
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨u, ran, tail⟩ := ok
    split at tail <;> try contradiction
    rename_i hit
    obtain ⟨chain, steps⟩ := ih tail
    have first := leg_sound ran
    exact ⟨⟨u, first, @of_decide_eq_true _ (c.dec u) hit, chain⟩, first.trans steps⟩

end Checkpoint

end Solver.EndToEnd.FullWrite
