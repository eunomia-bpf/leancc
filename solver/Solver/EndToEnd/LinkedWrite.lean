import Solver.EndToEnd.FullWrite
import Solver.EndToEnd.UserSegment
import Solver.Certificate.LinkedArrayReloc

/-! A selected application entry, a client call through an installed import
and two translated system calls. User stores reach RAM through the user view.
The kernel handler runs its decoded save, dispatch, exit work and restore; only
the system call service is assumed to follow the calling convention.
The client and library replays and the application path before them remain
explicit hypotheses. The caller's comparison of the returned count is replayed
from its own bytes; the paths into and out of it are still hypotheses. Termination after the second trap is outside the
statement. -/
namespace Solver.EndToEnd.LinkedWrite
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath FullWrite
open Solver.Binary.Artifact Solver.Certificate.LinkedArray
open LinkedBlock (cpu mirror)
open TranslatedBlock (tlb)

structure Fragment where
  pc : Nat
  chunks : Binary.Chunks

def Fragment.moves (f : Fragment) (bias : Nat) : List Binary.Stub.Move :=
  match Binary.summarize (bias + f.pc) f.chunks with
  | some (.entry ms) => ms
  | _ => []

/-- Bind the entire proposed instruction sequence to the same executable
mapping as the imported definition. Replay at the proposed runtime PC. -/
structure Checked (lib : File) (text : Binary.Artifact.Mapping) (bias : Nat)
    (f : Fragment) : Prop where
  low : text.base ≤ f.pc
  high : f.pc + f.chunks.flatten.length ≤ text.base + text.len
  bytes : lib.slice (text.off + (f.pc - text.base)) f.chunks.flatten.length = f.chunks.flatten
  decoded : Binary.summarize (bias + f.pc) f.chunks = some (.entry (f.moves bias))

/-- A move advances RIP by its decoded length even when it writes the
virtual stack. SYSCALL saves the address after its two-byte encoding. -/
def Fragment.resume (f : Fragment) (bias : Nat) : X86.Val :=
  (f.moves bias).foldl (fun pc m => pc + BitVec.ofNat 64 m.len)
    (BitVec.ofNat 64 (bias + f.pc)) + 2

theorem shuffle_pc (ms : List Binary.Stub.Move) (a : Arch.X86.State) :
    (Binary.Stub.shuffle ms a).isa.rip =
      ms.foldl (fun pc m => pc + BitVec.ofNat 64 m.len) a.isa.rip := by
  induction ms generalizing a with
  | nil => rfl
  | cons m ms ih =>
    rcases m with ⟨sz, reg, act, len⟩
    cases act <;> exact ih _

theorem Fragment.resume_eq {f : Fragment} {bias : Nat} {a : Arch.X86.State}
    (pc : a.isa.rip.toNat = bias + f.pc) :
    (Binary.Stub.shuffle (f.moves bias) a).isa.rip + 2 = f.resume bias := by
  rw [shuffle_pc, Fragment.resume, ← pc, BitVec.ofNat_toNat]
  rfl

structure Invocation where
  number : X86.Val
  fd : X86.Val
  exitNumber : X86.Val
  payload : List UInt8
  samples : List UInt8
  output : Fragment
  finish : Fragment

/-- Register sources before the library's decoded shuffle. -/
structure Inputs where
  number : X86.GPR
  fd : X86.GPR
  address : X86.GPR
  length : X86.GPR

def Inputs.read (r : Inputs) (a : Arch.X86.State) :=
  (a.isa.regs.get r.number, a.isa.regs.get r.fd, a.isa.regs.get r.address, a.isa.regs.get r.length)

variable {p : Platform} {c : Config}

/-- Install the file-backed executable range at the observed bias, leaving
the rest of the client store intact. The physical kernel loads last. -/
def provider (lib : File) (text : Binary.Artifact.Mapping) (bias : Nat)
    (prior : PhysicalMemory) : PhysicalMemory := fun a =>
  let base := bias + text.base
  if base ≤ a.toNat ∧ a.toNat < base + text.len then
    lib.data.read (text.off + (a.toNat - base))
  else prior a

/-- A finite byte check, independent of the client's initial store. -/
def installedCuts (l : Layout) (pi : Image.Image) (lib : File)
    (text : Binary.Artifact.Mapping) (bias : Nat) (cuts : List Binary.Slice) : Prop :=
  ∀ x ∈ cuts,
    TranslatedBlock.Maps l.space.user (l.space.restrict (fun _ => none)) x.pc x.pc x.bytes.length ∧
    ∀ j (hj : j < x.bytes.length),
      let a := (x.pc + j).toUInt64.toNat
      (Image.find pi a).isNone ∧ bias + text.base ≤ a ∧ a < bias + text.base + text.len ∧
      lib.data.read (text.off + (a - (bias + text.base))) = x.bytes[j]

/-- Client instructions survive all relocation orders, the provider overlay
and the physical image. Only file bytes of an executable segment qualify. -/
def clientCuts (l : Layout) (pi : Image.Image) (client : File)
    (code text : Binary.Artifact.Mapping) (bias : Nat) (rows : List Binary.Import.Row)
    (cuts : List Binary.Slice) : Prop :=
  ∀ x ∈ cuts,
    TranslatedBlock.Maps l.space.user (l.space.restrict (fun _ => none)) x.pc x.pc x.bytes.length ∧
    ∀ j (hj : j < x.bytes.length),
      let a := (x.pc + j).toUInt64
      (Image.find pi a.toNat).isNone ∧ ¬ (bias + text.base ≤ a.toNat ∧
        a.toNat < bias + text.base + text.len) ∧
      (∀ r ∈ rows, a.toBitVec ∉ X86.Mem.span .q (BitVec.ofNat 64 r.site)) ∧
      code.base ≤ a.toNat ∧ a.toNat < code.base + code.len ∧
      client.data.read (code.off + (a.toNat - code.base)) = x.bytes[j]

theorem bindClient {l : Layout} {pi img : Image.Image} {client : File}
    {code text : Binary.Artifact.Mapping} {bias : Nat} {rows order : List Binary.Import.Row}
    {cuts : List Binary.Slice} {store : X86.Mem}
    (ok : code.ok client) (mem : code.segment client ∈ img.segments)
    (loaded : Image.Loaded img (mirror store)) (perm : rows.Perm order)
    (checked : clientCuts l pi client code text bias rows cuts) (lib : File)
    {keep : Region} (cover : ∀ a : PhysAddr, code.base ≤ a.toNat →
      a.toNat < code.base + code.len → keep a = true) :
    UserSegment.Frozen keep l.space (fun _ => none)
      (Image.load pi (provider lib text bias (mirror (install store (BitVec.ofNat 64 bias) order))))
      cuts := by
  intro x hx
  obtain ⟨mapped, bytes⟩ := checked x hx
  refine ⟨x.pc, mapped, Image.fetch_of_bytes fun j hj => ?_, fun j hj => by
    obtain ⟨_, _, _, lo, hi, _⟩ := bytes j hj
    exact cover _ lo hi⟩
  let a := (x.pc + j).toUInt64
  obtain ⟨free, outside, apart, lo, hi, byte⟩ := bytes j hj
  have covers : (code.segment client).covers a.toNat = true := by
    change (decide (code.base ≤ a.toNat) && decide (a.toNat < code.base + code.size)) = true
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true lo,
      decide_eq_true (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left ok.2 _))⟩
  have src := loaded _ mem _ covers
  rw [UInt64.ofNat_toNat, Binary.Artifact.Mapping.segment,
    File.segment_byte _ _ _ _ _ _ _ ok.1 lo hi] at src
  simp only [Image.load, Option.isNone_iff_eq_none.mp free, provider, ite_eq_right outside]
  have same := install_frame store (BitVec.ofNat 64 bias) order a.toBitVec
    (fun r hr => apart r (perm.mem_iff.mpr hr))
  exact (congrArg UInt8.ofBitVec same).trans (src.trans byte)

def installedText (l : Layout) (pi : Image.Image) (lib : File)
    (text : Binary.Artifact.Mapping) (bias : Nat) (f : Fragment) : Prop :=
  installedCuts l pi lib text bias (Binary.layout (bias + f.pc) f.chunks)

theorem bindCuts {l : Layout} {pi : Image.Image} {lib : File}
    {text : Binary.Artifact.Mapping} {bias : Nat} {xs : List Binary.Slice}
    (checked : installedCuts l pi lib text bias xs) (prior : PhysicalMemory)
    {keep : Region} (cover : ∀ a : PhysAddr, bias + text.base ≤ a.toNat →
      a.toNat < bias + text.base + text.len → keep a = true) :
    UserSegment.Frozen keep l.space (fun _ => none)
      (Image.load pi (provider lib text bias prior)) xs := by
  intro x hx
  obtain ⟨mapped, bytes⟩ := checked x hx
  refine ⟨x.pc, mapped, Image.fetch_of_bytes fun j hj => ?_, fun j hj => by
    obtain ⟨_, lo, hi, _⟩ := bytes j hj
    exact cover _ lo hi⟩
  obtain ⟨free, lo, hi, byte⟩ := bytes j hj
  simp only [Image.load, Option.isNone_iff_eq_none.mp free, provider, ite_eq_left (And.intro lo hi)]
  exact byte

theorem bindText {l : Layout} {pi : Image.Image} {lib : File}
    {text : Binary.Artifact.Mapping} {bias : Nat} {f : Fragment}
    (checked : installedText l pi lib text bias f) (prior : PhysicalMemory)
    {keep : Region} (cover : ∀ a : PhysAddr, bias + text.base ≤ a.toNat →
      a.toNat < bias + text.base + text.len → keep a = true) :
    UserSegment.Frozen keep l.space (fun _ => none)
      (Image.load pi (provider lib text bias prior)) (Binary.layout (bias + f.pc) f.chunks) :=
  bindCuts checked prior cover

/-- An unchanged translated view preserves every bound instruction,
including cuts crossing page boundaries. -/
theorem preserve_text {space : Privilege.Space} {entries : Tlb} {m n : PhysicalMemory}
    {cuts : List Binary.Slice} {keep : Region}
    (same : userRead space entries n = userRead space entries m)
    (bound : UserSegment.Frozen keep space entries m cuts) :
    UserSegment.Frozen keep space entries n cuts := by
  intro x hx
  obtain ⟨pa, mapped, bytes, kept⟩ := bound x hx
  refine ⟨pa, mapped, Eq.trans (Image.fetch_congr ?_) bytes, kept⟩
  intro j hj
  have read := congrFun same ⟨(x.pc + j).toUInt64⟩
  rw [userRead, userRead, mapped j hj] at read
  exact Option.some.inj read

/-- Write-protected frames: the supervisor interval, the installed library
text and the client's executable segment. -/
def textFrames (l : Layout) (text code : Binary.Artifact.Mapping) (bias : Nat) : Region := fun a =>
  l.priv a || decide (bias + text.base ≤ a.toNat ∧ a.toNat < bias + text.base + text.len) ||
    decide (code.base ≤ a.toNat ∧ a.toNat < code.base + code.len)

theorem lookup_target {slot pc kind target : Nat} {bytes : List UInt8}
    (row : UserCopy.lookup slot pc kind bytes = some target) : target < 2^64 := by
  unfold UserCopy.lookup at row
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at row
  obtain ⟨_, _, _, ok, rfl⟩ := row
  simp only [guard] at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · cases ok

export FullWrite (launch)

/-- Client registers naming the payload before the call sequence. -/
structure Payload where
  address : X86.GPR
  length : X86.GPR

/-- Only the payload bytes are required, named by the client's own registers
and read from the RAM which the kernel will copy, after the user stores of the
replayed path. The descriptor comes from the decoded instructions. -/
def Prepared (x : Context p c) (v : Invocation) (src : Payload) (s : LinkedBlock.State p)
    (ram : PhysicalMemory) : Prop :=
  (List.range ((cpu s x.i).regs.get src.length).toNat).mapM (fun j =>
    userRead x.space (tlb s x.i) ram
      ⟨(((cpu s x.i).regs.get src.address).toNat + j).toUInt64⟩) = some v.payload

/-- For every input CPU the client sequence sets the descriptor and passes
the named payload registers as the second and third arguments. -/
def Supplies (setup : List Binary.Slice) (src : Payload) (v : Invocation) : Prop :=
  ∀ a : _root_.X86.Cpu,
    let t := setup.foldl UserSegment.project { a with rip := 0 }
    t.regs.get .rdi = v.fd ∧ t.regs.get .rsi = a.regs.get src.address ∧
    t.regs.get .rdx = a.regs.get src.length

/-- Replaying the client sequence yields both import-time facts. -/
theorem supply {x : Context p c} {v : Invocation} {src : Payload} {setup cuts : List Binary.Slice}
    {s t : LinkedBlock.State p} {keep : Region} {ram : PhysicalMemory}
    (supplies : Supplies setup src v)
    (follow : UserSegment.follow x.space keep x.i setup s = some t)
    (bound : UserSegment.Frozen keep x.space (tlb s x.i) s.memory setup)
    (ready : Prepared x v src s ram) :
    Steps (UserSegment.machine p x.space x.i (cuts ++ setup) keep) s
      (List.replicate setup.length .tau) t ∧
    (cpu t x.i).regs.get .rdi = v.fd ∧
    buffer x.space (tlb t x.i) ram (t.cpus x.i).arch = some v.payload := by
  obtain ⟨run, effect⟩ := UserSegment.follow_sound (cuts := cuts ++ setup) follow bound
    (fun _ h => List.mem_append_right _ h)
  obtain ⟨cache, _⟩ := UserSegment.replay run
  have facts := supplies (cpu s x.i)
  dsimp only at facts
  rw [effect] at facts
  obtain ⟨descriptor, address, length⟩ := facts
  change (cpu t x.i).regs.get .rsi = _ at address
  change (cpu t x.i).regs.get .rdx = _ at length
  refine ⟨run, descriptor, ?_⟩
  unfold buffer prefixBytes count
  change (List.range ((cpu t x.i).regs.get .rdx).toNat).mapM (fun j =>
    userRead x.space (tlb t x.i) ram
      ⟨(((cpu t x.i).regs.get .rsi).toNat + j).toUInt64⟩) = _
  rw [address, length, cache]
  exact ready

/-- A property of the decoded route for every input CPU. The projection
is used only after replay establishes that the actual branches followed it. -/
def Forwards (route : List Binary.Slice) (r : Inputs) (v : Invocation) : Prop :=
  ∀ a : _root_.X86.Cpu, a.regs.get .rdi = v.fd →
    let t := route.foldl UserSegment.project { a with rip := 0 }
    t.stopped = false ∧ t.regs.get r.number = v.number ∧ t.regs.get r.fd = a.regs.get .rdi ∧
    t.regs.get r.address = a.regs.get .rsi ∧ t.regs.get r.length = a.regs.get .rdx

/-- Installed instructions at both ends of the caller path. The middle
may cross images, return through the stack, and branch on runtime data. -/
structure ReturnRoute where
  resume : Binary.Slice
  transfer : Binary.Slice

def ReturnRoute.Checked (q : ReturnRoute) (v : Invocation) (bias : Nat) : Prop :=
  q.resume.pc = (v.output.resume bias).toNat ∧
  (∃ op, Binary.decode q.resume.bytes = some (.user op) ∧
    ∀ a : _root_.X86.Cpu, (_root_.X86.step op a).mem = a.mem) ∧
  UserSegment.Lands q.transfer [] (bias + v.finish.pc)

/-! ### The caller's comparison of the returned count, from its bytes -/

/-- Registers at the caller's comparison: the returned count and the requested
count are one value, and every other register is arbitrary. -/
def statusStart (pc : Nat) : Dispatch.Sym :=
  { pc := BitVec.ofNat 64 pc, regs := [(.rax, some .count), (.r15, some .count)], cells := [] }

/-- A finite check of the fetched instructions: replay from equal counts takes
every branch along the proposed cuts and leaves zero in the status register. -/
def StatusChecked : List Binary.Slice → Prop
  | [] => False
  | q :: qs => (∀ x ∈ q :: qs, Dispatch.masked x = false) ∧
    (Dispatch.symRun ⟨[], [], [], 0⟩ (q :: qs) (statusStart q.pc)).bind (·.get .rbp) =
      some (.lit 0)

instance : ∀ cuts, Decidable (StatusChecked cuts)
  | [] => isFalse id
  | _ :: _ => inferInstanceAs (Decidable (_ ∧ _))

private theorem exec_run {cuts : List Binary.Slice} (plain : ∀ x ∈ cuts, Dispatch.masked x = false)
    (a : _root_.X86.Cpu) : Dispatch.exec cuts a = UserSegment.run cuts a := by
  induction cuts generalizing a with
  | nil => rfl
  | cons q qs ih =>
    have rest := ih (fun x hx => plain x (.tail _ hx))
    simp only [Dispatch.exec, Dispatch.kstep, UserSegment.run, plain q (.head _),
      Bool.false_eq_true, ↓reduceIte]
    split <;> try rfl
    cases Binary.decode q.bytes with
    | none => rfl
    | some i => cases i <;> first | exact rest _ | rfl

/-- The decoded comparison runs from any live CPU at its first instruction
whose result and requested count agree, and it computes status zero. -/
theorem StatusChecked.zero {q : Binary.Slice} {qs : List Binary.Slice}
    (checked : StatusChecked (q :: qs)) (a : _root_.X86.Cpu) (live : a.stopped = false)
    (at_ : a.rip.toNat = q.pc) {count : X86.Val} (result : a.regs.get .rax = count)
    (requested : a.regs.get .r15 = count) :
    ∃ b, UserSegment.run (q :: qs) a = some b ∧ b.regs.get .rbp = 0 := by
  obtain ⟨plain, replayed⟩ := checked
  rw [Option.bind_eq_some_iff] at replayed
  obtain ⟨last, path, status⟩ := replayed
  let e : Dispatch.Env := ⟨a.regs, a.mem, a.gsBase, 0, count⟩
  have sound : Dispatch.Sound e ⟨[], [], [], 0⟩ :=
    ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h), Nat.zero_le _⟩
  have models : Dispatch.Models e ⟨[], [], [], 0⟩ (statusStart q.pc) a := by
    refine ⟨?_, live, rfl, fun r t h => ?_, fun _ _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h)⟩
    · change a.rip = BitVec.ofNat 64 q.pc
      rw [← at_, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have unfolded : (statusStart q.pc).get r =
          if r = .rax then some .count else if r = .r15 then some .count else some (.reg r) := by
        cases r <;> rfl
      rw [unfolded] at h
      split at h
      · rename_i eq
        subst r
        cases h
        exact result
      · split at h
        · rename_i eq
          subst r
          cases h
          exact requested
        · cases h
          rfl
  obtain ⟨b, ran, final⟩ := Dispatch.symRun_sound models sound path
  exact ⟨b, (exec_run plain a).symm.trans ran, final.regs _ _ status⟩

/-- What the runtime still owes around the decoded comparison: a replayable
return path which preserves the result and the requested count, and a cleanup
and exit path which carries the computed status into the first argument. The
status itself is not an input. -/
def Continuation (x : Context p c) (q : ReturnRoute) (v : Invocation)
    (status : List Binary.Slice) (keep : Region) (u : LinkedBlock.State p) : Prop :=
  ∃ before after y w z, UserSegment.Frozen keep x.space (tlb u x.i) u.memory (before ++ after) ∧
    UserSegment.follow x.space keep x.i (q.resume :: before) u = some y ∧
    (cpu y x.i).regs.get .rax = (cpu u x.i).regs.get .rax ∧
    (cpu y x.i).regs.get .r15 = BitVec.ofNat 64 v.payload.length ∧
    UserSegment.follow x.space keep x.i status y = some w ∧
    UserSegment.follow x.space keep x.i (after ++ [q.transfer]) w = some z ∧
    (cpu z x.i).regs.get .rdi = (cpu w x.i).regs.get .rbp

/-- SYSRET supplies the running CPU. Fetch and execute the first instruction
even without a witness for the caller's stack or subsequent branches. -/
theorem resume_step {q : ReturnRoute} {v : Invocation} {bias : Nat}
    {space : Privilege.Space} {cfg : Arch.X86.Config} {i : CpuId} {w u : LinkedBlock.State p}
    (checked : q.Checked v bias)
    (ret : (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u)
    (pc : (cpu u i).rip = v.output.resume bias)
    (bound : SyscallEntry.BoundText space (tlb u i) u.memory [q.resume]) (keep : Region) :
    ∃ t, Steps (UserSegment.machine p space i [q.resume] keep) u [.tau] t := by
  obtain ⟨start, ⟨op, dec, quiet⟩, _⟩ := checked
  have at_ : (cpu u i).rip.toNat = q.resume.pc := (congrArg BitVec.toNat pc).trans start.symm
  obtain ⟨pa, maps, bytes⟩ := bound _ (.head _)
  obtain ⟨last, got⟩ := TranslatedBlock.read_mapped u.memory maps
  rw [bytes, ← at_] at got
  have stepped : UserSegment.next space keep i op u =
      some (UserSegment.advance i u op u.memory) := by
    rw [UserSegment.next, quiet, UserSegment.store_self]
    rfl
  exact ⟨_, Steps.single ⟨op, ⟨_, .head _, at_.symm, _, last, got, dec⟩,
    UserSegment.return_live ret, rfl, stepped⟩⟩

def ExitRequest (x : Context p c) (q : ReturnRoute)
    (v : Invocation) (bias : Nat) (keep : Region) (u : LinkedBlock.State p) : Prop :=
  ∃ middle y z,
    let cuts := q.resume :: middle ++ [q.transfer]
    Steps (UserSegment.machine p x.space x.i cuts keep) u
      (List.replicate cuts.length .tau) y ∧
    (y.cpus x.i).arch.mode = .user ∧
    Steps (SyscallEntry.stubMachine p x.space (tlb y x.i)
      (Binary.layout (bias + v.finish.pc) v.finish.chunks)) y
      (List.replicate (v.finish.moves bias).length .tau ++
        [.vis (.syscallEnter x.i v.exitNumber.toNat)]) z ∧
    (z.cpus x.i).arch.mode = .kernel ∧ (cpu z x.i).regs.get .rdi = 0

/-- The dispatch and import reads use the same post-installation store.
One replay covers the client call sequence and the library route to the
output stub. The return to the final stub is supplied separately. -/
def Certificate (client lib kernel : File) (img : Image.Image)
    (array : Symbol) (targets : List Symbol) (idx : Fin targets.length)
    (rows : List Binary.Import.Row) (row : Binary.Import.Row)
    (site : UserCopy.Site) (bias : Nat) (r : Inputs) (v : Invocation) (device : Config)
    (l : Layout) (setup route : List Binary.Slice) (src : Payload) (q : ReturnRoute)
    (h : Handler) (k : Dispatch.Code) (status : List Binary.Slice) : Prop :=
  UserCopy.Receipt kernel site ∧
  h.Checked ∧ h.Placed l ∧ k.Checked h v.number ∧ k.Placed l ∧
  _root_.X86.canonical (v.output.resume bias) = true ∧
  (∀ a, SyscallEntry.args (Binary.Stub.shuffle (v.output.moves bias) a) = r.read a) ∧
  (∀ i d, observe device i d (trace device i d v.samples v.payload) = v.payload) ∧
  ∃ pi text code, Image.parse kernel.bytes true = some pi ∧
  (∀ before, l.Text (Image.load pi before) ∧ h.Text l (Image.load pi before) ∧
    k.Text l (Image.load pi before)) ∧
  l.Valid site v.payload.length (v.output.resume bias) ∧
  installedText l pi lib text bias v.output ∧ installedText l pi lib text bias v.finish ∧
  installedCuts l pi lib text bias route ∧ Forwards route r v ∧
  route.head?.map (·.pc) = some (bias + row.pc) ∧ Supplies setup src v ∧
  (code.ok client ∧ code.segment client ∈ img.segments ∧
    clientCuts l pi client code text bias rows setup) ∧
  installedCuts l pi lib text bias [q.resume, q.transfer] ∧ q.Checked v bias ∧
  StatusChecked status ∧ clientCuts l pi client code text bias rows status ∧
  (∀ s ∈ status, targets[idx].addr ≤ s.pc ∧
    s.pc + s.bytes.length ≤ targets[idx].addr + targets[idx].size) ∧
  ∀ (prior : X86.Mem) (order : List Binary.Import.Row), rows.Perm order →
    let m := install (LinkedPointer.store img prior) (BitVec.ofNat 64 bias) order
    let app := (layout array.addr targets.length).load (mirror m) idx.val
    let fn := m.readSize .q (BitVec.ofNat 64 row.site)
    app = targets[idx].addr ∧ targets[idx].matches client true = true ∧
    fn = BitVec.ofNat 64 bias + BitVec.ofNat 64 row.pc ∧
    Binary.Import.Receipt client lib text row ∧
    Checked lib text bias v.output ∧ Checked lib text bias v.finish ∧
    ∀ (p : Platform) (env : Context p device) (cuts : List Binary.Slice)
        (seed entry : LinkedBlock.State p) (first : Trace),
      let x := { env with layout := l }
      let keep := textFrames l text code bias
      let start := launch seed x.i l (Image.load pi (provider lib text bias (mirror m))) m
      let b := Binary.Stub.shuffle (v.output.moves bias) x.arch
      (cpu start x.i).rip.toNat = app →
      Steps (UserSegment.machine p x.space x.i cuts keep) start first entry →
      UserSegment.follow x.space keep x.i (setup ++ route) entry = some x.s →
      x.arch.isa.rip.toNat = bias + v.output.pc → Prepared x v src entry x.s.memory →
      Handled x b h k →
      (cpu start x.i).rip.toNat = targets[idx].addr ∧
      (∃ wrapper, UserSegment.follow x.space keep x.i setup entry = some wrapper ∧
        (cpu wrapper x.i).rip = BitVec.ofNat 64 bias + BitVec.ofNat 64 row.pc ∧
        (cpu wrapper x.i).regs.get .rdi = v.fd) ∧
      Steps (UserSegment.machine p x.space x.i (cuts ++ setup ++ route) keep) start
        (first ++ List.replicate setup.length .tau ++ List.replicate route.length .tau) x.s ∧
      ∃ u, Completed x v.output.chunks (v.output.moves bias) v.number v.fd v.payload v.samples u ∧
        (cpu u x.i).rip = v.output.resume bias ∧
        (∃ t, Steps (UserSegment.machine p x.space x.i [q.resume] keep) u [.tau] t) ∧
        (Continuation x q v status keep u → ExitRequest x q v bias keep u)

theorem linked {client lib kernel : File} {img : Image.Image}
    {array : Symbol} {targets : List Symbol} (idx : Fin targets.length)
    {rows : List Binary.Import.Row} {row : Binary.Import.Row} {text : Binary.Artifact.Mapping}
    {site : UserCopy.Site} {bias : Nat} {r : Inputs} {v : Invocation}
    {l : Layout} {pi : Image.Image}
    (dispatch : Preserved client lib img array targets rows)
    (slots : Installed client lib rows) (member : row ∈ rows)
    (binding : Binary.Import.Receipt client lib text row)
    (copy : UserCopy.Receipt kernel site)
    (out : Checked lib text bias v.output) (last : Checked lib text bias v.finish)
    (canonical : _root_.X86.canonical (v.output.resume bias) = true)
    (abi : ∀ a, SyscallEntry.args (Binary.Stub.shuffle (v.output.moves bias) a) = r.read a)
    (exitABI : ∀ a, let b := Binary.Stub.shuffle (v.finish.moves bias) a
      b.isa.regs.get .rax = v.exitNumber ∧ b.isa.regs.get .rdi = a.isa.regs.get .rdi)
    (valid : c.valid = true) (enough : v.payload.length ≤ v.samples.countP c.ready)
    (parsed : Image.parse kernel.bytes true = some pi)
    (sites : ∀ before, l.Text (Image.load pi before))
    (layout : l.Valid site v.payload.length (v.output.resume bias))
    (writeText : installedText l pi lib text bias v.output)
    (exitText : installedText l pi lib text bias v.finish)
    {route : List Binary.Slice} (routeText : installedCuts l pi lib text bias route)
    (forward : Forwards route r v)
    (head : route.head?.map (·.pc) = some (bias + row.pc))
    {setup : List Binary.Slice} {src : Payload} (supplies : Supplies setup src v)
    {code : Binary.Artifact.Mapping} (codeOk : code.ok client)
    (codeMem : code.segment client ∈ img.segments)
    (setupText : clientCuts l pi client code text bias rows setup) {q : ReturnRoute}
    (returnText : installedCuts l pi lib text bias [q.resume, q.transfer])
    (checked : q.Checked v bias) {h : Handler} (frame : h.Checked) (placed : h.Placed l)
    (handlerText : ∀ before, h.Text l (Image.load pi before)) {k : Dispatch.Code}
    (body : k.Checked h v.number) (bodyPlaced : k.Placed l)
    (bodyText : ∀ before, k.Text l (Image.load pi before))
    {status : List Binary.Slice} (compared : StatusChecked status)
    (statusText : clientCuts l pi client code text bias rows status)
    (inside : ∀ s ∈ status, targets[idx].addr ≤ s.pc ∧
      s.pc + s.bytes.length ≤ targets[idx].addr + targets[idx].size) :
    Certificate client lib kernel img array targets idx rows row site bias r v c l
      setup route src q h k status := by
  refine ⟨copy, frame, placed, body, bodyPlaced, canonical, abi,
    fun i d => complete c i d _ _ enough, ?_⟩
  have copy' := copy
  obtain ⟨_, _, img', _, parsed', verified⟩ := copy
  have same : img' = pi := Option.some.inj (parsed'.symm.trans parsed)
  subst img'
  refine ⟨pi, text, code, parsed,
    fun before => ⟨sites before, handlerText before, bodyText before⟩, layout, writeText, exitText,
    routeText, forward, head, supplies, ⟨codeOk, codeMem, setupText⟩, returnText, checked,
    compared, statusText, inside, ?_⟩
  intro prior order perm m app fn
  have dispatchPC : app = targets[idx].addr := by
    apply dispatch.2.2 (LinkedPointer.store img prior) (dispatch.1.2.2.2.1 prior) _ _ idx.val idx.isLt
    intro w hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact List.mem_map_of_mem (perm.mem_iff.mpr hs)
  have fnPC := (slots.2 (LinkedPointer.store img prior) (BitVec.ofNat 64 bias) order perm row member).2
  have loaded := dispatch.1.2.2.2.1 prior
  refine ⟨dispatchPC, (dispatch.1.2.2.2.2 _ loaded idx.val idx.isLt).2.1, fnPC,
    binding, out, last, ?_⟩
  intro p env cuts seed entry first x keep start b atApp left replayed pc prepared handled
  let before := provider lib text bias (mirror m)
  have guarded : ∀ pa, l.priv pa = true → keep pa = true := by
    intro pa h
    simp [keep, textFrames, h]
  have libFrames : ∀ a : PhysAddr, bias + text.base ≤ a.toNat →
      a.toNat < bias + text.base + text.len → keep a = true := by
    intro a lo hi
    simp [keep, textFrames, lo, hi]
  have codeFrames : ∀ a : PhysAddr, code.base ≤ a.toNat →
      a.toNat < code.base + code.len → keep a = true := by
    intro a lo hi
    simp [keep, textFrames, lo, hi]
  have initial : tlb start x.i = (fun _ => none) := by
    funext a; simp [start, launch, tlb, replaceCpu]
  have resume := Fragment.resume_eq (a := x.arch) pc
  rw [UserSegment.follow_append, Option.bind_eq_some_iff] at replayed
  obtain ⟨wrapper, client, follow⟩ := replayed
  obtain ⟨cacheE, _, _, ramE⟩ := UserSegment.replay left
  have setupBound : UserSegment.Frozen keep x.space (tlb entry x.i) entry.memory setup := by
    rw [cacheE, initial]
    exact (bindClient codeOk codeMem loaded perm setupText lib codeFrames).agree ramE
  obtain ⟨called, descriptor, source⟩ :=
    supply (cuts := cuts) supplies client setupBound prepared
  have atFn : (cpu wrapper x.i).rip = fn := by
    cases route with
    | nil => cases head
    | cons y ys =>
      have at_ := (UserSegment.follow_head follow).trans (Option.some.inj head)
      refine Eq.trans ?_ fnPC.symm
      rw [← BitVec.ofNat_add, ← at_, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have through : Steps (UserSegment.machine p x.space x.i (cuts ++ setup ++ route) keep) start
      (first ++ List.replicate setup.length .tau ++ List.replicate route.length .tau) x.s := by
    have routeBound : UserSegment.Frozen keep x.space (tlb wrapper x.i) wrapper.memory route := by
      have done := UserSegment.replay ((UserSegment.append_cuts setup left).trans called)
      rw [done.1, initial]
      exact (bindCuts routeText (mirror m) libFrames).agree done.2.2.2
    exact (UserSegment.append_cuts route ((UserSegment.append_cuts setup left).trans called)).trans
      (UserSegment.follow_sound follow routeBound (fun _ h => List.mem_append_right _ h)).1
  obtain ⟨_, _, _, atSite⟩ := UserSegment.replay through
  change ∀ pa, keep pa = true → x.s.memory pa = Image.load pi before pa at atSite
  have site' : UserCopy.Verified site x.s.memory := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, textOwned, recordOwned, _, _⟩ := layout
    obtain ⟨_, _, img', _, parsed', receipt⟩ := copy'
    cases Option.some.inj (parsed'.symm.trans parsed)
    obtain ⟨op, row', _, _⟩ := receipt before
    have kept (base len : Nat) (own : ∀ k < len, l.priv (base+k).toUInt64 = true) :
        Image.fetch x.s.memory base len = Image.fetch (Image.load pi before) base len :=
      Image.fetch_congr fun k hk => atSite _ (guarded _ (own k hk))
    exact UserCopy.verified (by rw [kept _ _ textOwned]; exact op)
      (by rw [kept _ _ recordOwned]; exact row') (lookup_target row')
  obtain ⟨run, u, done⟩ := execute x valid enough (by rw [pc]; exact out.decoded)
    ((UserSegment.append_cuts setup left).trans called) follow site' guarded
    (bindCuts routeText (mirror m) libFrames)
    (by rw [pc]; exact bindText writeText (mirror m) libFrames) descriptor source
    (by
      intro a z fd _ same
      have facts := forward a fd
      dsimp only at facts
      rw [same] at facts
      obtain ⟨live, number, desc, address, length⟩ := facts
      exact ⟨live, (abi z).trans (Prod.ext number (Prod.ext (desc.trans fd) (Prod.ext address length)))⟩)
    (by rw [resume]; exact canonical) (sites before)
    (by rw [resume]; exact layout) (fun call => handled.ready frame body call)
  obtain ⟨cold, _, _, _⟩ := UserSegment.replay run
  refine ⟨atApp.trans dispatchPC, ⟨wrapper, client, atFn.trans fnPC, descriptor⟩, through, u, done, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ret, resumedRam, _, resumed, amount, view, _⟩ := done
  have coldU : tlb u x.i = (fun _ => none) := by
    rw [UserSegment.return_cache ret]
    refine Eq.trans ?_ (cold.trans initial)
    funext a; simp [Context.w, tlb, replaceCpu]
  rw [cold, initial] at view
  have imageU (cuts' : List Binary.Slice)
      (frozen : UserSegment.Frozen keep x.space (fun _ => none) (Image.load pi before) cuts') :
      UserSegment.Frozen keep x.space (tlb u x.i) u.memory cuts' := by
    rw [coldU, resumedRam]
    exact preserve_text view (frozen.agree atSite)
  have edges := imageU _ (bindCuts returnText (mirror m) libFrames)
  refine ⟨resumed.trans resume, resume_step checked ret (resumed.trans resume)
    (fun _ h => edges.bound _ (List.mem_append_left [q.transfer] h)) keep, ?_⟩
  intro cont
  obtain ⟨early, late, ret', w, y, boundMiddle, back, result, requested, compare, out, carried⟩ := cont
  have statusBound := imageU status (bindClient codeOk codeMem loaded perm statusText lib codeFrames)
  have zero : (cpu w x.i).regs.get .rbp = 0 := by
    cases status with
    | nil => exact compared.elim
    | cons s ss =>
      have ran := UserSegment.follow_run compare
      have start : (cpu ret' x.i).rip.toNat = s.pc ∧ (cpu ret' x.i).stopped = false := by
        apply Classical.byContradiction
        intro h
        simp only [UserSegment.run, ite_eq_right h] at ran
        cases ran
      have full : (cpu u x.i).regs.get .rax = BitVec.ofNat 64 v.payload.length := by
        rw [← amount, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      obtain ⟨b, computed, status0⟩ := StatusChecked.zero compared _ start.2 start.1
        (result.trans full) requested
      exact Option.some.inj (ran.symm.trans computed) ▸ status0
  let middle := early ++ status ++ late
  have whole : UserSegment.follow x.space keep x.i (q.resume :: middle ++ [q.transfer]) u =
      some y := by
    have split : q.resume :: middle ++ [q.transfer] =
        (q.resume :: early) ++ status ++ (late ++ [q.transfer]) := by
      simp only [middle, List.cons_append, List.append_assoc]
    rw [split, UserSegment.follow_append, UserSegment.follow_append, back]
    simp only [Option.bind_some, compare]
    exact out
  have textPath : UserSegment.Frozen keep x.space (tlb u x.i) u.memory
      (q.resume :: middle ++ [q.transfer]) := by
    intro cut h
    simp only [middle, List.cons_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | ((h | h) | h) | rfl
    · exact edges _ (.head _)
    · exact boundMiddle _ (List.mem_append_left _ h)
    · exact statusBound _ h
    · exact boundMiddle _ (List.mem_append_right _ h)
    · exact edges _ (.tail _ (.head _))
  obtain ⟨rip, live⟩ := checked.2.2.result (UserSegment.follow_run whole)
  have continuation := (UserSegment.follow_sound (cuts := q.resume :: middle ++ [q.transfer])
    whole textPath (List.Subset.refl _)).1
  obtain ⟨cacheY, mode, sce, ramY⟩ := UserSegment.replay continuation
  have coldY := cacheY.trans coldU
  have bound : SyscallEntry.BoundText x.space (tlb y x.i) y.memory
      (Binary.layout (bias + v.finish.pc) v.finish.chunks) := by
    have atU := imageU _ (bindText exitText (mirror m) libFrames)
    rw [cacheY]
    exact (atU.agree ramY).bound
  obtain ⟨user, enabled⟩ := UserSegment.returned ret
  rw [zero] at carried
  let a : Arch.X86.State := (y.cpus x.i).arch
  let ms := v.finish.moves bias
  have lifted := (Binary.summarize_sound last.decoded).2
  rw [← rip, BitVec.ofNat_toNat] at lifted
  rw [← rip] at bound
  have enters := Binary.Stub.enters (g := Binary.chain a.isa.rip (Binary.Stub.entry ms))
    ms x.i a (List.Subset.refl _) live (sce.trans enabled)
  obtain ⟨z, steps, arch, _⟩ := SyscallEntry.translated lifted enters (s := y) rfl bound
  obtain ⟨number, code'⟩ := exitABI a
  have frame' := (Binary.Stub.trap_frame ms a).2.2.2 .rdi (by decide) (by decide)
  refine ⟨middle, y, z, continuation, mode.trans user, ?_, ?_, ?_⟩
  · rw [← rip]
    simpa only [Binary.Stub.trace, ms, number] using steps
  · rw [arch]
    rfl
  · unfold cpu
    rw [arch]
    exact frame'.trans (code'.trans carried)

/-! ### Concrete invocation from an initialized address space

The loader uses random access to the file trees, including non-executable
data. Segment lists must be exactly those parsed from the input files.
Dynamic state is supplied once, before the first instruction. -/
structure Object where
  file : File
  entry : Nat
  loads : List (Binary.Artifact.Mapping × Bool)

def Object.valid (o : Object) (physical : Bool) : Prop :=
  Image.parse o.file.bytes physical = some ⟨o.entry, o.loads.map
    (fun r => r.1.segment o.file r.2)⟩ ∧ ∀ r ∈ o.loads, r.1.ok o.file

def Object.read (o : Object) (a : Nat) : Option UInt8 := do
  let (r, _) ← o.loads.find? fun (r, _) => r.base ≤ a && a < r.base + r.size
  return if a < r.base + r.len then o.file.data.read (r.off + (a - r.base)) else 0

def closedPlatform : Platform :=
  ⟨.x86_64, .sequential, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

abbrev Snapshot := LinkedBlock.State closedPlatform

structure Boot where
  client : Object
  library : Object
  kernel : Object
  layout : Layout
  bias : Nat
  rows : List Binary.Import.Row
  words : List (Nat × Nat)
  frozen : Region
  start : Nat
  regs : X86.Regs
  tls : X86.Val

def Boot.load (b : Boot) (pa : PhysAddr) : UInt8 :=
  let a := pa.toNat
  (b.kernel.read a <|> (if b.bias ≤ a then b.library.read (a - b.bias) else none)
    <|> b.client.read a).getD 0

/-- Physical addresses and little-endian words, including the resolved
import slots. Frozen bytes are always taken from the file maps. -/
def Boot.ram (b : Boot) : PhysicalMemory := fun pa =>
  if b.frozen pa then b.load pa else
    let ws := b.rows.map (fun r => (r.site, b.bias + r.pc)) ++ b.words
    match ws.find? (fun w => w.1 ≤ pa.toNat && pa.toNat < w.1 + 8) with
    | some w => UInt8.ofNat (w.2 >>> (8 * (pa.toNat - w.1)))
    | none => b.load pa

def Boot.map (b : Boot) : UserSegment.Physical.Map := ⟨b.layout.space, b.frozen, b.ram, false⟩

def Boot.initial (b : Boot) : Snapshot where
  cpus := fun _ =>
    ⟨⟨{ rip := BitVec.ofNat 64 b.start, regs := b.regs, fsBase := b.tls }, .user,
      (fun | .cr0 => 0x80050033 | .cr4 => 0x620 | _ => 0),
      (fun | .lstar => BitVec.ofNat 64 b.layout.entry | .efer => 0xd01
           | .fmask => 0x47700 | _ => 0), 0x202, false, []⟩, [], fun _ => none, ()⟩
  memory := b.ram
  memorySys := ()
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

def Boot.valid (b : Boot) : Prop :=
  b.client.valid false ∧ b.library.valid false ∧ b.kernel.valid true ∧
  Imports b.client.file b.library.file b.rows ∧ b.start < 2^64 ∧ b.layout.entry < 2^64

def InitialEnv (b : Boot) (s : Snapshot) : Prop :=
  b.valid ∧ s = b.initial ∧ (s.cpus 0).arch.mode = .user ∧
  Separate b.layout.space (TranslatedBlock.tlb s 0) b.layout.priv

theorem nonempty {b : Boot} (h : b.valid) : ∃ s, InitialEnv b s :=
  ⟨b.initial, h, rfl, rfl, b.layout.separate⟩

/-- The witness contains instruction lengths, never branch targets to
install into RIP. The addresses below are observations. -/
structure Route where
  dispatch : List Nat
  app : Nat
  request : List Nat
  number : X86.Val
  fd : X86.Val
  payload : List UInt8
  service : ServicePath
  compare : List Nat
  statusPC : Nat
  statusReg : X86.GPR
  finish : List Nat
  exitNumber : X86.Val
  terminate : List Nat
  destination : Nat

def Route.exitTrace (q : Route) : Trace :=
  .vis (.syscallEnter 0 q.exitNumber.toNat) :: List.replicate (q.terminate.length - 1) .tau

def Route.check (q : Route) (b : Boot) : Option Snapshot := do
  let m := b.map
  let a ← leg m 0 q.dispatch (silent q.dispatch) b.initial
  guard ((cpu a 0).rip.toNat = q.app)
  let s ← leg m 0 q.request (silent q.request) a
  guard ((cpu s 0).regs.get .rax = q.number ∧ (cpu s 0).regs.get .rdi = q.fd ∧
    (cpu s 0).regs.get .rdx = BitVec.ofNat 64 q.payload.length ∧
    WritePath.buffer b.layout.space (TranslatedBlock.tlb s 0) s.memory (s.cpus 0).arch =
      some q.payload)
  let u ← q.service.check m 0 q.number (BitVec.ofNat 64 q.payload.length) s
  let v ← leg m 0 q.compare (silent q.compare) u
  guard ((cpu v 0).rip.toNat = q.statusPC ∧ (cpu v 0).regs.get q.statusReg = 0)
  let y ← leg m 0 q.finish (silent q.finish) v
  guard ((cpu y 0).regs.get .rax = q.exitNumber ∧ (cpu y 0).regs.get .rdi = 0)
  let z ← leg m 0 q.terminate q.exitTrace y
  guard ((z.cpus 0).arch.mode = .kernel ∧ (cpu z 0).rip.toNat = q.destination ∧
    (cpu z 0).regs.get .rdi = 0)
  return z

/-- One connected execution. Its final observation is the supervisor
handoff of the exit status, before task teardown. -/
def Closed (b : Boot) (q : Route) : Prop :=
  let machine := UserSegment.Physical.machine closedPlatform b.map 0
  ∃ s₀ a s u v y z : Snapshot,
    InitialEnv b s₀ ∧ Steps machine s₀ (silent q.dispatch) a ∧ (cpu a 0).rip.toNat = q.app ∧
    Steps machine a (silent q.request) s ∧
    Call b.layout.space (TranslatedBlock.tlb s 0) s.memory (s.cpus 0).arch
      q.number q.fd q.payload ∧
    (cpu s 0).regs.get .rdx = BitVec.ofNat 64 q.payload.length ∧
    q.service.Handled b.map 0 q.number (BitVec.ofNat 64 q.payload.length) s u ∧
    Steps machine u (silent q.compare) v ∧ (cpu v 0).rip.toNat = q.statusPC ∧
    (cpu v 0).regs.get q.statusReg = 0 ∧
    Steps machine v (silent q.finish) y ∧ (cpu y 0).regs.get .rax = q.exitNumber ∧
    (cpu y 0).regs.get .rdi = 0 ∧ Steps machine y q.exitTrace z ∧
    (z.cpus 0).arch.mode = .kernel ∧ (cpu z 0).rip.toNat = q.destination ∧
    (cpu z 0).regs.get .rdi = 0

theorem closed {b : Boot} {q : Route} (valid : b.valid) (ok : (q.check b).isSome = true) :
    Closed b q := by
  obtain ⟨z, done⟩ := Option.isSome_iff_exists.mp ok
  simp only [Route.check, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure,
    Option.some.injEq] at done
  obtain ⟨a, h₁, _, ha, s, h₂, _, hs, u, h₃, v, h₄, _, hv, y, h₅, _, hy, t, h₆, _, ht, rfl⟩ := done
  split at ha <;> try contradiction
  split at hs <;> try contradiction
  split at hv <;> try contradiction
  split at hy <;> try contradiction
  split at ht <;> try contradiction
  rename_i app args status request exit
  exact ⟨b.initial, a, s, u, v, y, t, ⟨valid, rfl, rfl, b.layout.separate⟩,
    leg_sound h₁, app, leg_sound h₂, ⟨args.1, args.2.1, args.2.2.2⟩, args.2.2.1,
    ServicePath.sound h₃, leg_sound h₄, status.1, status.2, leg_sound h₅, request.1, request.2,
    leg_sound h₆, exit⟩

/-! ### A one-byte write to a task name followed by group exit

Sites and data addresses are observations in a particular linked layout.
The only visibility claim is about the 16-byte backing field in supervisor
RAM. No subsequent read, scheduling or completion of teardown is assumed. -/

structure OutputRoute where
  payload : List UInt8
  source : Nat
  scratch : Nat
  currentSlot : Nat
  task : Nat
  signal : Nat
  file : Nat
  operations : Nat
  app : Nat
  writePC : Nat
  service : Nat
  copyPC : Nat
  setName : Nat
  caller : Nat
  statusPC : Nat
  groupPC : Nat
  zapPC : Nat
  exitPC : Nat
  dispatch : List Nat
  prepare : List Nat
  request : List Nat
  select : List Nat
  copy : List Nat
  resolve : List Nat
  deliver : List Nat
  result : List Nat
  restore : List Nat
  observeCount : List Nat
  compare : List Nat
  finish : List Nat
  terminate : List Nat
  recordGroup : List Nat
  enterExit : List Nat
  exiting : List Nat

namespace OutputRoute
open Checkpoint (quiet observe)

def field (b : Boot) (s : Snapshot) (va n : Nat) :=
  Image.fetch s.memory (b.layout.phys va) n

def pointer (v : Nat) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat (v >>> (8 * i))

abbrev named (q : OutputRoute) (b : Boot) (s : Snapshot) : Prop :=
  field b s q.currentSlot 8 = pointer q.task ∧
  field b s (q.task + 0x5a8) 16 = q.payload ++ List.replicate 15 0

abbrev groupRecorded (q : OutputRoute) (b : Boot) (s : Snapshot) : Prop :=
  field b s (q.task + 0x5e0) 8 = pointer q.signal ∧
  field b s (q.signal + 0x60) 4 = [0, 0, 0, 0] ∧
  field b s (q.signal + 0x74) 4 = [4, 0, 0, 0]

/-- Stop immediately after the exit-code store. The flags word includes
PF_EXITING (bit 2), and SIGNAL_GROUP_EXIT is still set. -/
abbrev terminal (q : OutputRoute) (b : Boot) (s : Snapshot) : Prop :=
  (s.cpus 0).arch.mode = .kernel ∧ (cpu s 0).rip.toNat = q.exitPC + 0x148 ∧
  q.payload = [10] ∧ q.named b s ∧ q.groupRecorded b s ∧
  field b s (q.task + 0x2c) 4 = [12, 0, 0, 0] ∧
  field b s (q.task + 0x3f4) 4 = [0, 0, 0, 0]

/-- Singleton legs bracket the application store, REP MOVSB iteration,
backing-field store and final task exit-code store. All three crossings
have explicit labels, including the return to user mode. -/
def path (q : OutputRoute) (b : Boot) : List (Checkpoint closedPlatform) :=
  [quiet q.dispatch fun s =>
    (cpu s 0).rip.toNat = q.app,
   quiet q.prepare fun s =>
    (cpu s 0).rip.toNat = q.app + 0x64 ∧ (cpu s 0).regs.r15.toNat = q.source ∧
    Image.fetch s.memory q.source 1 = [0],
   quiet [4] fun s => Image.fetch s.memory q.source 1 = q.payload,
   quiet q.request fun s =>
    (cpu s 0).rip.toNat = q.writePC ∧ (cpu s 0).regs.rax = 1 ∧
    (cpu s 0).regs.rdi = 1 ∧ (cpu s 0).regs.rsi.toNat = q.source ∧
    (cpu s 0).regs.rdx = 1 ∧
    WritePath.buffer b.layout.space (tlb s 0) s.memory (s.cpus 0).arch = some q.payload,
   observe q.select (.vis (.syscallEnter 0 1) :: List.replicate (q.select.length - 1) .tau) fun s =>
    (cpu s 0).rip.toNat = q.service ∧ (cpu s 0).regs.rdi.toNat = q.file ∧
    field b s (q.file + 8) 8 = pointer q.operations ∧
    field b s (q.operations + 32) 8 = pointer q.service ∧
    (cpu s 0).regs.rsi.toNat = q.source ∧ (cpu s 0).regs.rdx = 1,
   quiet q.copy fun s =>
    (cpu s 0).rip.toNat = q.copyPC ∧ UserSegment.Physical.fetch b.map s 0 2 = some [0xf3, 0xa4] ∧
    (cpu s 0).regs.rsi.toNat = q.source ∧ (cpu s 0).regs.rdi.toNat = q.scratch ∧
    (cpu s 0).regs.rcx = 1 ∧ Image.fetch s.memory q.source 1 = q.payload ∧
    field b s q.scratch 1 = [0],
   quiet [2] fun s => field b s q.scratch 1 = q.payload ∧ (cpu s 0).regs.rcx = 0,
   quiet q.resolve fun s =>
    (cpu s 0).rip.toNat = q.setName ∧ (cpu s 0).regs.rdi.toNat = q.task ∧
    (cpu s 0).regs.rsi.toNat = q.scratch ∧ field b s q.scratch 1 = q.payload,
   quiet q.deliver fun s =>
    (cpu s 0).regs.rdi.toNat = q.task + 0x5a8 ∧ (cpu s 0).regs.rsi.toNat = q.scratch ∧
    [(cpu s 0).regs.rcx.toNat.toUInt8] = q.payload ∧
    field b s (q.task + 0x5a8) 4 = [101, 99, 104, 111],
   quiet [2] fun s => field b s (q.task + 0x5a8) 1 = q.payload,
   quiet q.result fun s =>
    (cpu s 0).rip.toNat = q.service + 0x53 ∧ (cpu s 0).regs.rax = 1 ∧ q.named b s,
   observe q.restore (List.replicate (q.restore.length - 1) .tau ++ [.vis (.syscallReturn 0)])
    fun s => (s.cpus 0).arch.mode = .user ∧ (cpu s 0).rip.toNat = q.writePC + 2 ∧
      (cpu s 0).regs.rax = 1 ∧ q.named b s,
   quiet q.observeCount fun s =>
    (cpu s 0).rip.toNat = q.caller ∧ (cpu s 0).regs.rax = 1 ∧ (cpu s 0).regs.r15 = 1,
   quiet q.compare fun s => (cpu s 0).rip.toNat = q.statusPC ∧ (cpu s 0).regs.rbp = 0,
   quiet q.finish fun s => (cpu s 0).regs.rax = 231 ∧ (cpu s 0).regs.rdi = 0,
   observe q.terminate (.vis (.syscallEnter 0 231) ::
      List.replicate (q.terminate.length - 1) .tau) fun s =>
    (cpu s 0).rip.toNat = q.groupPC ∧ (cpu s 0).regs.rdi = 0 ∧
    field b s (q.signal + 0x60) 4 = [255, 0, 0, 0] ∧
    field b s (q.signal + 0x74) 4 = [0, 0, 0, 0],
   quiet q.recordGroup fun s =>
    (cpu s 0).rip.toNat = q.zapPC ∧ (cpu s 0).regs.rdi.toNat = q.task ∧ q.groupRecorded b s,
   quiet q.enterExit fun s =>
    (cpu s 0).rip.toNat = q.exitPC ∧ (cpu s 0).regs.rdi = 0 ∧ q.groupRecorded b s ∧
    field b s (q.task + 0x2c) 4 = [0, 0, 0, 0],
   quiet q.exiting fun s =>
    (cpu s 0).rip.toNat = q.exitPC + 0x141 ∧ field b s (q.task + 0x3f4) 4 = [255, 0, 0, 0],
   quiet [7] fun s => q.terminal b s]

def check (q : OutputRoute) (b : Boot) :=
  Checkpoint.check b.map 0 (q.path b) b.initial

end OutputRoute

def ClosedOutput (b : Boot) (q : OutputRoute) : Prop :=
  ∃ s₀ z : Snapshot, InitialEnv b s₀ ∧
    Checkpoint.Chain b.map 0 (q.path b) s₀ z ∧
    Steps (UserSegment.Physical.machine closedPlatform b.map 0) s₀
      ((q.path b).flatMap Checkpoint.trace) z ∧ q.terminal b z

theorem closedOutput {b : Boot} {q : OutputRoute} (valid : b.valid)
    (ok : (q.check b).isSome = true) : ClosedOutput b q := by
  obtain ⟨z, done⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨chain, steps⟩ := Checkpoint.sound done
  refine ⟨b.initial, z, ⟨valid, rfl, rfl, b.layout.separate⟩, chain, steps, ?_⟩
  unfold OutputRoute.path at chain
  iterate 19 obtain ⟨_, _, _, chain⟩ := chain
  obtain ⟨u, _, terminal, last⟩ := chain
  change u = z at last
  exact last ▸ terminal

end Solver.EndToEnd.LinkedWrite
