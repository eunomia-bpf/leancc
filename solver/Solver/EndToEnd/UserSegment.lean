import Solver.EndToEnd.SyscallEntry
import Solver.Binary.Save
import Solver.Machine.Memory

/-! Between traps, fetch user instructions through the executing CPU's
effective translations. Loads read the ISA's virtual store. Every byte a
step adds to that store is also written to physical RAM through the user
view, and a store into a write-protected frame has no successor. -/
namespace Solver.EndToEnd.UserSegment
open Solver.Core Solver.Machine Solver.Machine.Privilege
open TranslatedBlock (tlb)
open LinkedBlock (cpu)

theorem read_written (m : X86.Mem) (a v : X86.Val) :
    (m.writeSize .q a v).readSize .q a = v := by
  have apart (x y : X86.Val) (h : x ≠ y) : a + x ≠ a + y :=
    fun e => h ((BitVec.add_right_inj _).mp e)
  have first (y : X86.Val) (h : 0 ≠ y) : a ≠ a + y := by
    exact fun e => apart 0 y h ((BitVec.add_zero a).trans e)
  simp only [X86.Mem.readSize, X86.Mem.writeSize, show X86.Size.q.bytes = 8 by rfl,
    X86.Mem.readN, X86.Mem.writeN, BitVec.add_assoc]
  simp (disch := (first | apply apart; decide | apply first; decide)) only
    [X86.Mem.read_write_same, X86.Mem.read_write_ne]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  have range : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega
  rcases range with h | h | h | h | h | h | h | h <;>
    simp (disch := omega) [decide_eq_true, decide_eq_false] <;> congr 1 <;> omega

/-- The physical byte a user store at `a` reaches. -/
def phys (space : Privilege.Space) (cache : Tlb) (a : X86.Val) : Option PhysAddr :=
  (MMU.translate space.user (space.restrict cache) ⟨UInt64.ofBitVec a⟩).1

/-- The entries which a step put in front of the old store log. A log which
does not extend the old one is rejected. -/
def appended (old new : X86.Mem) : Option (List (X86.Val × BitVec 8)) :=
  if new.bytes.drop (new.bytes.length - old.bytes.length) = old.bytes then
    some (new.bytes.take (new.bytes.length - old.bytes.length))
  else none

/-- Apply logged bytes, newest first in the list, through the user view. -/
def commit (space : Privilege.Space) (cache : Tlb) (sealed : Region) :
    List (X86.Val × BitVec 8) → PhysicalMemory → Option PhysicalMemory
  | [], m => some m
  | (a, v) :: ws, m =>
    (commit space cache sealed ws m).bind fun n =>
      match phys space cache a with
      | some pa => if sealed pa then none else some (Memory.put n pa (UInt8.ofBitVec v))
      | none => none

def store (space : Privilege.Space) (cache : Tlb) (sealed : Region) (old new : X86.Mem)
    (m : PhysicalMemory) : Option PhysicalMemory :=
  (appended old new).bind (commit space cache sealed · m)

theorem store_self (space : Privilege.Space) (cache : Tlb) (sealed : Region) (mem : X86.Mem)
    (m : PhysicalMemory) : store space cache sealed mem mem m = some m := by
  simp [store, appended, commit]

theorem commit_sealed {space : Privilege.Space} {cache : Tlb} {sealed : Region}
    {ws : List (X86.Val × BitVec 8)} {m n : PhysicalMemory}
    (done : commit space cache sealed ws m = some n) {pa : PhysAddr} (kept : sealed pa = true) :
    n pa = m pa := by
  induction ws generalizing n with
  | nil => cases done; rfl
  | cons w ws ih =>
    obtain ⟨a, v⟩ := w
    rw [commit, Option.bind_eq_some_iff] at done
    obtain ⟨k, rest, last⟩ := done
    split at last <;> try contradiction
    rename_i q _
    split at last <;> try contradiction
    rename_i free
    cases last
    have ne : pa ≠ q := by rintro rfl; exact free kept
    rw [Memory.put, ite_eq_right ne]
    exact ih rest

theorem store_sealed {space : Privilege.Space} {cache : Tlb} {sealed : Region} {old new : X86.Mem}
    {m n : PhysicalMemory} (done : store space cache sealed old new m = some n) {pa : PhysAddr}
    (kept : sealed pa = true) : n pa = m pa := by
  rw [store, Option.bind_eq_some_iff] at done
  obtain ⟨_, _, done⟩ := done
  exact commit_sealed done kept

/-- RAM behind the user address `a` holds the byte of the virtual store. -/
def Mirrors (space : Privilege.Space) (cache : Tlb) (m : PhysicalMemory) (mem : X86.Mem)
    (a : X86.Val) : Prop :=
  ∀ pa, phys space cache a = some pa → m pa = UInt8.ofBitVec (mem.read a)

/-- No other user address reaches the frame byte of `a`. -/
def Unaliased (space : Privilege.Space) (cache : Tlb) (a : X86.Val) : Prop :=
  ∀ b pa, phys space cache a = some pa → phys space cache b = some pa → b = a

theorem commit_mirrors {space : Privilege.Space} {cache : Tlb} {sealed : Region}
    {ws : List (X86.Val × BitVec 8)} {m n : PhysicalMemory} {mem : X86.Mem} {a : X86.Val}
    (done : commit space cache sealed ws m = some n) (alone : Unaliased space cache a)
    (same : Mirrors space cache m mem a) :
    Mirrors space cache n ⟨ws ++ mem.bytes⟩ a := by
  induction ws generalizing n with
  | nil => cases done; exact same
  | cons w ws ih =>
    obtain ⟨b, v⟩ := w
    rw [commit, Option.bind_eq_some_iff] at done
    obtain ⟨k, rest, last⟩ := done
    split at last <;> try contradiction
    rename_i q hit
    split at last <;> try contradiction
    cases last
    intro pa at_
    change Memory.put k q (UInt8.ofBitVec v) pa =
      UInt8.ofBitVec ((X86.Mem.write ⟨ws ++ mem.bytes⟩ b v).read a)
    by_cases eq : b = a
    · subst b
      cases hit.symm.trans at_
      rw [Memory.put, ite_eq_left rfl, X86.Mem.read_write_same]
    · have ne : pa ≠ q := by
        rintro rfl
        exact eq (alone b pa at_ hit)
      rw [Memory.put, ite_eq_right ne, X86.Mem.read_write_ne _ _ _ _ (Ne.symm eq)]
      exact ih rest pa at_

theorem store_mirrors {space : Privilege.Space} {cache : Tlb} {sealed : Region} {old new : X86.Mem}
    {m n : PhysicalMemory} {a : X86.Val} (done : store space cache sealed old new m = some n)
    (alone : Unaliased space cache a) (same : Mirrors space cache m old a) :
    Mirrors space cache n new a := by
  rw [store, Option.bind_eq_some_iff] at done
  obtain ⟨ws, added, done⟩ := done
  unfold appended at added
  split at added <;> try contradiction
  rename_i suffix
  cases added
  have whole := List.take_append_drop (new.bytes.length - old.bytes.length) new.bytes
  rw [suffix] at whole
  have result := commit_mirrors done alone same
  rwa [whole] at result

/-- One retired user instruction together with its committed stores. -/
def advance {p : Platform} (i : CpuId) (s : LinkedBlock.State p) (op : _root_.X86.Instr)
    (ram : PhysicalMemory) : LinkedBlock.State p :=
  { replaceCpu s i { s.cpus i with
      arch := Arch.X86.retire (s.cpus i).arch (_root_.X86.step op (cpu s i)) } with
    memory := ram }

def next {p : Platform} (space : Privilege.Space) (sealed : Region) (i : CpuId) (op : _root_.X86.Instr)
    (s : LinkedBlock.State p) : Option (LinkedBlock.State p) :=
  (store space (tlb s i) sealed (cpu s i).mem (_root_.X86.step op (cpu s i)).mem s.memory).map
    (advance i s op)

def machine (p : Platform) (space : Privilege.Space) (i : CpuId) (cuts : List Binary.Slice)
    (sealed : Region := fun _ => false) : MachineSemantics (LinkedBlock.platform p) where
  step s l t := ∃ op : _root_.X86.Instr,
    SyscallEntry.select space (tlb s i) cuts s.memory (cpu s i).rip.toNat (.user op) ∧
    (cpu s i).stopped = false ∧ l = .tau ∧ next space sealed i op s = some t

variable {p : Platform} {space : Privilege.Space} {i : CpuId} {cuts : List Binary.Slice}

variable {sealed : Region}

theorem next_eq_some {s t : LinkedBlock.State p} {op : _root_.X86.Instr}
    (h : next space sealed i op s = some t) :
    ∃ ram, store space (tlb s i) sealed (cpu s i).mem (_root_.X86.step op (cpu s i)).mem
      s.memory = some ram ∧ t = advance i s op ram := by
  rw [next, Option.map_eq_some_iff] at h
  obtain ⟨ram, done, eq⟩ := h
  exact ⟨ram, done, eq.symm⟩

theorem advance_cpu (s : LinkedBlock.State p) (op : _root_.X86.Instr) (ram : PhysicalMemory) :
    cpu (advance i s op ram) i = _root_.X86.step op (cpu s i) := by
  simp only [advance, cpu, replaceCpu, ↓reduceIte]
  rfl

def frame (i : CpuId) (s : LinkedBlock.State p) :=
  (tlb s i, (s.cpus i).arch.mode, ((s.cpus i).arch.read .efer)[0])

theorem advance_frame (s : LinkedBlock.State p) (op : _root_.X86.Instr) (ram : PhysicalMemory) :
    frame i (advance i s op ram) = frame i s := by
  unfold frame advance tlb
  simp only [replaceCpu, ↓reduceIte]
  rfl

theorem frame_step {s t : LinkedBlock.State p} {l : Label}
    (step : (machine p space i cuts sealed).step s l t) : frame i t = frame i s := by
  obtain ⟨_, _, _, _, h⟩ := step
  obtain ⟨_, _, rfl⟩ := next_eq_some h
  exact advance_frame ..

/-- A user step changes no write-protected byte. -/
theorem sealed_step {s t : LinkedBlock.State p} {l : Label}
    (step : (machine p space i cuts sealed).step s l t) {pa : PhysAddr}
    (kept : sealed pa = true) : t.memory pa = s.memory pa := by
  obtain ⟨_, _, _, _, h⟩ := step
  obtain ⟨_, done, rfl⟩ := next_eq_some h
  exact store_sealed done kept

def contract (i : CpuId) (s : LinkedBlock.State p) : Contract (LinkedBlock.platform p) where
  pre t := frame i t = frame i s
  post t := frame i t = frame i s
  rely _ _ := True
  guarantee a b := frame i b = frame i a
  traceSafe tr := ∀ l ∈ tr, l = .tau

theorem verified (space : Privilege.Space) (i : CpuId) (cuts : List Binary.Slice) (sealed : Region)
    (s : LinkedBlock.State p) :
    ContractSatisfied (machine p space i cuts sealed) s (contract i s) := by
  refine ⟨rfl, fun _ _ _ _ h => frame_step h, ?_, ?_⟩
  · exact View.frameLift_sound (M := machine p space i cuts sealed) (frame (p := p) i)
      (fun _ _ _ => False) (fun _ _ _ h => .inl (frame_step h)) (init := s)
      (Inv := fun f => f = frame i s) rfl (fun _ _ _ _ h => h.elim)
  · intro tr t path
    change ∀ l ∈ tr, l = .tau
    induction path with
    | refl => simp
    | step h _ ih =>
      obtain ⟨_, _, _, rfl, _⟩ := h
      simpa using ih

/-- Translations, mode and SCE survive every user path, and so does every
write-protected byte. -/
theorem replay {s t : LinkedBlock.State p} {tr : Trace}
    (path : Steps (machine p space i cuts sealed) s tr t) :
    tlb t i = tlb s i ∧ (t.cpus i).arch.mode = (s.cpus i).arch.mode ∧
    ((t.cpus i).arch.read .efer)[0] = ((s.cpus i).arch.read .efer)[0] ∧
    ∀ pa, sealed pa = true → t.memory pa = s.memory pa := by
  have kept : frame i t = frame i s := (verified space i cuts sealed s).reachPost t ⟨tr, path⟩
  simp only [frame, Prod.mk.injEq] at kept
  refine ⟨kept.1, kept.2.1, kept.2.2, fun pa h => ?_⟩
  clear kept
  induction path with
  | refl => rfl
  | step first _ ih => exact ih.trans (sealed_step first h)

/-- Virtual to physical coherence is preserved by every fetched user path. -/
theorem coherent_steps {s t : LinkedBlock.State p} {tr : Trace}
    (path : Steps (machine p space i cuts sealed) s tr t) {a : X86.Val}
    (alone : Unaliased space (tlb s i) a)
    (same : Mirrors space (tlb s i) s.memory (cpu s i).mem a) :
    Mirrors space (tlb t i) t.memory (cpu t i).mem a := by
  induction path with
  | refl => exact same
  | step first _ ih =>
    have cache : tlb _ i = tlb _ i := congrArg Prod.fst (frame_step first)
    obtain ⟨op, _, _, _, h⟩ := first
    obtain ⟨ram, done, rfl⟩ := next_eq_some h
    refine ih (cache ▸ alone) ?_
    rw [cache, advance_cpu]
    exact store_mirrors done alone same

/-- The user machine cannot program the syscall target or replace the
proposed kernel instruction boundaries. -/
theorem handler {s t : LinkedBlock.State p} {tr : Trace}
    (path : Steps (machine p space i cuts sealed) s tr t) :
    (t.cpus i).arch.read .lstar = (s.cpus i).arch.read .lstar ∧
    LinkedBlock.code t i = LinkedBlock.code s i := by
  induction path with
  | refl => exact ⟨rfl, rfl⟩
  | step first _ ih =>
    obtain ⟨_, _, _, _, h⟩ := first
    obtain ⟨_, _, rfl⟩ := next_eq_some h
    simp only [advance, LinkedBlock.code, replaceCpu, ↓reduceIte] at ih ⊢
    exact ih

theorem return_cache {cfg : Arch.X86.Config} {w u : LinkedBlock.State p}
    (step : (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u) :
    tlb u i = tlb w i := by
  obtain ⟨_, _, j, c, ⟨op, ⟨rfl, rfl⟩, _, exec⟩, rfl⟩ := step
  have state := congrArg Prod.snd exec
  change { w.cpus j with arch := Arch.X86.sysret (w.cpus j).arch } = c at state
  subst c
  funext v
  simp [tlb, replaceCpu]

/-- Proposed cuts whose bytes sit in write-protected frames. -/
def Frozen (keep : Region) (space : Privilege.Space) (cache : Tlb) (m : PhysicalMemory)
    (xs : List Binary.Slice) : Prop :=
  ∀ x ∈ xs, ∃ pa, TranslatedBlock.Maps space.user (space.restrict cache) x.pc pa x.bytes.length ∧
    Image.fetch m pa x.bytes.length = x.bytes ∧
    ∀ j < x.bytes.length, keep (pa + j).toUInt64 = true

theorem Frozen.bound {keep : Region} {space : Privilege.Space} {cache : Tlb} {m : PhysicalMemory}
    {xs : List Binary.Slice} (h : Frozen keep space cache m xs) :
    SyscallEntry.BoundText space cache m xs := fun x hx =>
  let ⟨pa, maps, bytes, _⟩ := h x hx
  ⟨pa, maps, bytes⟩

theorem Frozen.agree {keep : Region} {space : Privilege.Space} {cache : Tlb} {m n : PhysicalMemory}
    {xs : List Binary.Slice} (h : Frozen keep space cache m xs)
    (same : ∀ pa, keep pa = true → n pa = m pa) : Frozen keep space cache n xs := by
  intro x hx
  obtain ⟨pa, maps, bytes, kept⟩ := h x hx
  exact ⟨pa, maps, (Image.fetch_congr fun j hj => same _ (kept j hj)).trans bytes, kept⟩

/-- Construct the actual pre-trap path, including any virtual stack
accesses. Each proposed move must be fetched again at its running PC. -/
theorem shuffle {g : Binary.Graph} (lifted : Binary.lift cuts = some g)
    (ms : List Binary.Stub.Move) {a : Arch.X86.State}
    (chain : Binary.chain a.isa.rip (Binary.Stub.entry ms) ⊆ g)
    {s : LinkedBlock.State p} (start : (s.cpus i).arch = a)
    (live : a.isa.stopped = false)
    (bound : SyscallEntry.BoundText space (tlb s i) s.memory cuts)
    (pure : ∀ m ∈ ms, ∀ ea, m.action ≠ .store ea) :
    ∃ t, Steps (machine p space i cuts sealed) s (List.replicate ms.length .tau) t ∧
      (t.cpus i).arch = Binary.Stub.shuffle ms a ∧ t.memory = s.memory := by
  induction ms generalizing a s with
  | nil => exact ⟨s, .refl _, start, rfl⟩
  | cons m ms ih =>
    have hit : (a.isa.rip.toNat, m.insn) ∈ g :=
      chain (by simp [Binary.Stub.entry, Binary.chain])
    obtain ⟨x, hx, pc, dec⟩ := (Binary.lift_exact lifted _ _).mp hit
    obtain ⟨pa, maps, bytes⟩ := bound x hx
    obtain ⟨last, got⟩ := TranslatedBlock.read_mapped s.memory maps
    rw [bytes, pc] at got
    let u := replaceCpu s i { s.cpus i with arch := m.apply a }
    have one : (machine p space i cuts sealed).step s .tau u := by
      have effect := m.correct i a live
      cases op : m.insn with
      | trap => simp [Binary.Stub.Move.insn] at op
      | user inst =>
        rw [op] at effect dec
        have eq := congrArg Prod.snd effect
        change Arch.X86.retire a (_root_.X86.step inst a.isa) = m.apply a at eq
        have quiet : (m.apply a).isa.mem = a.isa.mem := by
          have safe := pure m (.head _)
          rcases m with ⟨sz, dst, src, len⟩
          cases src with
          | store ea => exact absurd rfl (safe ea)
          | reg r => simp [Binary.Stub.Move.apply, Arch.X86.retire]
          | imm v => simp [Binary.Stub.Move.apply, Arch.X86.retire]
          | load ea => simp [Binary.Stub.Move.apply, Arch.X86.retire]
        refine ⟨inst, ?_, ?_, rfl, ?_⟩
        · unfold cpu
          rw [start]
          exact ⟨x, hx, pc, x.bytes, last, got, dec⟩
        · unfold cpu
          rw [start]
          exact live
        · have same : (_root_.X86.step inst a.isa).mem = a.isa.mem :=
            (congrArg (fun b => b.isa.mem) eq).trans quiet
          simp only [next, cpu, start, same, store_self, Option.map_some, advance, eq, u]
          rfl
    have cache := congrArg Prod.fst (frame_step one)
    change tlb u i = tlb s i at cache
    obtain ⟨t, path, result⟩ := ih (a := m.apply a) (s := u)
      (by unfold Binary.Stub.Move.apply; cases m.action <;>
            exact fun _ h => chain (List.mem_cons_of_mem _ h))
      (by simp [u, replaceCpu]; rfl)
      (by unfold Binary.Stub.Move.apply; cases m.action <;> exact live)
      (by rw [cache]; exact bound) (fun x hx => pure x (.tail _ hx))
    rw [List.length_cons, List.replicate_succ]
    exact ⟨t, .step one path, result⟩

theorem return_live {cfg : Arch.X86.Config} {w u : LinkedBlock.State p}
    (step : (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u) :
    (cpu u i).stopped = false := by
  obtain ⟨live, _, j, c, ⟨op, ⟨rfl, rfl⟩, _, exec⟩, rfl⟩ := step
  have state := congrArg Prod.snd exec
  change { w.cpus j with arch := Arch.X86.sysret (w.cpus j).arch } = c at state
  subst c
  simp only [cpu, replaceCpu, ↓reduceIte]
  exact live

theorem returned {cfg : Arch.X86.Config} {w u : LinkedBlock.State p}
    (step : (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u) :
    (u.cpus i).arch.mode = .user ∧ ((u.cpus i).arch.read .efer)[0] = true := by
  obtain ⟨_, _, j, c, ⟨op, ⟨rfl, rfl⟩, ok, exec⟩, rfl⟩ := step
  have state := congrArg Prod.snd exec
  change { w.cpus j with arch := Arch.X86.sysret (w.cpus j).arch } = c at state
  subst c
  simp only [replaceCpu, ↓reduceIte]
  exact ⟨rfl, ok.2.1⟩

theorem append_cuts (more : List Binary.Slice) {s t : LinkedBlock.State p} {tr : Trace}
    (run : Steps (machine p space i cuts sealed) s tr t) :
    Steps (machine p space i (cuts ++ more) sealed) s tr t := by
  induction run with
  | refl => exact .refl _
  | step h _ ih =>
    obtain ⟨op, ⟨x, hx, fetch⟩, rest⟩ := h
    exact .step ⟨op, ⟨x, List.mem_append_left _ hx, fetch⟩, rest⟩ ih

/-- Execute an ordered list of user cuts. Branches use the actual flags,
stack and TLS, and stores reach RAM. The next proposed PC must agree with the
ISA result. There is no postcondition check on the last state. -/
def follow (space : Privilege.Space) (sealed : Region) (i : CpuId) :
    List Binary.Slice → LinkedBlock.State p → Option (LinkedBlock.State p)
  | [], s => some s
  | x :: xs, s =>
    if (cpu s i).rip.toNat = x.pc ∧ (cpu s i).stopped = false then
      match Binary.decode x.bytes with
      | some (.user op) => (next space sealed i op s).bind (follow space sealed i xs)
      | _ => none
    else none

theorem follow_append (xs ys : List Binary.Slice) (s : LinkedBlock.State p) :
    follow space sealed i (xs ++ ys) s =
      (follow space sealed i xs s).bind (follow space sealed i ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, follow]
    split <;> try rfl
    split <;> try rfl
    rw [Option.bind_assoc]
    exact congrArg _ (funext ih)

/-- A successful replay starts at its first proposed PC. -/
theorem follow_head {x : Binary.Slice} {xs : List Binary.Slice} {s t : LinkedBlock.State p}
    (path : follow space sealed i (x :: xs) s = some t) : (cpu s i).rip.toNat = x.pc := by
  rw [follow] at path
  split at path
  · rename_i ok; exact ok.1
  · contradiction

/-- Project away only RIP between cuts, retaining the effects of calls,
loads and stores. A conditional jump can be skipped in this projection
when its taken target is canonical. -/
def project (c : _root_.X86.Cpu) (x : Binary.Slice) : _root_.X86.Cpu :=
  let a := { c with rip := BitVec.ofNat 64 x.pc, ms := none }
  match Binary.decode x.bytes with
  | some (.user op) =>
    let next := _root_.X86.step op a
    let out := match op.op with
      | .call (.rel d) =>
        if _root_.X86.canonical (BitVec.ofNat 64 x.pc + BitVec.ofNat 64 op.len + d) then
          a.push .q (a.rip + BitVec.ofNat 64 op.len) else next
      | .jmp (.rel d) =>
        if _root_.X86.canonical (BitVec.ofNat 64 x.pc + BitVec.ofNat 64 op.len + d) then a else next
      | .jcc _ d =>
        if _root_.X86.canonical (BitVec.ofNat 64 x.pc + BitVec.ofNat 64 op.len + d) then a else next
      | _ => next
    { out with rip := 0 }
  | _ => c

/-- A jump writes no register, even when its target comes from memory and
the projection cannot decide whether that target is canonical. -/
theorem project_jmp (c : _root_.X86.Cpu) {x : Binary.Slice}
    (jump : ∃ op target, Binary.decode x.bytes = some (.user op) ∧ op.op = .jmp target) :
    (project c x).regs = c.regs := by
  obtain ⟨op, target, dec, kind⟩ := jump
  have keep : (_root_.X86.step op { c with rip := BitVec.ofNat 64 x.pc, ms := none }).regs =
      c.regs := by
    unfold _root_.X86.step
    rw [kind]
    cases target <;>
      simp only [_root_.X86.Cpu.setRipChecked] <;>
      repeat' (first | rfl | split)
  simp only [project, dec]
  split
  · rename_i h; cases kind.symm.trans h
  · split <;> first | rfl | exact keep
  · rename_i h; cases kind.symm.trans h
  · exact keep

private theorem project_step {x : Binary.Slice} {op : _root_.X86.Instr} {c : _root_.X86.Cpu}
    (dec : Binary.decode x.bytes = some (.user op))
    (pc : c.rip.toNat = x.pc) (live : c.stopped = false) :
    project { c with rip := 0 } x = { _root_.X86.step op c with rip := 0 } := by
  have ms : c.ms = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp live)
  have eq : { c with rip := BitVec.ofNat 64 x.pc, ms := none } = c := by
    simp [← pc, ← ms]
  simp only [project, dec, eq]
  split
  · rename_i disp h
    split
    · rename_i canon
      have legal : (_root_.X86.Op.call (.rel disp)).lockIllegal = false := rfl
      simp [← pc] at canon
      simp only [_root_.X86.step, live, legal, h, Bool.false_eq_true, ↓reduceIte,
        canon]
      simp [← pc, _root_.X86.Cpu.setRip]
    · rfl
  · rename_i disp h
    split
    · rename_i canon
      have legal : (_root_.X86.Op.jmp (.rel disp)).lockIllegal = false := rfl
      simp [← pc] at canon
      simp only [_root_.X86.step, live, legal, h, Bool.false_eq_true, ↓reduceIte,
        _root_.X86.Cpu.setRipChecked, canon]
    · rfl
  · rename_i cond disp h
    split
    · rename_i canon
      have legal : (_root_.X86.Op.jcc cond disp).lockIllegal = false := rfl
      simp [← pc] at canon
      simp only [_root_.X86.step, live, legal, h, Bool.false_eq_true,
        ↓reduceIte, _root_.X86.Cpu.setRipChecked, canon]
      split <;> rfl
    · rfl
  · rfl

/-- Replay just the ISA component, including the real branch targets and flags. -/
def run : List Binary.Slice → _root_.X86.Cpu → Option _root_.X86.Cpu
  | [], a => some a
  | x :: xs, a =>
    if a.rip.toNat = x.pc ∧ a.stopped = false then
      match Binary.decode x.bytes with
      | some (.user op) => run xs (_root_.X86.step op a)
      | _ => none
    else none

theorem follow_sound {s t : LinkedBlock.State p} {xs : List Binary.Slice}
    (path : follow space sealed i xs s = some t)
    (bound : Frozen sealed space (tlb s i) s.memory xs) (sub : xs ⊆ cuts) :
    Steps (machine p space i cuts sealed) s (List.replicate xs.length .tau) t ∧
    xs.foldl project { cpu s i with rip := 0 } = { cpu t i with rip := 0 } := by
  induction xs generalizing s with
  | nil =>
    simp only [follow, Option.some.injEq] at path
    subst t
    exact ⟨.refl _, rfl⟩
  | cons x xs ih =>
    rw [follow] at path
    split at path <;> try contradiction
    rename_i ok
    split at path <;> try contradiction
    rename_i op dec
    rw [Option.bind_eq_some_iff] at path
    obtain ⟨u, stepped, path⟩ := path
    obtain ⟨pa, maps, bytes⟩ := bound.bound x (.head _)
    obtain ⟨last, got⟩ := TranslatedBlock.read_mapped s.memory maps
    rw [bytes, ← ok.1] at got
    have first : (machine p space i cuts sealed).step s .tau u :=
      ⟨op, ⟨x, sub (.head _), ok.1.symm, x.bytes, last, got, dec⟩, ok.2, rfl, stepped⟩
    have cache : tlb u i = tlb s i := congrArg Prod.fst (frame_step first)
    have tail : Frozen sealed space (tlb s i) s.memory xs := fun y hy => bound y (.tail _ hy)
    obtain ⟨rest, result⟩ := ih (s := u) path
      (by rw [cache]; exact tail.agree fun _ h => sealed_step first h)
      (fun _ h => sub (.tail _ h))
    rw [List.length_cons, List.replicate_succ, List.foldl_cons, project_step dec ok.1 ok.2]
    refine ⟨.step first rest, Eq.trans ?_ result⟩
    obtain ⟨_, _, rfl⟩ := next_eq_some stepped
    rw [advance_cpu]

/-- A replay with RAM stores is also an ISA replay. -/
theorem follow_run {s t : LinkedBlock.State p} {xs : List Binary.Slice}
    (path : follow space sealed i xs s = some t) : run xs (cpu s i) = some (cpu t i) := by
  induction xs generalizing s with
  | nil => cases path; rfl
  | cons x xs ih =>
    rw [follow] at path
    split at path <;> try contradiction
    rename_i ok
    split at path <;> try contradiction
    rename_i op dec
    rw [Option.bind_eq_some_iff] at path
    obtain ⟨u, stepped, path⟩ := path
    obtain ⟨_, _, rfl⟩ := next_eq_some stepped
    rw [run, ite_eq_left ok, dec]
    have tail := ih path
    rwa [advance_cpu] at tail

theorem run_append (xs ys : List Binary.Slice) (a : _root_.X86.Cpu) :
    run (xs ++ ys) a = (run xs a).bind (run ys) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, run]
    split <;> try rfl
    split <;> try rfl
    apply ih

/-- Bytes which executed user stores left in the virtual store are the bytes
the kernel reads from RAM, given that RAM agreed with the store beforehand. -/
theorem buffer_of_coherent {s t : LinkedBlock.State p} {tr : Trace}
    (path : Steps (machine p space i cuts sealed) s tr t) {base : Nat} {payload : List UInt8}
    (mapped : ∀ j < payload.length,
      (phys space (tlb s i) (BitVec.ofNat 64 (base + j))).isSome = true)
    (alone : ∀ j < payload.length, Unaliased space (tlb s i) (BitVec.ofNat 64 (base + j)))
    (start : ∀ j < payload.length,
      Mirrors space (tlb s i) s.memory (cpu s i).mem (BitVec.ofNat 64 (base + j)))
    (written : ∀ j (h : j < payload.length),
      UInt8.ofBitVec ((cpu t i).mem.read (BitVec.ofNat 64 (base + j))) = payload[j]) :
    (List.range payload.length).mapM (fun j =>
      userRead space (tlb t i) t.memory ⟨(base + j).toUInt64⟩) = some payload := by
  have cache := (replay path).1
  have read : ∀ j ∈ List.range payload.length,
      userRead space (tlb t i) t.memory ⟨(base + j).toUInt64⟩ = payload[j]? := by
    intro j hj
    have lt := List.mem_range.mp hj
    obtain ⟨pa, hit⟩ := Option.isSome_iff_exists.mp (mapped j lt)
    have now := coherent_steps path (alone j lt) (start j lt) pa (cache.symm ▸ hit)
    rw [written j lt] at now
    rw [cache, List.getElem?_eq_getElem lt, ← now]
    exact congrArg (Option.map t.memory) hit
  have all : ∀ (f : Nat → Option UInt8) (ys : List UInt8) (k : Nat),
      (∀ j < ys.length, f (k + j) = ys[j]?) → (List.range' k ys.length).mapM f = some ys := by
    intro f ys
    induction ys with
    | nil => intros; rfl
    | cons y ys ih =>
      intro k h
      have head : f k = some y := by simpa using h 0 (by simp)
      have tail := ih (k + 1) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1] using h (j + 1) (by simpa using hj)
      simp [List.range'_succ, head, tail]
  rw [List.range_eq_range']
  exact all _ payload 0 fun j hj => by simpa using read j (List.mem_range.mpr hj)

/-- The final transfer reaches its destination for every running input.
No stack contents or branch outcomes are supplied by the caller here. -/
def Lands (first : Binary.Slice) (rest : List Binary.Slice) (dest : Nat) : Prop :=
  ∀ a : _root_.X86.Cpu, ∃ b,
    run (first :: rest) { a with rip := BitVec.ofNat 64 first.pc, ms := none } = some b ∧
    b.rip.toNat = dest ∧ b.stopped = false

theorem Lands.result {first : Binary.Slice} {rest xs : List Binary.Slice} {dest : Nat}
    {a b : _root_.X86.Cpu} (lands : Lands first rest dest)
    (path : run (xs ++ first :: rest) a = some b) :
    b.rip.toNat = dest ∧ b.stopped = false := by
  rw [run_append, Option.bind_eq_some_iff] at path
  obtain ⟨c, _, last⟩ := path
  obtain ⟨d, calcPath, hit⟩ := lands c
  have valid : c.rip.toNat = first.pc ∧ c.stopped = false := by
    apply Classical.byContradiction
    intro h
    simp [run, h] at last
  have ms : c.ms = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp valid.2)
  simp only [← valid.1, BitVec.ofNat_toNat, ← ms] at calcPath
  have eq : b = d := Option.some.inj (last.symm.trans calcPath)
  exact eq.symm ▸ hit

/-! ### Stack frames of fetched PUSH and POP instructions -/

open Solver.Binary
open _root_.X86 (GPR Operand Op Regs)

/-- The operation of a user instruction whose lock prefix, if any, is legal. -/
def opAt (q : Binary.Slice) : Option Op :=
  match Binary.decode q.bytes with
  | some (.user i) => if i.op.lockIllegal then none else some i.op
  | _ => none

theorem opAt_decode {q : Binary.Slice} {op : Op} (h : opAt q = some op) :
    Binary.decode q.bytes = some (.user ⟨op, q.bytes.length⟩) ∧ op.lockIllegal = false := by
  unfold opAt at h
  split at h <;> try contradiction
  rename_i i hit
  split at h <;> try contradiction
  rename_i legal
  cases h
  refine ⟨?_, by simpa using legal⟩
  have size : i.len = q.bytes.length := by
    unfold Binary.decode at hit
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
    obtain ⟨_, _, hit⟩ := hit
    split at hit
    · simp [pure] at hit
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at hit
      obtain ⟨_, _, hit⟩ := hit
      cases hit
      rfl
  rw [hit, ← size]

/-- The cuts are adjacent, starting at `pc`. -/
def Straight : Nat → List Binary.Slice → Prop
  | _, [] => True
  | pc, q :: qs => q.pc = pc ∧ pc + q.bytes.length < 2^64 ∧ Straight (pc + q.bytes.length) qs

instance : ∀ pc qs, Decidable (Straight pc qs)
  | _, [] => isTrue trivial
  | pc, q :: qs =>
    have := instDecidableStraight (pc + q.bytes.length) qs
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def stop (pc : Nat) (qs : List Binary.Slice) : Nat := qs.foldl (fun n q => n + q.bytes.length) pc

theorem run_one {q : Binary.Slice} {qs : List Binary.Slice} {op : Op} {a : _root_.X86.Cpu}
    (dec : opAt q = some op) (pc : a.rip.toNat = q.pc) (live : a.stopped = false) :
    run (q :: qs) a = run qs (_root_.X86.step ⟨op, q.bytes.length⟩ a) := by
  rw [run, ite_eq_left ⟨pc, live⟩, (opAt_decode dec).1]

private theorem next_pc {a : _root_.X86.Cpu} {pc n : Nat} (at_ : a.rip.toNat = pc)
    (fits : pc + n < 2^64) : (a.rip + BitVec.ofNat 64 n).toNat = pc + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, at_, Nat.mod_eq_of_lt (a := n) (by omega),
    Nat.mod_eq_of_lt fits]

/-- The stack slot written by push number `i`, relative to the entry RSP. -/
def slot (i : Nat) : X86.Val := -BitVec.ofNat 64 (8 * (i + 1))

/-- Sources whose value does not depend on RSP: another register, an
immediate, or a memory operand with neither base nor index. -/
def independent : Operand → Bool
  | .reg r h8 => decide (r ≠ .rsp) && !h8
  | .imm _ => true
  | .mem ea => ea.base.isNone && ea.index.isNone

/-- The value a push at `q` would read in state `a`. -/
def pushValue (a : _root_.X86.Cpu) (q : Binary.Slice × Operand) : X86.Val :=
  a.readOperand .q (BitVec.ofNat 64 (q.1.pc + q.1.bytes.length)) q.2

/-- A memory source stays outside every slot of the frame being built. -/
def Clear (a : _root_.X86.Cpu) (sp : X86.Val) (n : Nat) (q : Binary.Slice × Operand) : Prop :=
  match q.2 with
  | .mem ea => ∀ i < n,
      Save.Separate (ea.addr a (BitVec.ofNat 64 (q.1.pc + q.1.bytes.length))) (sp + slot i)
  | _ => True

def words (d : Nat) (vs : List X86.Val) : Save.Words :=
  (vs.zipIdx d).map fun v => (slot v.2, v.1)

private theorem write_apart (sp q : X86.Val) (m : X86.Mem) (ws : Save.Words)
    (apart : ∀ w ∈ ws, Save.Separate q (sp + w.1)) :
    (Save.write sp m ws).readSize .q q = m.readSize .q q := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    rw [Save.write, ih _ (fun x h => apart x (.tail _ h))]
    exact Save.preserved m q sp w.1 w.2 (apart w (.head _))

structure Pushed (a : _root_.X86.Cpu) (sp : X86.Val) (d : Nat) (vs : List X86.Val)
    (pc : Nat) (b : _root_.X86.Cpu) : Prop where
  rsp : b.regs.get .rsp = sp - BitVec.ofNat 64 (8 * (d + vs.length))
  regs : ∀ r, r ≠ GPR.rsp → b.regs.get r = a.regs.get r
  mem : b.mem = Save.write sp a.mem (words d vs)
  rip : b.rip.toNat = pc
  live : b.stopped = false
  gs : b.gsBase = a.gsBase
  fs : b.fsBase = a.fsBase

theorem pushes (sp : X86.Val) (n : Nat) (xs : List (Binary.Slice × Operand))
    (tail : List Binary.Slice) (d : Nat) (bound : d + xs.length ≤ n)
    (dec : ∀ x ∈ xs, opAt x.1 = some (.push .q x.2) ∧ independent x.2 = true)
    {pc : Nat} (straight : Straight pc (xs.map Prod.fst))
    (a : _root_.X86.Cpu) (live : a.stopped = false) (at_ : a.rip.toNat = pc)
    (top : a.regs.get .rsp = sp - BitVec.ofNat 64 (8 * d))
    (clear : ∀ x ∈ xs, Clear a sp n x) :
    ∃ b, run (xs.map Prod.fst ++ tail) a = run tail b ∧
      Pushed a sp d (xs.map (pushValue a)) (stop pc (xs.map Prod.fst)) b := by
  induction xs generalizing d pc a with
  | nil => exact ⟨a, rfl, by simpa using top, fun _ _ => rfl, rfl, at_, live, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨op, free⟩ := dec x (.head _)
    obtain ⟨here, fits, later⟩ := straight
    have start : a.rip.toNat = x.1.pc := at_.trans here.symm
    have next : a.rip + BitVec.ofNat 64 x.1.bytes.length =
        BitVec.ofNat 64 (x.1.pc + x.1.bytes.length) := by
      rw [BitVec.ofNat_add, ← start, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    let v := pushValue a x
    let b : _root_.X86.Cpu :=
      (a.push .q v).setRip (a.rip + BitVec.ofNat 64 x.1.bytes.length)
    have one : _root_.X86.step ⟨.push .q x.2, x.1.bytes.length⟩ a = b := by
      simp only [_root_.X86.step, live, (opAt_decode op).2, Bool.false_eq_true, ↓reduceIte, b, v,
        pushValue, next]
    have sp' : a.regs.get .rsp - BitVec.ofNat 64 X86.Size.q.bytes = sp + slot d := by
      rw [top, show X86.Size.q.bytes = 8 by rfl, slot, ← BitVec.sub_eq_add_neg, BitVec.sub_sub,
        ← BitVec.ofNat_add, Nat.mul_add]
    have mem : b.mem = a.mem.writeSize .q (sp + slot d) v := by
      change a.mem.writeSize .q (a.regs.get .rsp - BitVec.ofNat 64 X86.Size.q.bytes) v = _
      rw [sp']
    have top' : b.regs.get .rsp = sp - BitVec.ofNat 64 (8 * (d + 1)) := by
      change (a.regs.set .rsp (a.regs.get .rsp - BitVec.ofNat 64 X86.Size.q.bytes)).get .rsp = _
      rw [X86.Regs.get_set_same, sp', slot, ← BitVec.sub_eq_add_neg]
    have keep : ∀ r, r ≠ GPR.rsp → b.regs.get r = a.regs.get r := fun r ne => by
      change (a.regs.set .rsp _).get r = _
      exact X86.Regs.get_set_ne _ _ _ _ (Ne.symm ne)
    have same : ∀ y ∈ xs, pushValue b y = pushValue a y ∧ Clear b sp n y := by
      intro y hy
      have free' := (dec y (.tail _ hy)).2
      have safe := clear y (.tail _ hy)
      cases h : y.2 with
      | reg r h8 =>
        simp only [h, independent, Bool.and_eq_true, Bool.not_eq_true'] at free'
        have other : r ≠ .rsp := of_decide_eq_true free'.1
        refine ⟨?_, by simp [Clear, h]⟩
        simp only [pushValue, h, _root_.X86.Cpu.readOperand, free'.2, _root_.X86.Cpu.getReg,
          keep r other]
      | imm w => exact ⟨by simp [pushValue, h, _root_.X86.Cpu.readOperand], by simp [Clear, h]⟩
      | mem ea =>
        simp only [h, independent, Bool.and_eq_true, Option.isNone_iff_eq_none] at free'
        simp only [Clear, h] at safe ⊢
        have addr : ∀ nr, ea.addr b nr = ea.addr a nr := fun nr => by
          simp only [_root_.X86.Ea.addr, _root_.X86.Ea.offset, free'.1, free'.2]
          rfl
        refine ⟨?_, fun i lt => addr _ ▸ safe i lt⟩
        simp only [pushValue, h, _root_.X86.Cpu.readOperand, addr, _root_.X86.Cpu.readMem, mem]
        exact Save.preserved _ _ _ _ _ (safe d (by simp at bound; omega))
    obtain ⟨c, path, out⟩ := ih (d + 1) (by simp at bound ⊢; omega)
      (fun y hy => dec y (.tail _ hy)) later b live (next_pc at_ fits) top'
      (fun y hy => (same y hy).2)
    have values : xs.map (pushValue b) = xs.map (pushValue a) :=
      List.map_congr_left fun y hy => (same y hy).1
    rw [values] at out
    refine ⟨c, ?_, ?_, fun r ne => (out.regs r ne).trans (keep r ne), ?_, out.rip, out.live,
      out.gs, out.fs⟩
    · rw [List.map_cons, List.cons_append, run_one op start live, one]
      exact path
    · rw [out.rsp]
      congr 2
      simp only [List.length_cons, List.map_cons]
      omega
    · rw [out.mem, mem]
      rfl

structure Popped (a : _root_.X86.Cpu) (rs : List GPR) (pc : Nat) (b : _root_.X86.Cpu) : Prop where
  rsp : b.regs.get .rsp = a.regs.get .rsp + BitVec.ofNat 64 (8 * rs.length)
  loaded : ∀ j (h : j < rs.length),
    b.regs.get rs[j] = a.mem.readSize .q (a.regs.get .rsp + BitVec.ofNat 64 (8 * j))
  kept : ∀ r, r ≠ GPR.rsp → r ∉ rs → b.regs.get r = a.regs.get r
  mem : b.mem = a.mem
  rip : b.rip.toNat = pc
  live : b.stopped = false
  gs : b.gsBase = a.gsBase
  fs : b.fsBase = a.fsBase

theorem pops (xs : List (Binary.Slice × GPR)) (tail : List Binary.Slice)
    (dec : ∀ x ∈ xs, opAt x.1 = some (.pop .q (.reg x.2)))
    (nodup : (xs.map Prod.snd).Nodup) (stack : GPR.rsp ∉ xs.map Prod.snd)
    {pc : Nat} (straight : Straight pc (xs.map Prod.fst))
    (a : _root_.X86.Cpu) (live : a.stopped = false) (at_ : a.rip.toNat = pc) :
    ∃ b, run (xs.map Prod.fst ++ tail) a = run tail b ∧
      Popped a (xs.map Prod.snd) (stop pc (xs.map Prod.fst)) b := by
  induction xs generalizing pc a with
  | nil =>
    exact ⟨a, rfl, by simp, by simp, fun _ _ _ => rfl, rfl, at_, live, rfl, rfl⟩
  | cons x xs ih =>
    have op := dec x (.head _)
    obtain ⟨here, fits, later⟩ := straight
    have start : a.rip.toNat = x.1.pc := at_.trans here.symm
    rw [List.map_cons, List.nodup_cons] at nodup
    rw [List.map_cons, List.mem_cons, not_or] at stack
    let sp := a.regs.get .rsp
    let b : _root_.X86.Cpu :=
      { a with regs := (a.regs.set .rsp (sp + 8)).set x.2 (a.mem.readSize .q sp)
               rip := a.rip + BitVec.ofNat 64 x.1.bytes.length }
    have one : _root_.X86.step ⟨.pop .q (.reg x.2), x.1.bytes.length⟩ a = b := by
      simp only [_root_.X86.step, live, (opAt_decode op).2, Bool.false_eq_true, ↓reduceIte, b,
        _root_.X86.Cpu.popValue, _root_.X86.Cpu.writeOperand, _root_.X86.Cpu.setReg,
        _root_.X86.Cpu.setRip, _root_.X86.Cpu.readMem, sp]
      rfl
    have top : b.regs.get .rsp = sp + 8 := by
      change ((a.regs.set .rsp (sp + 8)).set x.2 _).get .rsp = _
      rw [X86.Regs.get_set_ne _ _ _ _ (Ne.symm stack.1), X86.Regs.get_set_same]
    have keep : ∀ r, r ≠ GPR.rsp → r ≠ x.2 → b.regs.get r = a.regs.get r := fun r ne other => by
      change ((a.regs.set .rsp (sp + 8)).set x.2 _).get r = _
      rw [X86.Regs.get_set_ne _ _ _ _ (Ne.symm other), X86.Regs.get_set_ne _ _ _ _ (Ne.symm ne)]
    obtain ⟨c, path, out⟩ := ih (fun y hy => dec y (.tail _ hy)) nodup.2 stack.2 later b live
      (next_pc at_ fits)
    have step8 : ∀ j, sp + 8 + BitVec.ofNat 64 (8 * j) = sp + BitVec.ofNat 64 (8 * (j + 1)) := by
      intro j
      rw [BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_comm 8]
      rfl
    refine ⟨c, ?_, ?_, ?_, ?_, out.mem, out.rip, out.live, out.gs, out.fs⟩
    · rw [List.map_cons, List.cons_append, run_one op start live, one]
      exact path
    · rw [out.rsp, top, List.map_cons, List.length_cons, step8]
    · intro j h
      cases j with
      | zero =>
        simp only [List.map_cons, List.getElem_cons_zero, Nat.mul_zero, BitVec.add_zero]
        rw [out.kept x.2 (Ne.symm stack.1) nodup.1]
        change ((a.regs.set .rsp (sp + 8)).set x.2 _).get x.2 = _
        exact X86.Regs.get_set_same ..
      | succ j =>
        have lt : j < (xs.map Prod.snd).length := by simpa using h
        simp only [List.map_cons, List.getElem_cons_succ]
        rw [out.loaded j lt, top, step8]
    · intro r ne out'
      rw [List.map_cons, List.mem_cons, not_or] at out'
      exact (out.kept r ne out'.2).trans (keep r ne out'.1)

end Solver.EndToEnd.UserSegment

/-! Scalar execution across privilege changes. Instruction and data accesses
use the same RAM. A transient ISA store contains just the operands of this
instruction. Only the newly written prefix is committed. -/
namespace Solver.EndToEnd.UserSegment.Physical
open Solver.Core Solver.Machine Solver.Machine.Privilege
open _root_.X86 (Val Operand Size)
open LinkedBlock (State cpu)
open TranslatedBlock (tlb)

structure Map where
  space : Privilege.Space
  text : Region
  image : PhysicalMemory
  fpPending : Bool

variable {p : Platform}

def translate (m : Map) (s : State p) (i : CpuId) (v : Val) : Option PhysAddr := do
  guard (_root_.X86.canonical v)
  let a : Arch.X86.State := (s.cpus i).arch
  let addr : CpuVA := ⟨UInt64.ofBitVec v⟩
  match a.mode with
  | .user => phys m.space (tlb s i) v
  | .kernel => (MMU.translate m.space.kernel (tlb s i) addr).1

def fetch (m : Map) (s : State p) (i : CpuId) (n : Nat) : Option (List UInt8) := do
  guard (0 < n && n ≤ 15)
  (List.range n).mapM fun j => do
    let pa ← translate m s i ((cpu s i).rip + BitVec.ofNat 64 j)
    guard (m.text pa)
    return s.memory pa

/-- The supported scalar instructions have at most one explicit memory
operand. RET and POP read the pre-instruction stack. Indirect CALL reads
its target before the return address is pushed. -/
def reads (a : _root_.X86.Cpu) (ins : _root_.X86.Instr) : Option (List Val) :=
  let nr := a.rip + BitVec.ofNat 64 ins.len
  let src : Size → Operand → List Val := fun z o => match o with
    | .mem ea => X86.Mem.span z (ea.addr a nr)
    | _ => []
  match ins.op with
  | .mov z _ r | .cmov _ z _ r | .movx _ _ z _ r | .push z r
  | .bitcnt _ z _ r | .imulr z _ r _ => some (src z r)
  | .bin _ z d r | .xchg z d r => some (src z d ++ src z r)
  | .un _ z d | .shift _ z d _ | .cmpxchg z d _ | .xadd z d _ => some (src z d)
  -- One ISA step per iteration, then a zero-count step with no access.
  | .repstrop .rep .movs z =>
    some (if a.regs.get .rcx == 0 then [] else X86.Mem.span z (a.regs.get .rsi))
  | .jmp (.indirect r) | .call (.indirect r) => some (src .q r)
  | .ret => some (X86.Mem.span .q (a.regs.get .rsp))
  | .pop z (.reg ..) => some (X86.Mem.span z (a.regs.get .rsp))
  | .endbr64 | .nop .. | .lea .. | .jcc .. | .jmp (.rel _) | .call (.rel _)
  | .setcc .. | .cext .. | .bit _ _ (.reg ..) _ => some []
  | _ => none

def writeBack (m : Map) (s : State p) (i : CpuId) :
    List (Val × BitVec 8) → Option PhysicalMemory
  | [] => some s.memory
  | (v, b) :: rest => do
    let pa ← translate m s i v
    guard (!m.text pa)
    let ram ← writeBack m s i rest
    return fun x => bif Nat.beq x.toNat pa.toNat then UInt8.ofBitVec b else ram x

def scalar (m : Map) (s : State p) (i : CpuId) (ins : _root_.X86.Instr) :
    Option (State p) := do
  let addrs ← reads (cpu s i) ins
  let bytes ← addrs.mapM fun v => do
    let pa ← translate m s i v
    return (v, (s.memory pa).toBitVec)
  let a := _root_.X86.step ins { cpu s i with mem := ⟨bytes⟩ }
  guard (!a.stopped)
  let ws ← appended ⟨bytes⟩ a.mem
  let ram ← writeBack m s i ws
  let c := s.cpus i
  let arch := Arch.X86.retire c.arch { a with mem := {} }
  -- `writeBack` rejects text writes and leaves every other byte of
  -- `s.memory` untouched, so the text prior state is preserved as-is.
  return { replaceCpu s i { c with arch } with memory := ram }

/-- Successful, interrupt-free execution. The cache may always discard
a fill. No accepted scalar operation modifies the floating point status. -/
def next (m : Map) (i : CpuId) (s : State p) (n : Nat) : Option (Label × State p) := do
  let c := s.cpus i
  let a : Arch.X86.State := c.arch
  guard (!a.isa.stopped)
  let bytes ← fetch m s i n
  let done := fun (b : Arch.X86.State) (l : Label) => (l, replaceCpu s i { c with arch := b })
  match bytes with
  | [0x0f, 0x05] =>
    guard (a.mode == .user && (a.read .efer)[0])
    return done (Arch.X86.syscall a) (.vis (.syscallEnter i (a.isa.regs.get .rax).toNat))
  | [0x48, 0x0f, 0x07] =>
    guard (a.mode == .kernel && (a.read .efer)[0] && _root_.X86.canonical (a.isa.regs.get .rcx))
    return done (Arch.X86.sysret a) (.vis (.syscallReturn i))
  | [0x0f, 0x01, 0xf8] =>
    guard (a.mode == .kernel)
    let b := Arch.X86.swapgs a
    return done (Arch.X86.retire b (b.isa.advance 3)) .tau
  | [0xfa] | [0xfb] =>
    guard (a.mode == .kernel)
    let b := if bytes == [0xfa] then Arch.X86.cli a else Arch.X86.sti a
    return done { b with isa := b.isa.advance 1 } .tau
  | [0x9c] =>
    -- PUSHFQ uses the architectural flags and the same translated stack as PUSH.
    return (.tau, ← scalar m s i ⟨.push .q (.imm (Arch.X86.savedFlags a)), 1⟩)
  | [0x9b] =>
    guard (!m.fpPending && !((a.cr .cr0)[1] && (a.cr .cr0)[3]))
    return done (Arch.X86.retire a (a.isa.advance 1)) .tau
  | _ =>
    let some (.user ins) := Binary.decode bytes | none
    return (.tau, ← scalar m s i ins)

def machine (p : Platform) (m : Map) (i : CpuId) : MachineSemantics (LinkedBlock.platform p) :=
  ⟨fun s l t => ∃ n, next m i s n = some (l, t)⟩

/-- Only instruction lengths are proposed. RIP, bytes, mode, addresses,
registers, labels and successors are computed from the running machine. -/
def run (m : Map) (i : CpuId) : List Nat → State p → Option (Trace × State p)
  | [], s => some ([], s)
  | n :: ns, s => do
    let (l, t) ← next m i s n
    let (ls, u) ← run m i ns t
    return (l :: ls, u)

/-- `writeBack` rejects text writes and preserves every other byte of
`s.memory`, so an accepted write never changes a text address. -/
theorem writeBack_preserves_text {m : Map} {s : State p} {i : CpuId}
    {ws : List (Val × BitVec 8)} {ram : PhysicalMemory}
    (h : writeBack m s i ws = some ram) {pa : PhysAddr} (ht : m.text pa = true) :
    ram pa = s.memory pa := by
  induction ws generalizing ram with
  | nil => cases h; rfl
  | cons w ws ih =>
    cases hp : translate m s i w.1 with
    | none => simp [writeBack, hp] at h
    | some pa' =>
      simp [writeBack, hp] at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨_, hguard, h⟩ := h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨ram', hram', hlast⟩ := h
      cases hlast
      have hnot : m.text pa' = false := by
        cases htp : m.text pa'
        · rfl
        · rw [htp] at hguard
          cases hguard
      show (if pa.toNat = pa'.toNat then UInt8.ofBitVec w.2 else ram' pa) =
        s.memory pa
      by_cases e : pa.toNat = pa'.toNat
      · rw [ite_eq_left e]
        have hpa : pa = pa' := UInt64.toNat.inj e
        rw [hpa] at ht
        rw [ht] at hnot
        exact absurd hnot (by simp)
      · rw [ite_eq_right e]
        exact ih hram'

/-- Regression: an accepted scalar step keeps the prior byte at every
text address, even when it differs from the loaded image. -/
theorem scalar_preserves_text {m : Map} {s : State p} {i : CpuId}
    {ins : _root_.X86.Instr} {t : State p}
    (h : scalar m s i ins = some t) {pa : PhysAddr} (ht : m.text pa = true) :
    t.memory pa = s.memory pa := by
  cases hr : reads (cpu s i) ins with
  | none => simp [scalar, hr] at h
  | some addrs =>
    simp [scalar, hr] at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨bytes, _, h⟩ := h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨ws, _, h⟩ := h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨ram, hram, hlast⟩ := h
    cases hlast
    exact writeBack_preserves_text hram ht

theorem sound {m : Map} {i : CpuId} {ns : List Nat} {s t : State p} {ls : Trace}
    (h : run m i ns s = some (ls, t)) : Steps (machine p m i) s ls t := by
  induction ns generalizing s ls with
  | nil => cases h; exact .refl _
  | cons n ns ih =>
    cases first : next m i s n with
    | none => simp [run, first] at h
    | some pair =>
      obtain ⟨l, u⟩ := pair
      cases rest : run m i ns u with
      | none => simp [run, first, rest] at h
      | some pair =>
        obtain ⟨tail, z⟩ := pair
        simp [run, first, rest] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .step ⟨n, first⟩ (ih rest)

end Solver.EndToEnd.UserSegment.Physical
