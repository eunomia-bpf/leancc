import Solver.Binary.MemLoop
import Solver.Certificate.LinkedStep
import Solver.Certificate.CounterTransfer
import Solver.Certificate.LinkedArray
import Solver.Isa.AsmDischarge

/-! Validate a GS-relative acquire/release pair at a named ELF entry.
A nonzero incoming word rules out the out-of-line zero case. Headroom
makes the transient value a natural-number ownership increment. -/
namespace Solver.EndToEnd.LinkedCounter
open Solver.Core Solver.Binary Solver.Machine.Arch.X86 _root_.X86
open Solver.Certificate.CounterTransfer Solver.Certificate.LinkedArray
open Klean.Isa.IsaDischarge Klean.Flow

def operandAt (d : Val) : Operand := .mem { seg := some .gs, ripRel := true, disp := d }

def update (k : UnKind) (d : Val) : Instr := ⟨.un k .q (operandAt d), 8⟩

def ops (inc dec jump : Val) : List Insn :=
  [.user ⟨.endbr64, 4⟩, .user (update .inc inc), .user (update .dec dec),
   .user ⟨.jcc .e jump, 2⟩, .user ⟨.ret, 1⟩]

def word (addr : Val) (c : Cpu) := c.readMem .q addr

def change (k : Rmw) (addr : Val) (c : Cpu) := (k.effect .q addr c).advance 8

theorem inc_step (c : Cpu) (live : c.stopped = false) (d : Val) :
    X86.step (update .inc d) c = change .inc (c.gsBase + (c.rip + 8 + d)) c := by
  simp [update, operandAt, X86.step, live, change, Rmw.effect, Cpu.readOperand,
    Cpu.writeOperand, Ea.addr, Ea.offset]
  <;> rfl

theorem dec_step (c : Cpu) (live : c.stopped = false) (d : Val) :
    X86.step (update .dec d) c = change .dec (c.gsBase + (c.rip + 8 + d)) c := by
  simp [update, operandAt, X86.step, live, change, Rmw.effect, Cpu.readOperand,
    Cpu.writeOperand, Ea.addr, Ea.offset]
  <;> rfl

theorem read_inc (a : Val) (c : Cpu) : word a (change .inc a c) = word a c + 1 := by
  change (c.mem.writeSize .q a (Flags.addResult .q (word a c) 1)).readSize .q a = _
  rw [readBack, Flags.addResult, Value.trunc_q]

theorem read_dec (a : Val) (c : Cpu) : word a (change .dec a c) = word a c - 1 := by
  change (c.mem.writeSize .q a (Flags.subResult .q (word a c) 1)).readSize .q a = _
  rw [readBack, Flags.subResult, Value.trunc_q]

abbrev Arch := Solver.Machine.Arch.X86.State

def landing (c : Cpu) := c.advance 4
def high (a : Val) (c : Cpu) := change .inc a (landing c)
def low (a : Val) (c : Cpu) := change .dec a (high a c)
def result (a : Val) (c : Cpu) := X86.step ⟨.ret, 1⟩ ((low a c).advance 2)

theorem values (a : Val) (c : Cpu) :
    word a (high a c) = word a c + 1 ∧ word a (low a c) = word a c := by
  have h : word a (high a c) = word a c + 1 := read_inc a (landing c)
  exact ⟨h, by rw [low, read_dec, h, BitVec.add_sub_cancel]⟩

theorem nonzero (a : Val) (c : Cpu) (nz : word a c ≠ 0) :
    (low a c).flags.zf = false := by
  change Value.isZero .q (Flags.subResult .q (word a (high a c)) 1) = false
  rw [Flags.subResult, Value.trunc_q, (values a c).1, BitVec.add_sub_cancel]
  simp [Value.isZero]
  exact nz

theorem return_word (a : Val) (c : Cpu) (live : c.stopped = false) :
    word a (result a c) = word a c := by
  have keep (u : Cpu) (h : u.stopped = false) :
      (X86.step ⟨.ret, 1⟩ u).mem = u.mem := by
    simp [X86.step, h]
    split
    · rfl
    · simp [Cpu.halt, show u.ms = none by simpa [Cpu.stopped] using h]
  change (X86.step ⟨.ret, 1⟩ ((low a c).advance 2)).mem.readSize .q a = _
  rw [keep _ (show ((low a c).advance 2).stopped = false from live)]
  exact (values a c).2

def graph (pc inc dec jump : Val) := chain pc (ops inc dec jump)

def fall (a : Val) (c : Cpu) := (low a c).advance 2

/-- Preserve the interior cut after INC and both SSA block boundaries. -/
theorem path (i : CpuId) (s : Arch) (slot inc dec jump : Val)
    (live : s.isa.stopped = false)
    (a1 : s.isa.rip + 4 + 8 + inc = slot)
    (a2 : s.isa.rip + 4 + 8 + 8 + dec = slot)
    (nz : word (s.isa.gsBase + slot) s.isa ≠ 0) :
    let a := s.isa.gsBase + slot
    let g := graph s.isa.rip inc dec jump
    let h := retire s (high a s.isa)
    let u := retire s (fall a s.isa)
    Path g i s [.tau, .tau] h ∧ Path g i h [.tau, .tau] u ∧
      Path g i u [.tau] (retire s (result a s.isa)) := by
  intro a g h u
  let b := retire s (landing s.isa)
  let d := retire s (low a s.isa)
  refine ⟨.next (op := .user ⟨.endbr64, 4⟩) (b := b) (.head _)
    ⟨live, by simp⟩ ?_ (.next (op := .user (update .inc inc)) (.tail _ (.head _))
      ⟨live, by simp⟩ ?_ (.done _)), ?_, ?_⟩
  · simp [effect, X86.step, live, b, landing, Cpu.advance]
    rfl
  · change (Label.tau, retire b (X86.step (update .inc inc) (landing s.isa))) = _
    rw [inc_step (landing s.isa) live, show (landing s.isa).rip + 8 + inc = slot from a1]
    rfl
  · refine .next (op := .user (update .dec dec)) (b := d) (.tail _ (.tail _ (.head _)))
      ⟨live, by simp⟩ ?_ (.next (op := .user ⟨.jcc .e jump, 2⟩)
        (.tail _ (.tail _ (.tail _ (.head _)))) ⟨live, by simp⟩ ?_ (.done _))
    · change (Label.tau, retire h (X86.step (update .dec dec) (high a s.isa))) = _
      rw [dec_step (high a s.isa) live, show (high a s.isa).rip + 8 + dec = slot from a2]
      rfl
    · have l : d.isa.stopped = false := live
      have z : d.isa.flags.zf = false := nonzero a _ nz
      simp [effect, X86.step, l, Cc.eval, z, u, fall, Cpu.advance]
      rfl
  · exact .next (op := .user ⟨.ret, 1⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ⟨live, by simp⟩ rfl (.done _)

theorem unique {g : Graph} (nd : (g.map Prod.fst).Nodup)
    {pc : Nat} {x y : Insn} (a : (pc, x) ∈ g) (b : (pc, y) ∈ g) : x = y := by
  induction g with
  | nil => contradiction
  | cons h t ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp a with rfl | ha <;> rcases List.mem_cons.mp b with eq | hb
    · exact (Prod.mk.inj eq).2.symm
    · exact (nd.1 (List.mem_map.mpr ⟨_, hb, rfl⟩)).elim
    · subst h
      exact (nd.1 (List.mem_map.mpr ⟨_, ha, rfl⟩)).elim
    · exact ih nd.2 ha hb

/-- Arbitrary paths of equal length on this CPU cannot choose a different
outcome. The check rejects conflicting instruction boundaries. -/
theorem deterministic {g : Graph} {i : CpuId} {s t u : Arch} {tr tr' : Trace}
    (nd : (g.map Prod.fst).Nodup) (left : Path g i s tr t)
    (right : Path g i s tr' u) (same : tr.length = tr'.length) : t = u := by
  induction left generalizing u tr' with
  | done => cases right <;> simp_all
  | next hit _ eq _ ih =>
    cases right with
    | done => simp at same
    | next hit' _ eq' tail =>
      rw [unique nd hit hit', eq'] at eq
      cases eq
      exact ih tail (Nat.succ.inj same)

/-- A popped stack or a halted RET ends this invocation even if the
return address happens to equal an instruction address in the body. -/
def location (entry dst : Nat) (c x : Cpu) : Option Nat :=
  if x.stopped || x.regs.get .rsp != c.regs.get .rsp then none
  else if x.rip = c.rip then some entry else some dst

theorem returned (entry dst : Nat) (a : Val) (c : Cpu) (live : c.stopped = false) :
    location entry dst c (result a c) = none := by
  change location _ _ c (X86.step ⟨.ret, 1⟩ (fall a c)) = _
  have l : (fall a c).stopped = false := live
  have sp : (fall a c).regs.get .rsp = c.regs.get .rsp := rfl
  simp [X86.step, l]
  split
  · simp [location, Cpu.setReg, Value.writeView, sp]
  · simp [location, Cpu.halt, show (fall a c).ms = none by simpa [Cpu.stopped] using l,
      Cpu.stopped]

variable {p : Platform} {xs : Control.Body} {pc : Val}

theorem bound_after {code : List Slice} {s t : MachineState (platform p)} {tr : Trace}
    (bound : Bound code s.memory) (run : Steps (machine p (fromBytes code)) s tr t) :
    Bound code t.memory :=
  run.invariant_induction (Inv := fun x => Bound code x.memory)
    (fun _ _ _ h step => by rw [text_preserved step]; exact h) bound

open Solver.Machine.Image Solver.Binary.Artifact

def Closed (img : Image) (pc slot : Val) (xs : Control.Body)
    (cfg : Cfg) (dst : Nat) (key : String) : Prop :=
  ∀ {p : Platform} (s : MachineState (platform p)) (i : CpuId) (x : Arch),
    (s.cpus i).arch = x → Solver.Machine.Image.Loaded img s.memory →
    x.isa.rip = pc → x.isa.stopped = false →
    let a := x.isa.gsBase + slot
    let v := word a x.isa
    v ≠ 0 → v.toNat + 1 < 2^64 →
    let M := machine p (fromBytes (Binary.layout pc.toNat xs))
    ∃ h u t, Steps M s [.tau, .tau] h ∧ Steps M h [.tau, .tau] u ∧ Steps M u [.tau] t ∧
      (∀ g, lift (Binary.layout pc.toNat xs) = some g → ∀ tr z, Path g i x tr z →
        (tr.length = 2 → z = (h.cpus i).arch) ∧ (tr.length = 4 → z = (u.cpus i).arch) ∧
        (tr.length = 5 → z = (t.cpus i).arch)) ∧
      Transfer cfg key i s h u t (fun y => location cfg.entry dst x.isa (y.cpus i).arch.isa)
        (fun y => (word a (y.cpus i).arch.isa).toNat)

theorem closed {img : Image} {slot : Val} {cfg : Cfg} {dst : Nat} {key : String} {inv : Inv}
    (inc dec jump : Val)
    (decoded : lift (Binary.layout pc.toNat xs) = some (graph pc inc dec jump))
    (nd : ((graph pc inc dec jump).map Prod.fst).Nodup)
    (incAddr : pc + 4 + 8 + inc = slot) (decAddr : pc + 4 + 8 + 8 + dec = slot)
    (checked : checkInvE cfg inv [] [] = true) (ok : accepts cfg dst key = true)
    (fetch : ∀ m, Solver.Machine.Image.Loaded img m → Bound (Binary.layout pc.toNat xs) m) :
    Closed img pc slot xs cfg dst key := by
  intro p s i x cpu loaded rip live a v nz room M
  have bound := fetch _ loaded
  have run := path i x slot inc dec jump live (by rw [rip]; exact incAddr)
    (by rw [rip]; exact decAddr) nz
  rw [rip] at run
  obtain ⟨first, second, last⟩ := run
  obtain ⟨h, sh, peak⟩ := first.steps decoded s bound cpu
  obtain ⟨u, hu, branch⟩ := second.steps decoded h (bound_after bound sh) peak
  obtain ⟨t, ut, after⟩ := last.steps decoded u (bound_after (bound_after bound sh) hu) branch
  refine ⟨h, u, t, sh, hu, ut, ?_, ?_⟩
  · intro g lifted tr z other
    rw [decoded] at lifted
    cases lifted
    rw [peak, branch, after]
    exact ⟨deterministic nd other first, deterministic nd other (first.append second),
      deterministic nd other ((first.append second).append last)⟩
  apply transfer checked ok
  · simp [cpu, location, live]
  · rw [branch]
    have diff : (fall a x.isa).rip ≠ x.isa.rip := by
      change x.isa.rip + 4 + 8 + 8 + 2 ≠ x.isa.rip
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
      simp
    change location _ _ _ (fall a x.isa) = _
    simp [location, diff, show (fall a x.isa).stopped = false from live,
      show (fall a x.isa).regs.get .rsp = x.isa.regs.get .rsp from rfl]
  · rw [after]; exact returned _ _ _ _ live
  · rw [peak, cpu]
    change (word a (high a x.isa)).toNat = v.toNat + 1
    rw [(values a x.isa).1, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt room
  · rw [branch, cpu]
    exact congrArg BitVec.toNat (values a x.isa).2
  · rw [after, branch]
    exact congrArg BitVec.toNat ((return_word a x.isa live).trans (values a x.isa).2.symm)

/-! ### Preemption between the instructions

The Iris bridge is instantiated with the two real counter actions. Between any
two selected instructions an outside step may change other data memory and
other CPUs. It keeps this CPU's registers and flags, the text, and the counter
word. That last clause is a rely, not a consequence of the bytes. No fairness,
and no atomicity against another writer of this word, is claimed. -/

/-- One selected instruction while RSP is still the entry value, or an outside
step that respects the rely. -/
def preempted (p : Platform) (i : CpuId) (code : List Solver.Binary.Slice) (a sp : Val) :
    MachineSemantics (platform p) where
  step s l t :=
    (((s.cpus i).arch : Arch).isa.regs.get .rsp = sp ∧
      ∃ op, fromBytes code s.memory ((s.cpus i).arch : Arch).isa.rip.toNat op ∧
        Solver.Binary.ready op (s.cpus i).arch ∧ l = (Solver.Binary.effect op i (s.cpus i).arch).1 ∧
        t = replaceCpu s i { s.cpus i with arch := (Solver.Binary.effect op i (s.cpus i).arch).2 }) ∨
    (t.memory = s.memory ∧ ∃ m : _root_.X86.Mem,
      ((t.cpus i).arch : Arch) =
        { ((s.cpus i).arch : Arch) with isa := { ((s.cpus i).arch : Arch).isa with mem := m } } ∧
      word a { ((s.cpus i).arch : Arch).isa with mem := m } =
        word a ((s.cpus i).arch : Arch).isa)

def pair : Resource.Block := ⟨[.acq 1, .rel 1], [], true, [0], [], []⟩

def summary : Resource.Fn := ⟨⟨0, 1, [0], []⟩, [pair]⟩

def invocation (held : Nat) : Solver.Resource.Shared.Thread := ⟨0, summary, pair, held⟩

/-- The abstract call stack is read from RIP, and is empty once RSP moved. -/
def stack (pc : Val) (c x : Cpu) : List Resource.Frame :=
  if x.stopped = true ∨ x.regs.get .rsp ≠ c.regs.get .rsp then []
  else if x.rip = pc + 4 + 8 then [⟨0, 0, [.rel 1], none⟩]
  else if x.rip = pc + 4 + 8 + 8 ∨ x.rip = pc + 4 + 8 + 8 + 2 then [⟨0, 0, [], none⟩]
  else [⟨0, 0, [.acq 1, .rel 1], none⟩]

def observe (i : CpuId) (pc a : Val) (c : Cpu) (s : MachineState (platform p)) : Solver.Resource.Shared.World :=
  ⟨(word a ((s.cpus i).arch : Arch).isa).toNat, false,
    [stack pc c ((s.cpus i).arch : Arch).isa]⟩

private def At (pc a : Val) (c x : Cpu) : Prop :=
  (x.stopped = false ∧ x.regs.get .rsp = c.regs.get .rsp ∧ x.gsBase = c.gsBase ∧
    ((x.rip = pc ∧ word a x = word a c) ∨
     (x.rip = pc + 4 ∧ word a x = word a c) ∨
     (x.rip = pc + 4 + 8 ∧ word a x = word a c + 1) ∨
     (x.rip = pc + 4 + 8 + 8 ∧ x.flags.zf = false ∧ word a x = word a c) ∨
     (x.rip = pc + 4 + 8 + 8 + 2 ∧ word a x = word a c))) ∨
  ((x.stopped = true ∨ x.regs.get .rsp ≠ c.regs.get .rsp) ∧ word a x = word a c)

private theorem apart (pc : Val) :
    pc ≠ pc + 4 + 8 ∧ pc + 4 ≠ pc + 4 + 8 ∧
    pc ≠ pc + 4 + 8 + 8 ∧ pc + 4 ≠ pc + 4 + 8 + 8 ∧
    pc ≠ pc + 4 + 8 + 8 + 2 ∧ pc + 4 ≠ pc + 4 + 8 + 8 + 2 ∧
    pc + 4 + 8 + 8 ≠ pc + 4 + 8 ∧ pc + 4 + 8 + 8 + 2 ≠ pc + 4 + 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

private theorem stack_before {pc : Val} {c x : Cpu} (live : x.stopped = false)
    (rsp : x.regs.get .rsp = c.regs.get .rsp) (at_ : x.rip = pc ∨ x.rip = pc + 4) :
    stack pc c x = [⟨0, 0, [.acq 1, .rel 1], none⟩] := by
  have d := apart pc
  unfold stack
  rw [ite_eq_right (by simp [live, rsp])]
  rcases at_ with h | h <;> rw [h]
  · rw [ite_eq_right d.1, ite_eq_right (not_or.mpr ⟨d.2.2.1, d.2.2.2.2.1⟩)]
  · rw [ite_eq_right d.2.1, ite_eq_right (not_or.mpr ⟨d.2.2.2.1, d.2.2.2.2.2.1⟩)]

private theorem stack_held {pc : Val} {c x : Cpu} (live : x.stopped = false)
    (rsp : x.regs.get .rsp = c.regs.get .rsp) (at_ : x.rip = pc + 4 + 8) :
    stack pc c x = [⟨0, 0, [.rel 1], none⟩] := by
  unfold stack
  rw [ite_eq_right (by simp [live, rsp]), ite_eq_left at_]

private theorem stack_after {pc : Val} {c x : Cpu} (live : x.stopped = false)
    (rsp : x.regs.get .rsp = c.regs.get .rsp)
    (at_ : x.rip = pc + 4 + 8 + 8 ∨ x.rip = pc + 4 + 8 + 8 + 2) :
    stack pc c x = [⟨0, 0, [], none⟩] := by
  have d := apart pc
  have other : x.rip ≠ pc + 4 + 8 := by
    rcases at_ with h | h <;> rw [h]
    · exact d.2.2.2.2.2.2.1
    · exact d.2.2.2.2.2.2.2
  unfold stack
  rw [ite_eq_right (by simp [live, rsp]), ite_eq_right other, ite_eq_left at_]

private theorem ret_moves (a : Val) (x : Cpu) (live : x.stopped = false) :
    let y := X86.step ⟨.ret, 1⟩ x
    (y.stopped = true ∨ y.regs.get .rsp ≠ x.regs.get .rsp) ∧ word a y = word a x := by
  have m : x.ms = none := by simpa [Cpu.stopped] using live
  simp [X86.step, live]
  split
  · simp [word, Cpu.readMem, Cpu.setReg, Value.writeView]
  · simp [word, Cpu.readMem, Cpu.halt, m, Cpu.stopped]

/-- The loaded acquire/release pair refines the two counter actions of
`summary` under preemption, for every split of the incoming word. -/
def Preempted (img : Image) (pc slot : Val) (xs : Control.Body) : Prop :=
  ∀ {p : Platform} (s : MachineState (platform p)) (i : CpuId) (x : Arch),
    (s.cpus i).arch = x → Solver.Machine.Image.Loaded img s.memory →
    x.isa.rip = pc → x.isa.stopped = false →
    let a := x.isa.gsBase + slot
    let v := word a x.isa
    v ≠ 0 → v.toNat + 1 < 2^64 → ∀ frame held, v.toNat = frame + held →
    Solver.Resource.Shared.Adequate (preempted p i (Binary.layout pc.toNat xs) a (x.isa.regs.get .rsp)) s
      (observe i pc a x.isa) frame (invocation held)

theorem preempt {img : Image} {slot : Val} (inc dec jump : Val)
    (decoded : lift (Binary.layout pc.toNat xs) = some (graph pc inc dec jump))
    (nd : ((graph pc inc dec jump).map Prod.fst).Nodup)
    (incAddr : pc + 4 + 8 + inc = slot) (decAddr : pc + 4 + 8 + 8 + dec = slot)
    (fetch : ∀ m, Solver.Machine.Image.Loaded img m → Bound (Binary.layout pc.toNat xs) m) :
    Preempted img pc slot xs := by
  intro p s i x cpu loaded rip live a v nz room frame held split
  apply Solver.Resource.Shared.adequate (t := .leaf 0 summary) (by decide) ⟨rfl, rfl, Nat.zero_le _, .whole rfl _⟩ rfl
  let c := x.isa
  let M := preempted p i (Binary.layout pc.toNat xs) a (c.regs.get .rsp)
  let Inv := fun u : MachineState (platform p) =>
    Bound (Binary.layout pc.toNat xs) u.memory ∧ At pc a c ((u.cpus i).arch : Arch).isa
  have one : ∀ u l w, Inv u → M.step u l w →
      Inv w ∧ Solver.Resource.Shared.Steps (.leaf 0 summary) (observe i pc a c u) (observe i pc a c w) := by
    rintro u l w ⟨bound, here⟩ (⟨sp, op, sel, ready, _, rfl⟩ | ⟨same, m, arch, kept⟩)
    · generalize hy : ((u.cpus i).arch : Arch).isa = y at here sp sel
      have member : (y.rip.toNat, op) ∈ graph pc inc dec jump := by
        rw [lift_exact decoded]
        obtain ⟨z, hz, at_, dec'⟩ := sel
        exact ⟨z, hz, at_, by simpa [bound z hz] using dec'⟩
      have running : y.stopped = false := by rw [← hy]; exact ready.1
      have next : ∀ q : Instr, op = .user q →
          (((replaceCpu u i { u.cpus i with
            arch := (Solver.Binary.effect op i (u.cpus i).arch).2 }).cpus i).arch : Arch).isa =
              X86.step q y := by
        rintro q rfl
        rw [← hy]
        simp [replaceCpu, Solver.Binary.effect]
        rfl
      have only : ∀ q : Instr, (y.rip.toNat, Insn.user q) ∈ graph pc inc dec jump →
          op = .user q := fun q hit => unique nd member hit
      unfold Inv observe
      rw [hy]
      rcases here with ⟨_, rsp, gs, at0 | at1 | at2 | at3 | at4⟩ | ⟨moved, _⟩
      · obtain ⟨pos, val⟩ := at0
        have eq := next _ (only ⟨.endbr64, 4⟩ (by rw [pos]; exact .head _))
        have run : X86.step ⟨.endbr64, 4⟩ y = y.advance 4 := by
          simp [X86.step, running, Cpu.advance]
          rfl
        rw [eq, run]
        have pos' : (y.advance 4).rip = pc + 4 := by change y.rip + 4 = _; rw [pos]
        refine ⟨⟨bound, .inl ⟨running, rsp, gs, .inr (.inl ⟨pos', val⟩)⟩⟩, ?_⟩
        have st : stack pc c (y.advance 4) = stack pc c y :=
          (stack_before (x := y.advance 4) running rsp (.inr pos')).trans
            (stack_before running rsp (.inl pos)).symm
        rw [st]
        exact .refl _
      · obtain ⟨pos, val⟩ := at1
        have eq := next _ (only (update .inc inc) (by rw [pos]; exact .tail _ (.head _)))
        have addr : y.gsBase + (y.rip + 8 + inc) = a := by rw [gs, pos, incAddr]
        rw [eq, inc_step y running, addr]
        have pos' : (change .inc a y).rip = pc + 4 + 8 := by change y.rip + 8 = _; rw [pos]
        have val' : word a (change .inc a y) = word a c + 1 := by rw [read_inc, val]
        refine ⟨⟨bound, .inl ⟨running, rsp, gs, .inr (.inr (.inl ⟨pos', val'⟩))⟩⟩, ?_⟩
        have st := stack_before (c := c) running rsp (.inr pos)
        have st' := stack_held (c := c) (x := change .inc a y) running rsp pos'
        have up : (word a c + 1).toNat = (word a c).toNat + 1 := by
          rw [BitVec.toNat_add]
          exact Nat.mod_eq_of_lt room
        rw [st, st', val', val, up]
        exact .tail (.refl _) (.thread [] [] .acq)
      · obtain ⟨pos, val⟩ := at2
        have eq := next _ (only (update .dec dec)
          (by rw [pos]; exact .tail _ (.tail _ (.head _))))
        have addr : y.gsBase + (y.rip + 8 + dec) = a := by rw [gs, pos, decAddr]
        rw [eq, dec_step y running, addr]
        have pos' : (change .dec a y).rip = pc + 4 + 8 + 8 := by change y.rip + 8 = _; rw [pos]
        have val' : word a (change .dec a y) = word a c := by
          rw [read_dec, val, BitVec.add_sub_cancel]
        have zf : (change .dec a y).flags.zf = false := by
          change Value.isZero .q (Flags.subResult .q (word a y) 1) = false
          rw [Flags.subResult, Value.trunc_q, val, BitVec.add_sub_cancel]
          simp [Value.isZero]
          exact nz
        refine ⟨⟨bound, .inl ⟨running, rsp, gs, .inr (.inr (.inr (.inl ⟨pos', zf, val'⟩)))⟩⟩, ?_⟩
        have st := stack_held (c := c) running rsp pos
        have st' := stack_after (c := c) (x := change .dec a y) running rsp (.inl pos')
        have up : (word a c + 1).toNat = (word a c).toNat + 1 := by
          rw [BitVec.toNat_add]
          exact Nat.mod_eq_of_lt room
        rw [st, st', val', val, up]
        refine .tail (.refl _) (.thread [] [] ?_)
        simpa using Resource.Step.rel (t := .leaf 0 summary) (c := (word a c).toNat + 1)
          (f := 0) (b := 0) (n := 1) (r := []) (k := []) (Nat.le_add_left _ _)
      · obtain ⟨pos, zf, val⟩ := at3
        have eq := next _ (only ⟨.jcc .e jump, 2⟩
          (by rw [pos]; exact .tail _ (.tail _ (.tail _ (.head _)))))
        have run : X86.step ⟨.jcc .e jump, 2⟩ y = y.advance 2 := by
          simp [X86.step, running, Cc.eval, zf, Cpu.advance]
          rfl
        rw [eq, run]
        have pos' : (y.advance 2).rip = pc + 4 + 8 + 8 + 2 := by change y.rip + 2 = _; rw [pos]
        refine ⟨⟨bound, .inl ⟨running, rsp, gs, .inr (.inr (.inr (.inr ⟨pos', val⟩)))⟩⟩, ?_⟩
        have st : stack pc c (y.advance 2) = stack pc c y :=
          (stack_after (x := y.advance 2) running rsp (.inr pos')).trans
            (stack_after running rsp (.inl pos)).symm
        rw [st]
        exact .refl _
      · obtain ⟨pos, val⟩ := at4
        have eq := next _ (only ⟨.ret, 1⟩
          (by rw [pos]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        obtain ⟨gone, mem⟩ := ret_moves a y running
        rw [rsp] at gone
        rw [eq]
        refine ⟨⟨bound, .inr ⟨gone, mem.trans val⟩⟩, ?_⟩
        have st := stack_after (c := c) running rsp (.inr pos)
        have st' : stack pc c (X86.step ⟨.ret, 1⟩ y) = [] := ite_eq_left gone
        rw [st, st', mem]
        exact .tail (.refl _) (.thread [] [] (.ret (F := summary) (B := pair) rfl rfl rfl))
      · rcases moved with halted | away
        · simp [running] at halted
        · exact absurd sp away
    · have isa : ((w.cpus i).arch : Arch).isa = { ((u.cpus i).arch : Arch).isa with mem := m } :=
        congrArg Solver.Machine.Arch.X86.State.isa arch
      refine ⟨⟨same ▸ bound, ?_⟩, ?_⟩
      · rw [isa]
        unfold At at here ⊢
        rw [kept]
        exact here
      · have eq : observe i pc a c w = observe i pc a c u := by
          unfold observe
          rw [isa, kept]
          rfl
        rw [eq]
        exact .refl _
  have entry : Inv s := by
    refine ⟨fetch _ loaded, ?_⟩
    rw [cpu]
    exact .inl ⟨live, rfl, rfl, .inl ⟨rip, rfl⟩⟩
  refine ⟨?_, fun u l w reach step => ?_, trivial⟩
  · change _ = Solver.Resource.Shared.start frame [invocation held]
    have st := stack_before (c := c) (x := x.isa) live rfl (.inl rip)
    have count : (word a x.isa).toNat = frame + held := split
    simp only [observe, cpu]
    change Solver.Resource.Shared.World.mk (word a x.isa).toNat false [stack pc c x.isa] = _
    rw [st, count]
    rfl
  · have inv : Inv u := Reachable.invariant_induction (M := M) (init := s) (Inv := Inv) entry
      (fun u l w h step => (one u l w h step).1) u reach
    exact (one u l w inv step).2

/-- Both named symbols, the executable mapping and the Flow certificate
belong to the same receipt. Only the entry prefix through RET is executed. The Iris bridge under
preemption is over the same image and bytes. -/
def Receipt (f : File) (fn obj : Symbol) (xs : Control.Body) (cfg : Cfg)
    (dst : Nat) (key : String) : Prop :=
  fn.matches f true = true ∧ obj.matches f false = true ∧ obj.size = 8 ∧
  xs.flatten.length ≤ fn.size ∧ accepts cfg dst key = true ∧
  ∃ img, parse f.bytes false = some img ∧
    Closed img (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) xs cfg dst key ∧
    Preempted img (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) xs

theorem replay {f : File} {img : Image} {r : Mapping} {fn obj : Symbol}
    {cfg : Cfg} {dst : Nat} {key : String}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (mem : r.segment f ∈ img.segments)
    (sym : fn.matches f true = true ∧ obj.matches f false = true ∧ obj.size = 8)
    (extent : r.base ≤ fn.addr ∧ fn.addr + xs.flatten.length ≤ r.base + r.len)
    (raw : f.slice (r.off + (fn.addr-r.base)) xs.flatten.length = xs.flatten)
    (size : xs.flatten.length ≤ fn.size ∧ fn.addr < 2^64)
    (ok : accepts cfg dst key = true)
    (proof : (∀ m, Loaded img m → Bound (Binary.layout (BitVec.ofNat 64 fn.addr).toNat xs) m) →
      Closed img (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) xs cfg dst key)
    (shared : (∀ m, Loaded img m → Bound (Binary.layout (BitVec.ofNat 64 fn.addr).toNat xs) m) →
      Preempted img (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) xs) :
    Receipt f fn obj xs cfg dst key := by
  have bound : ∀ m, Loaded img m →
      Bound (Binary.layout (BitVec.ofNat 64 fn.addr).toNat xs) m := by
    intro m loaded
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt size.2]
    exact Control.bound_chunks ((fetch_slice valid mem loaded extent.1 extent.2).trans raw)
  exact ⟨sym.1, sym.2.1, sym.2.2, size.1, ok, img, parsed, proof bound, shared bound⟩

/-! General routed walks. Keep the straight-line theorem above for
entries that require only headroom and a nonzero initial word. -/
namespace Fast
open Solver.Certificate

/-- Sparse instruction sequence in execution order. The successor of every
branch is checked against the computed RIP, including backward jumps. -/
structure Plan where
  front : List Slice
  inc : Slice
  body : List Slice
  dec : Slice
  test : Slice
  tail : List Slice
  ret : Slice
  callees : List Symbol

def Plan.code (q : Plan) :=
  q.front ++ [q.inc] ++ q.body ++ [q.dec, q.test] ++ q.tail ++ [q.ret]

def atPC (x : Arch) (b : Slice) : Bool :=
  !x.isa.stopped && x.isa.rip.toNat == b.pc

def scalar : LinkedFlow.Action → Bool
  | .plain d a => a.valid && decide (d ≠ .rsp)
  | .branch .. | .jump .. => true
  | _ => false

def through : List Slice → Arch → Option Arch
  | [], x => some x
  | b :: bs, x => do
    let a ← LinkedFlow.decode b.bytes
    guard (atPC x b && scalar a)
    through bs (retire x (X86.step ⟨a.op, b.bytes.length⟩ x.isa))

theorem scalar_mem {a : LinkedFlow.Action} {c : Cpu} {n : Nat}
    (live : c.stopped = false) (legal : a.op.lockIllegal = false) (ok : scalar a = true) :
    (X86.step ⟨a.op, n⟩ c).mem = c.mem := by
  cases a with
  | plain d op =>
    exact (LinkedFlow.scalar_frame d op n c live legal (Bool.and_eq_true_iff.mp ok).1).1
  | branch cond k | jump k =>
    simp only [X86.step, live, Bool.false_eq_true, ite_false, LinkedFlow.Action.op,
      Cpu.setRipChecked, Cpu.halt, show c.ms = none by simpa [Cpu.stopped] using live]
    repeat' first | rfl | split
  | _ => contradiction

variable {code : List Slice} {g : Graph} {x y : Arch} {b : Slice}

theorem single (i : CpuId) {op : Instr}
    (lifted : lift code = some g) (mem : b ∈ code) (here : atPC x b = true)
    (dec : decode b.bytes = some (.user op)) :
    Path g i x [.tau] (retire x (X86.step op x.isa)) := by
  simp only [atPC, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at here
  exact .next (op := .user op) ((lift_exact lifted _ _).mpr ⟨b, mem, here.2.symm, dec⟩)
    ⟨here.1, by simp⟩ rfl (.done _)

theorem guarded {p : Prop} [Decidable p] {u : Unit}
    (ok : guard p = some u) : p := by
  by_cases h : p
  · exact h
  · simp [guard, h] at ok

theorem through_path (i : CpuId) {bs : List Slice} (lifted : lift code = some g)
    (sub : bs ⊆ code) (ok : through bs x = some y) :
    Path g i x (List.replicate bs.length .tau) y ∧ y.isa.mem = x.isa.mem := by
  induction bs generalizing x with
  | nil =>
    cases Option.some.inj ok
    exact ⟨.done _, rfl⟩
  | cons b bs ih =>
    simp only [through, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨a, dec, _, pass, rest⟩ := ok
    obtain ⟨here, good⟩ := Bool.and_eq_true_iff.mp (guarded pass)
    have live : x.isa.stopped = false := by simp [atPC] at here; exact here.1
    obtain ⟨op, legal⟩ := decodeAs_exact dec
    obtain ⟨tail, keep⟩ := ih (fun _ h => sub (.tail _ h)) rest
    rw [List.length_cons, List.replicate_succ]
    exact ⟨(single i lifted (sub (.head _)) here op).append tail,
      keep.trans (scalar_mem live legal good)⟩

/-- Byte separation is checked at the effective address, including wrapping
accesses. It is independent of the stored value and of the counter value. -/
def apart (a : Val) (z : Size) (p : Val) : Bool :=
  (Mem.span .q a).all fun b => decide (b ∉ Mem.span z p)

theorem frame {a p : Val} {z : Size} (m : Mem) (v : Val) (ok : apart a z p = true) :
    (m.writeSize z p v).readSize .q a = m.readSize .q a := by
  apply Mem.readN_congr
  intro i hi
  apply Solver.Binary.Transfer.frame 1 ⟨.fill, z, false, p, 0, v⟩ m
  simpa only [Solver.Binary.Transfer.writes, List.append_nil] using
    of_decide_eq_true (List.all_eq_true.mp ok _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

inductive Action where
  | basic (act : LinkedFlow.Action)
  | store (z : Size) (ea : Ea) (src : Operand)
  | unary (k : UnKind) (z : Size) (ea : Ea)
  | alu (k : BinKind) (z : Size) (ea : Ea) (src : Operand)
  | cas (z : Size) (ea : Ea) (r : GPR)
  | swap (z : Size) (ea : Ea) (r : GPR)
  | fetchAdd (z : Size) (ea : Ea) (r : GPR)
  | bitImm (z : Size) (r : GPR) (v : Val)
  | bitRead (z : Size) (ea : Ea) (r : GPR)
  | count (k : BitCntKind) (z : Size) (r : GPR) (src : Operand)
  | widen

def Action.op : Action → _root_.X86.Op
  | .basic act => act.op
  | .store z ea src => .mov z (.mem ea) src
  | .unary k z ea => .un k z (.mem ea)
  | .alu k z ea src => .bin k z (.mem ea) src
  | .cas z ea r => .cmpxchg z (.mem ea) r
  | .swap z ea r => .xchg z (.mem ea) (.reg r)
  | .fetchAdd z ea r => .xadd z (.mem ea) r
  | .bitImm z r v => .bit .bt z (.reg r) (.imm v)
  | .bitRead z ea r => .bit .bt z (.mem ea) (.reg r)
  | .count k z r src => .bitcnt k z r src
  | .widen => .cext .cdqe

def classify (op : _root_.X86.Op) : Option Action :=
  match LinkedFlow.classify op with
  | some act => some (.basic act)
  | none =>
    match op with
    | .mov z (.mem ea) src => some (.store z ea src)
    | .un k z (.mem ea) => some (.unary k z ea)
    | .bin k z (.mem ea) src => some (.alu k z ea src)
    | .cmpxchg z (.mem ea) r => some (.cas z ea r)
    | .xchg z (.mem ea) (.reg r false) => some (.swap z ea r)
    | .xadd z (.mem ea) r => some (.fetchAdd z ea r)
    | .bit .bt z (.reg r false) (.imm v) => some (.bitImm z r v)
    | .bit .bt z (.mem ea) (.reg r false) => some (.bitRead z ea r)
    | .bitcnt k z r src => some (.count k z r src)
    | .cext .cdqe => some .widen
    | _ => none

def safe (a : Val) (c : Cpu) (n : Nat) : Action → Bool
  | .basic (.plain _ op) => op.valid
  | .basic (.call _) | .basic (.push _) => apart a .q (c.regs.get .rsp - 8)
  | .fetchAdd z ea r =>
    let nr := c.rip + BitVec.ofNat 64 n
    let next := c.setReg z r (c.readOperand z nr (.mem ea))
    apart a z (ea.addr next nr)
  | .cas z ea _ | .swap z ea _ | .store z ea _ | .unary _ z ea | .alu _ z ea _ =>
    apart a z (ea.addr c (c.rip + BitVec.ofNat 64 n))
  | _ => true

set_option maxHeartbeats 1700000 in
theorem safe_word {act : Action} {a : Val} {c : Cpu} {n : Nat}
    (live : c.stopped = false) (legal : act.op.lockIllegal = false)
    (ok : safe a c n act = true) :
    word a (X86.step ⟨act.op, n⟩ c) = word a c := by
  have ms : c.ms = none := by simpa [Cpu.stopped] using live
  have unchanged {d : Cpu} (eq : d.mem = c.mem) : word a d = word a c :=
    congrArg (·.readSize .q a) eq
  cases act with
  | basic act =>
    cases act with
    | plain d op => exact unchanged (LinkedFlow.scalar_frame d op n c live legal ok).1
    | branch _ _ | countZero _ _ | countLoop _ _ _ | jump _ | ret | pop _ | leave =>
      apply unchanged
      simp only [X86.step, live, Bool.false_eq_true, ite_false,
        Action.op, LinkedFlow.Action.op, Cpu.setRipChecked, Cpu.halt, ms]
      repeat' first | rfl | split
    | call _ =>
      simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
      simp only [Action.op, LinkedFlow.Action.op, Cpu.halt, ms]
      split
      · simp only [word, Cpu.readMem, Cpu.push, Cpu.writeMem, Cpu.setReg, Cpu.setRip]
        apply frame; exact ok
      · rfl
    | push _ =>
      simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
      simp only [Action.op, LinkedFlow.Action.op]
      simp only [word, Cpu.readMem, Cpu.push, Cpu.writeMem, Cpu.setReg, Cpu.setRip]
      apply frame; exact ok
  | cas z ea r =>
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    simp only [Action.op, Operand.isImm, Bool.false_eq_true, ite_false]
    split
    · simp only [word, Cpu.readMem, Cpu.setRip, Cpu.writeOperand, Cpu.writeMem, Cpu.setFlags]
      apply frame; exact ok
    · rfl
  | swap z ea r =>
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    simp only [Action.op, word, Cpu.readMem, Cpu.setRip, Cpu.writeOperand, Cpu.writeMem,
      Cpu.setReg, Operand.isImm, wellFormed2, Operand.isMem, Bool.or_self, Bool.not_false,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    apply frame; exact ok
  | fetchAdd z ea r =>
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    simp only [Action.op, Operand.isImm, Bool.false_eq_true, ite_false, word, Cpu.readMem,
      Cpu.setRip, Cpu.writeOperand, Cpu.writeMem, Cpu.setFlags, Cpu.setReg]
    apply frame; exact ok
  | bitImm z r v =>
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    rfl
  | bitRead z ea r =>
    apply unchanged
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    simp only [Action.op]
    split
    · simp [Cpu.halt, ms]
    · rfl
  | count k z r src =>
    apply unchanged
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    simp only [Action.op]
    split
    · simp [Cpu.halt, ms]
    · cases k <;> first | rfl | (simp only [bitScanStep]; split <;> rfl)
  | widen => simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]; rfl
  | unary k z ea =>
    simp only [safe] at ok
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    cases k <;>
      simp only [Action.op, word, Cpu.readMem, Cpu.setFlags, Cpu.setRip,
        Cpu.writeOperand, Cpu.writeMem] <;>
      apply frame <;> exact ok
  | store z ea src =>
    simp only [safe] at ok
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    simp only [Action.op, Cpu.halt, ms]
    split
    · rfl
    · simp only [word, Cpu.readMem, Cpu.setRip, Cpu.writeOperand, Cpu.writeMem]
      apply frame; exact ok
  | alu k z ea src =>
    simp only [safe] at ok
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    simp only [Action.op, Cpu.halt, ms]
    split
    · rfl
    · cases k
      case cmp | test => rfl
      all_goals
        simp only [word, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Cpu.writeOperand,
          Cpu.writeMem, Cpu.undefBit]
      all_goals apply frame; exact ok

/-- Unit immediate arithmetic differs from INC/DEC in length and carry.
Both encodings use the next RIP for the address and produce the same ZF. -/
def unitOp (k : UnKind) (n : Nat) (d : Val) : Instr :=
  if n = 8 then update k d
  else ⟨.bin (if k = .inc then .add else .sub) .q (operandAt d) (.imm 1), n⟩

def adjust (k : UnKind) (n : Nat) (a : Val) (c : Cpu) : Cpu :=
  let v := word a c
  let f := if k = .inc then Flags.inc .q v c.flags else Flags.dec .q v c.flags
  let carry := if k = .inc then Flags.addCF .q v 1 else Flags.subCF .q v 1
  let flags := { f with cf := if n = 8 then c.flags.cf else carry }
  let result := if k = .inc then Flags.addResult .q v 1 else Flags.subResult .q v 1
  ((c.setFlags flags).writeMem .q a result).advance n

theorem unit_step (c : Cpu) (live : c.stopped = false) (n : Nat) (d : Val) {k : UnKind}
    (kind : k = .inc ∨ k = .dec) :
    X86.step (unitOp k n d) c =
      adjust k n (c.gsBase + (c.rip + BitVec.ofNat 64 n + d)) c := by
  rcases kind with rfl | rfl <;> by_cases hn : n = 8
  · subst n; rw [unitOp, ite_eq_left rfl, inc_step _ live]; rfl
  · simp [unitOp, hn, operandAt, X86.step, live, adjust, Cpu.readOperand,
      Cpu.writeOperand, Ea.addr, Ea.offset, word, wellFormed2, Operand.isMem]
    <;> rfl
  · subst n; rw [unitOp, ite_eq_left rfl, dec_step _ live]; rfl
  · simp [unitOp, hn, operandAt, X86.step, live, adjust, Cpu.readOperand,
      Cpu.writeOperand, Ea.addr, Ea.offset, word, wellFormed2, Operand.isMem]
    <;> rfl

theorem rise (n : Nat) (a : Val) (c : Cpu) : word a (adjust .inc n a c) = word a c + 1 :=
  read_inc a c

theorem fall_word (n : Nat) (a : Val) (c : Cpu) : word a (adjust .dec n a c) = word a c - 1 :=
  read_dec a c

def dest (s : Slice) (slot : Val) :=
  slot - (BitVec.ofNat 64 s.pc + BitVec.ofNat 64 s.bytes.length)

def writes (slot base : Val) (k : UnKind) (s : Slice) (x : Arch) : Bool :=
  atPC x s && x.isa.gsBase == base &&
    decide (decode s.bytes = some (.user (unitOp k s.bytes.length (dest s slot))))

theorem write_path (i : CpuId) {base slot : Val} {k : UnKind}
    (lifted : lift code = some g) (mem : b ∈ code) (ok : writes slot base k b x = true)
    (kind : k = .inc ∨ k = .dec) :
    Path g i x [.tau] (retire x (adjust k b.bytes.length (base + slot) x.isa)) := by
  simp only [writes, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨here, gs⟩, op⟩ := ok
  have run := single i lifted mem here op
  simp only [atPC, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at here
  have eq : x.isa.rip + BitVec.ofNat 64 b.bytes.length + dest b slot = slot := by
    rw [dest, ← here.2, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [unit_step _ here.1 _ _ kind, eq, gs] at run
  exact run

/-- Each call saves its continuation, stack pointer and counter depth.
The callee can use additional balanced pairs but cannot release a caller's
holding. No word equality is tested at a return or a cut. -/
abbrev Stack := List (Val × Val × Nat)

def resume (act : Action) (n depth : Nat) (c d : Cpu) (stack : Stack) : Option Stack := do
  match act with
  | .basic (.call _) => return (c.rip + BitVec.ofNat 64 n, c.regs.get .rsp, depth) :: stack
  | .basic .ret =>
    let (pc, sp, saved) :: rest := stack | none
    guard (!d.stopped && d.rip == pc && d.regs.get .rsp == sp && depth == saved)
    return rest
  | _ => return stack

def run (slot base : Val) : List Slice → Arch → Stack → Nat → Option Arch
  | [], x, stack, depth => if stack.isEmpty && depth == 0 then some x else none
  | b :: bs, x, stack, depth => do
    let a := base + slot
    if !stack.isEmpty && writes slot base .inc b x then
      guard ((word a x.isa).toNat + 1 < 2^64)
      run slot base bs (retire x (adjust .inc b.bytes.length a x.isa)) stack (depth + 1)
    else if !stack.isEmpty && writes slot base .dec b x then
      guard (stack.head!.2.2 < depth)
      run slot base bs (retire x (adjust .dec b.bytes.length a x.isa)) stack (depth - 1)
    else
      let act ← decodeAs classify Action.op b.bytes
      guard (atPC x b && safe a x.isa b.bytes.length act)
      let y := retire x (X86.step ⟨act.op, b.bytes.length⟩ x.isa)
      let rest ← resume act b.bytes.length depth x.isa y.isa stack
      run slot base bs y rest depth

theorem run_path (i : CpuId) {bs : List Slice} {slot base : Val} {stack : Stack} {depth : Nat}
    (lifted : lift code = some g) (sub : bs ⊆ code) (ok : run slot base bs x stack depth = some y) :
    Path g i x (List.replicate bs.length .tau) y ∧
      word (base + slot) y.isa + BitVec.ofNat 64 depth = word (base + slot) x.isa := by
  induction bs generalizing x stack depth with
  | nil =>
    simp only [run] at ok
    split at ok
    · next h =>
        have zero := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
        cases Option.some.inj ok
        exact ⟨.done _, by simp [zero]⟩
    · contradiction
  | cons b bs ih =>
    have next : bs ⊆ code := fun _ h => sub (.tail _ h)
    have hit : b ∈ code := sub (.head _)
    rw [List.length_cons, List.replicate_succ]
    simp only [run] at ok
    split at ok
    · next cond =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
        obtain ⟨_, _, rest⟩ := ok
        obtain ⟨tail, keep⟩ := ih next rest
        refine ⟨(write_path i lifted hit (Bool.and_eq_true_iff.mp cond).2 (.inl rfl)).append tail, ?_⟩
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at keep
        exact (BitVec.add_left_inj 1).mp (keep.trans (rise _ _ _))
    · split at ok
      · next cond =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
          obtain ⟨_, pos, rest⟩ := ok
          have lt := guarded pos
          obtain ⟨tail, keep⟩ := ih next rest
          refine ⟨(write_path i lifted hit (Bool.and_eq_true_iff.mp cond).2 (.inr rfl)).append tail, ?_⟩
          have eq := keep.trans (fall_word _ _ _)
          rw [show depth = depth - 1 + 1 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, eq]
          exact BitVec.sub_add_cancel _ _
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
        obtain ⟨act, dec, _, pass, _, _, rest⟩ := ok
        obtain ⟨here, good⟩ := Bool.and_eq_true_iff.mp (guarded pass)
        have live : x.isa.stopped = false := by simp [atPC] at here; exact here.1
        obtain ⟨op, legal⟩ := decodeAs_exact dec
        obtain ⟨tail, keep⟩ := ih next rest
        exact ⟨(single i lifted hit here op).append tail, keep.trans (safe_word live legal good)⟩

theorem branch_flags {c : Cpu} {j : Instr} (live : c.stopped = false)
    (cond : ∃ cc d, j.op = .jcc cc d) : (X86.step j c).flags = c.flags := by
  obtain ⟨cc, d, op⟩ := cond
  simp only [X86.step, live, op, Bool.false_eq_true, ite_false, Cpu.setRipChecked, Cpu.halt,
    show c.ms = none by simpa [Cpu.stopped] using live]
  repeat' first | rfl | split

def zeroTest (b : Slice) : Bool :=
  match decode b.bytes with
  | some (.user ⟨.jcc .e _, _⟩) | some (.user ⟨.jcc .ne _, _⟩) => true
  | _ => false

theorem test_flags (ok : zeroTest b = true) (run : through [b] x = some y) :
    y.isa.flags = x.isa.flags := by
  simp only [through, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨a, dec, _, pass, rfl⟩ := run
  have here := (Bool.and_eq_true_iff.mp (guarded pass)).1
  simp [atPC] at here
  apply branch_flags here.1
  rw [zeroTest, (decodeAs_exact dec).1] at ok
  split at ok <;> try contradiction
  all_goals
    rename_i d len eq
    exact ⟨_, _, congrArg Instr.op (Insn.user.inj (Option.some.inj eq))⟩

/-- At the release branch the prologue may still own stack slots. -/
def cut (c x : Cpu) : Option Nat :=
  if x.stopped || x.regs.get .rsp == c.regs.get .rsp + 8 then none
  else if x.rip = c.rip then some 0 else some 1

/-- Select a walk from the entry CPU, including address separation,
nested headroom and return checks. Restoration is a conclusion. -/
def select (q : Plan) (slot : Val) (x : Arch) : Option (Arch × Arch × Arch) := do
  let a := x.isa.gsBase + slot
  let p ← run slot x.isa.gsBase q.front x [] 0
  guard (writes slot x.isa.gsBase .inc q.inc p)
  let h := retire p (adjust .inc q.inc.bytes.length a p.isa)
  let m ← run slot x.isa.gsBase q.body h [] 0
  guard (writes slot x.isa.gsBase .dec q.dec m && zeroTest q.test)
  let d := retire m (adjust .dec q.dec.bytes.length a m.isa)
  let u ← through [q.test] d
  guard (cut x.isa u.isa == some 1)
  let z ← run slot x.isa.gsBase q.tail u [] 0
  guard (atPC z q.ret && z.isa.regs.get .rsp == x.isa.regs.get .rsp &&
    decide (decode q.ret.bytes = some (.user ⟨.ret, 1⟩)))
  return (h, u, retire z (X86.step ⟨.ret, 1⟩ z.isa))

def domain (q : Plan) (pc slot : Val) (x : Arch) : Bool :=
  let n := word (x.isa.gsBase + slot) x.isa
  !x.isa.stopped && x.isa.rip == pc && n != 0 && decide (n.toNat + 1 < 2^64) &&
    (select q slot x).isSome

def Plan.first (q : Plan) : Trace := List.replicate q.front.length .tau ++ [.tau]
def Plan.second (q : Plan) : Trace := List.replicate q.body.length .tau ++ [.tau, .tau]
def Plan.last (q : Plan) : Trace := List.replicate q.tail.length .tau ++ [.tau]

theorem finish (c z : Cpu) (live : z.stopped = false) (sp : z.regs.get .rsp = c.regs.get .rsp) :
    let t := X86.step ⟨.ret, 1⟩ z
    t.mem = z.mem ∧ cut c t = none := by
  simp [X86.step, live]
  split
  · simp [cut, Cpu.setReg, Value.writeView, sp]
  · simp [cut, Cpu.halt, show z.ms = none by simpa [Cpu.stopped] using live, Cpu.stopped]

set_option maxHeartbeats 2000000 in
theorem path (i : CpuId) {q : Plan} {slot : Val} {h u t : Arch}
    (nz : word (x.isa.gsBase + slot) x.isa ≠ 0)
    (lifted : lift q.code = some g) (ok : select q slot x = some (h, u, t)) :
    let a := x.isa.gsBase + slot
    Path g i x q.first h ∧ Path g i h q.second u ∧ Path g i u q.last t ∧
    cut x.isa u.isa = some 1 ∧ cut x.isa t.isa = none ∧
    u.isa.flags.zf = false ∧
    word a h.isa = word a x.isa + 1 ∧ word a u.isa = word a x.isa ∧ word a t.isa = word a u.isa := by
  intro a
  simp only [select, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨p, pRun, _, pOk, m, mRun, _, mOk, v, vRun, _, loc, z, zRun, _, zOk,
    rfl, rfl, rfl⟩ := ok
  have inc := write_path i lifted (b := q.inc) (by simp [Plan.code]) (guarded pOk) (.inl rfl)
  have dec := write_path i lifted (b := q.dec) (by simp [Plan.code])
    (Bool.and_eq_true_iff.mp (guarded mOk)).1 (.inr rfl)
  obtain ⟨pre, pm⟩ := run_path i lifted (by intro b hb; simp [Plan.code, hb]) pRun
  obtain ⟨mid, mm⟩ := run_path i lifted (by intro b hb; simp [Plan.code, hb]) mRun
  obtain ⟨test, vm⟩ := through_path i lifted (by simp [Plan.code]) vRun
  obtain ⟨post, zm⟩ := run_path i lifted (by intro b hb; simp [Plan.code, hb]) zRun
  simp at pm mm zm
  have pass := guarded zOk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at pass
  obtain ⟨⟨here, sp⟩, ret⟩ := pass
  have last := single i lifted (by simp [Plan.code]) here ret
  have live : z.isa.stopped = false := by simp [atPC] at here; exact here.1
  obtain ⟨tm, exit⟩ := finish x.isa z.isa live sp
  have midVal : word a m.isa = word a x.isa + 1 := by
    change word a m.isa = word a (adjust .inc q.inc.bytes.length a p.isa) at mm
    rw [mm, rise, pm]
  refine ⟨pre.append inc, mid.append (dec.append test), post.append last,
    beq_iff_eq.mp (guarded loc), exit, ?_, ?_, ?_, ?_⟩
  · rw [test_flags (Bool.and_eq_true_iff.mp (guarded mOk)).2 vRun]
    change Value.isZero .q (Flags.subResult .q (word a m.isa) 1) = false
    rw [Flags.subResult, Value.trunc_q, midVal, BitVec.add_sub_cancel]
    simp [Value.isZero]
    exact nz
  · change word a (adjust .inc q.inc.bytes.length a p.isa) = _
    rw [rise, pm]
  · have eq : word a v.isa = word a (adjust .dec q.dec.bytes.length a m.isa) := congrArg (·.readSize .q a) vm
    rw [eq, fall_word, midVal, BitVec.add_sub_cancel]
  · exact (congrArg (·.readSize .q a) tm).trans zm

/-- The modular round trip only needs successful execution, even when
the outer increment wraps. It gives no natural-number acquisition at wrap.
The same equality restores any chosen mask of entry flags. -/
theorem restoreMask {q : Plan} {slot : Val} {h u t : Arch}
    (nz : word (x.isa.gsBase + slot) x.isa ≠ 0)
    (lifted : lift q.code = some g) (ok : select q slot x = some (h, u, t)) (mask : Val) :
    word (x.isa.gsBase + slot) t.isa &&& mask = word (x.isa.gsBase + slot) x.isa &&& mask := by
  obtain ⟨_, _, _, _, _, _, _, down, kept⟩ := path 0 nz lifted ok
  rw [kept, down]

/-- Nonempty invocation domain and universal execution on that domain.
The selected CPU reaches RET through actual fetched steps. -/
def Closed (img : Image) (pc slot : Val) (q : Plan) (cfg : Cfg) (r : Route) (key : String) : Prop :=
  (∃ x, domain q pc slot x = true) ∧
  ∀ {p : Platform} (s : MachineState (platform p)) (i : CpuId) (x : Arch),
    (s.cpus i).arch = x → Loaded img s.memory → domain q pc slot x = true →
    let M := machine p (fromBytes q.code)
    ∃ h u t, Steps M s q.first h ∧ Steps M h q.second u ∧ Steps M u q.last t ∧
      (∀ g, lift q.code = some g → ∀ tr z, Path g i x tr z →
        (tr.length = q.first.length → z = (h.cpus i).arch) ∧
        (tr.length = (q.first ++ q.second).length → z = (u.cpus i).arch) ∧
        (tr.length = (q.first ++ q.second ++ q.last).length → z = (t.cpus i).arch)) ∧
      (u.cpus i).arch.isa.flags.zf = false ∧
      Routed r cfg key i s h u t (fun y => cut x.isa (y.cpus i).arch.isa)
        (fun y => (word (x.isa.gsBase + slot) (y.cpus i).arch.isa).toNat)

theorem closed {img : Image} {slot : Val} {q : Plan} {cfg : Cfg} {inv : Inv} {r : Route}
    {key : String} {witness : Arch}
    (lifted : lift q.code = some g) (nd : (g.map Prod.fst).Nodup)
    (checked : checkInvE cfg inv [] [] = true) (ok : r.check cfg key = true)
    (exampleRun : domain q pc slot witness = true)
    (fetch : ∀ m, Loaded img m → Bound q.code m) :
    Closed img pc slot q cfg r key := by
  refine ⟨⟨_, exampleRun⟩, ?_⟩
  intro p s i x cpu loaded input M
  simp only [domain, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Option.isSome_iff_exists] at input
  obtain ⟨⟨⟨⟨live, _⟩, nz⟩, room⟩, ⟨⟨a, b, c⟩, run⟩⟩ := input
  obtain ⟨first, second, last, loc, exit, flag, up, down, kept⟩ := path i (by simpa using nz) lifted run
  have bound := fetch _ loaded
  obtain ⟨h, sh, peak⟩ := first.steps lifted s bound cpu
  obtain ⟨u, hu, branch⟩ := second.steps lifted h (bound_after bound sh) peak
  obtain ⟨t, ut, after⟩ := last.steps lifted u (bound_after (bound_after bound sh) hu) branch
  refine ⟨h, u, t, sh, hu, ut, ?_, ?_⟩
  · intro graph eq tr z other
    rw [lifted] at eq
    cases eq
    rw [peak, branch, after]
    exact ⟨deterministic nd other first, deterministic nd other (first.append second),
      deterministic nd other ((first.append second).append last)⟩
  refine ⟨by rw [branch]; exact flag, ?_⟩
  obtain ⟨walk, safe, done, cert, acts⟩ := Route.sound checked ok
  refine ⟨walk, safe, done, ?_⟩
  apply CounterTransfer.transfer cert acts
  · simp [cpu, cut, live, Route.project]
  · rw [branch]; exact loc
  · rw [after]; exact exit
  · rw [peak, cpu, up, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt room
  · rw [branch, cpu, down]
  · rw [after, branch, kept]

/-- Validate every nested entry against a named ELF symbol, keeping the
caller and callee extents separate. Symbols occur in dynamic call order. -/
def symbolWalk : List Slice → Symbol → List Symbol → List Symbol → Bool
  | [], _, _, _ => false
  | b :: bs, fn, stack, targets =>
    fn.addr ≤ b.pc && b.pc + b.bytes.length ≤ fn.addr + fn.size &&
    match decode b.bytes with
    | some (.user ⟨.call (.rel d), n⟩) =>
      match targets with
      | callee :: rest =>
        (BitVec.ofNat 64 (b.pc + n) + d).toNat == callee.addr &&
          symbolWalk bs callee (fn :: stack) rest
      | [] => false
    | some (.user ⟨.ret, _⟩) =>
      match stack with
      | caller :: rest => symbolWalk bs caller rest targets
      | [] => bs.isEmpty && targets.isEmpty
    | _ => symbolWalk bs fn stack targets

def Receipt (f : File) (fn obj : Symbol) (q : Plan) (cfg : Cfg) (r : Route)
    (key : String) : Prop :=
  fn.matches f true = true ∧ obj.matches f false = true ∧ obj.size = 8 ∧
  (q.callees.all (·.matches f true) && symbolWalk q.code fn [] q.callees) = true ∧
  r.check cfg key = true ∧ ∃ img, parse f.bytes false = some img ∧
    Closed img (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) q cfg r key

theorem replay {f : File} {img : Image} {m : Mapping} {fn obj : Symbol}
    {q : Plan} {cfg : Cfg} {inv : Inv} {r : Route} {key : String}
    (parsed : parse f.bytes false = some img) (valid : m.ok f) (mem : m.segment f ∈ img.segments)
    (sym : fn.matches f true = true ∧ obj.matches f false = true ∧ obj.size = 8)
    (names : (q.callees.all (·.matches f true) && symbolWalk q.code fn [] q.callees) = true)
    (raw : q.code.all (fun s => decide (
      m.base ≤ s.pc ∧ s.pc + s.bytes.length ≤ m.base + m.len ∧
      f.slice (m.off + (s.pc-m.base)) s.bytes.length = s.bytes)) = true)
    (lifted : (lift q.code).isSome = true)
    (nd : (((lift q.code).getD []).map Prod.fst).Nodup)
    (checked : checkInvE cfg inv [] [] = true) (ok : r.check cfg key = true)
    (witness : Arch)
    (sample : domain q (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) witness = true) :
    Receipt f fn obj q cfg r key := by
  obtain ⟨g, eq⟩ := Option.isSome_iff_exists.mp lifted
  rw [eq, Option.getD_some] at nd
  refine ⟨sym.1, sym.2.1, sym.2.2, names, ok, img, parsed, closed eq nd checked ok sample ?_⟩
  intro memory loaded s hit
  obtain ⟨lo, hi, bytes⟩ := of_decide_eq_true (List.all_eq_true.mp raw s hit)
  exact (fetch_slice valid mem loaded lo hi).trans bytes

end Fast
end Solver.EndToEnd.LinkedCounter
