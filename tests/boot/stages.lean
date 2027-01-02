import Solver.EndToEnd.Boot

/-! One ELF64 file whose load and link addresses differ. The first stage runs at
load addresses and jumps to link addresses; the second runs through a
translation. The machine executes whatever the translation and memory give, and
all composition premises are proved. -/
namespace StagesCheck
open Solver.Core Solver.Machine.Image Solver.EndToEnd.Boot Solver.EndToEnd.Stages

def word (n v : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)

/-- One segment linked at `0x9000` and loaded at `0x1000`. -/
def elf : ByteArray :=
  ⟨([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
    word 2 2 ++ word 2 0 ++ word 4 1 ++ word 8 0x1000 ++ word 8 64 ++ word 8 0 ++
    word 4 0 ++ word 2 64 ++ word 2 56 ++ word 2 1 ++ List.replicate 6 0 ++
    word 4 1 ++ word 4 5 ++ word 8 120 ++ word 8 0x9000 ++ word 8 0x1000 ++
    word 8 4 ++ word 8 4 ++ word 8 1 ++
    [0x90, 0xea, 0x90, 0x75] : List UInt8).toArray⟩

def platform : Platform :=
  ⟨.custom "test", .sequential, Nat, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

def pc (s : MachineState platform) : Nat := (s.cpus (0 : Nat)).arch

inductive Op where
  | nop
  | far
  | back

def decode : List UInt8 → Option (Op × Nat)
  | 0x90 :: _ => some (.nop, 1)
  | 0xea :: _ => some (.far, 1)
  | 0x75 :: _ => some (.back, 1)
  | _ => none

def successors : Op → Nat → Nat → List Nat
  | .nop, at_, len => [at_ + len]
  | .far, _, _ => [0x9002]
  | .back, at_, len => [at_ + len, 0x9002]

def isa : Isa platform where
  Insn := Op
  span := 1
  decode := decode
  pc := pc
  retire op at_ len _ _ t := pc t ∈ successors op at_ len

def domain : Domain isa where
  A := Unit
  holds _ _ := True
  le _ _ := true
  le_sound _ _ _ _ _ := trivial
  next op at_ len _ := some ((successors op at_ len).map (·, ()))
  next_sound := by
    intro op at_ len _ out s _ t eq _ _ step
    cases eq
    exact ⟨(pc t, ()), List.mem_map_of_mem step, rfl, trivial⟩

/-- Link addresses alias the load addresses. -/
def high : Translation platform := fun _ a => some (if 0x9000 ≤ a then a - 0x8000 else a)

def cert₁ : Cert domain := ⟨[(0x1000, ()), (0x1001, ())], [(0x9002, ())]⟩
def cert₂ : Cert domain := ⟨[(0x9002, ()), (0x9003, ())], [(0x9004, ())]⟩

def all : Nat → Bool := fun _ => true

def accepts (physical : Bool) (start : Nat) (c : Cert domain) : Bool :=
  (parse elf physical).any fun img => checkFrom domain img all start () c

/- Each stage checks only against its own view of the file. -/
/-- info: (true, true, false, false) -/
#guard_msgs in
#eval (accepts true 0x1000 cert₁, accepts false 0x9002 cert₂,
  accepts false 0x1000 cert₁, accepts true 0x9002 cert₂)

def machine : MachineSemantics platform where
  step s l t := ∃ bytes i len, fetchVia high s (pc s) 1 = some bytes ∧
    decode bytes = some (i, len) ∧ isa.retire i (pc s) len s l t ∧ t.memory = s.memory

def Safe (s : MachineState platform) : Prop :=
  (0x1000 ≤ pc s ∧ pc s < 0x1002) ∨ (0x9002 ≤ pc s ∧ pc s ≤ 0x9004)

def view (base : Nat) : Image :=
  ⟨0x1000, [⟨base, ⟨#[0x90, 0xea, 0x90, 0x75]⟩, 4, false, true⟩]⟩

set_option maxRecDepth 20000 in
theorem parsed_load : parse elf true = some (view 0x1000) := by rfl
set_option maxRecDepth 20000 in
theorem parsed_link : parse elf false = some (view 0x9000) := by rfl

theorem mapped (s : MachineState platform) : Mapped high (view 0x9000) (view 0x1000) s := by
  intro g mem a cov
  simp only [view, List.mem_singleton] at mem
  subst mem
  simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cov
  refine ⟨_, List.mem_singleton_self _, rfl, rfl, ?_⟩
  simp only [high, ite_eq_left (show 0x9000 ≤ a by omega), Option.some.injEq]
  omega

theorem low (a : Nat) (b : UInt8) (eq : sealedByte (view 0x1000) all a = some b) :
    a < 0x9000 := by
  simp only [sealedByte, all, ite_true, Option.map_eq_some_iff] at eq
  obtain ⟨g, found, _⟩ := eq
  have cov := List.find?_some found
  have mem := List.mem_of_find?_eq_some found
  simp only [view, List.mem_singleton] at mem
  subst mem
  simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cov
  omega

/-- The loader copied the load view, and translation aliases the link view.
Only the initial state and the halting behaviour remain as premises. -/
theorem staged_safe {before : PhysicalMemory} {init : MachineState platform}
    (memory : init.memory = load (view 0x1000) before) (start : pc init = 0x1000)
    (halted : ∀ s l t, pc s = 0x9004 → machine.step s l t → False) :
    ∀ s, Reachable machine init s → Safe s := by
  have ok₁ : checkFrom domain (view 0x1000) all 0x1000 () cert₁ = true := by rfl
  have ok₂ : checkFrom domain (view 0x9000) all 0x9002 () cert₂ = true := by rfl
  have copied : Loaded (view 0x1000) init.memory := memory ▸ load_loaded (parse_check parsed_load) before
  have frozen : ∀ s l t, machine.step s l t → t.memory = s.memory := by
    rintro s l t ⟨_, _, _, _, _, _, same⟩
    exact same
  have kept : ∀ s, Reachable machine init s → s.memory = init.memory := fun _ ⟨_, steps⟩ =>
    Steps.invariant_induction (Inv := fun s => s.memory = init.memory)
      (fun s l t same step => (frozen s l t step).trans same) steps rfl
  have runs : ∀ (h : MachineState platform) (img : Image) (c : Cert domain),
      Runs domain machine h high img all c := by
    intro h img c
    constructor
    · rintro s l t _ _ ⟨bytes, i, len, got, dec, step, _⟩
      refine Or.inr fun bytes' j n got' dec' => ?_
      cases got.symm.trans got'
      cases dec.symm.trans dec'
      exact step
    · intro s l t _ _ seen step a b eq
      obtain ⟨p, at_, byte⟩ := seen a b eq
      exact ⟨p, at_, by rw [frozen s l t step]; exact byte⟩
  have seen : Visible high (view 0x1000) all init := by
    intro a b eq
    refine ⟨a, ?_, (copied.sealed all) a b eq⟩
    simp only [high, ite_eq_right (Nat.not_le.mpr (low a b eq))]
  refine handover domain domain (tr₂ := high) (keep₂ := all) (c₂ := cert₂) ok₁ ok₂
    (runs _ _ _) seen start trivial ?_ ?_ ?_ ?_
  · intro h reached exit
    obtain ⟨_, n, mem, at_, _⟩ := exit
    simp only [cert₁, List.mem_singleton] at mem
    subst mem
    refine ⟨runs _ _ _, visible_of_mapped (loaded := view 0x1000) ?_ (mapped h), at_, trivial⟩
    rw [kept h reached]
    exact copied
  · rintro s ⟨n, mem, at_, _⟩
    change pc s = n.1 at at_
    simp only [cert₁, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> (unfold Safe; omega)
  · rintro s ⟨n, mem, at_, _⟩
    change pc s = n.1 at at_
    simp only [cert₂, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> (unfold Safe; omega)
  · intro h _ exit s rest
    obtain ⟨_, n, mem, at_, _⟩ := exit
    change pc h = n.1 at at_
    simp only [cert₂, List.mem_singleton] at mem
    subst mem
    obtain ⟨tr, steps⟩ := rest
    cases steps with
    | refl => unfold Safe; omega
    | step first _ => exact (halted _ _ _ at_ first).elim

end StagesCheck
