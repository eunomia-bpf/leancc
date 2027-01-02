import Solver.EndToEnd.Boot

/-! A conditional branch which is toggled to a no-op while the entry loop runs.
The machine may rewrite the site between any two instructions; all composition
premises are proved. A replacement made of two one-byte instructions is rejected,
because a toggle between them would leave the processor inside a branch. -/
namespace PatchedBootCheck
open Solver.Core Solver.Machine.Image Solver.EndToEnd.Boot

def word (n v : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)

/-- One loadable segment at `0x1000` holding `nop; jnz`. -/
def elf : ByteArray :=
  ⟨([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
    word 2 2 ++ word 2 0 ++ word 4 1 ++ word 8 0x1000 ++ word 8 64 ++ word 8 0 ++
    word 4 0 ++ word 2 64 ++ word 2 56 ++ word 2 1 ++ List.replicate 6 0 ++
    word 4 1 ++ word 4 5 ++ word 8 120 ++ word 8 0x1000 ++ word 8 0x1000 ++
    word 8 3 ++ word 8 8 ++ word 8 1 ++
    [0x90, 0x75, 0x00] : List UInt8).toArray⟩

def platform : Platform :=
  ⟨.custom "test", .sequential, Nat, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

def pc (s : MachineState platform) : Nat := (s.cpus (0 : Nat)).arch

/-- `true` is a conditional branch to `0x1000`, `false` falls through. -/
def decode : List UInt8 → Option (Bool × Nat)
  | 0x90 :: _ => some (false, 1)
  | 0x66 :: 0x90 :: _ => some (false, 2)
  | 0x75 :: _ => some (true, 2)
  | _ => none

def isa : Isa platform where
  Insn := Bool
  span := 2
  decode := decode
  pc := pc
  retire branch at_ len _ _ t := pc t = at_ + len ∨ (branch = true ∧ pc t = 0x1000)

def domain : Domain isa where
  A := Unit
  holds _ _ := True
  le _ _ := true
  le_sound _ _ _ _ _ := trivial
  next (branch : Bool) at_ len _ :=
    some ((at_ + len, ()) :: if branch then [(0x1000, ())] else [])
  next_sound := by
    intro branch at_ len _ out s _ t eq _ _ step
    cases eq
    rcases step with h | ⟨rfl, h⟩
    · exact ⟨_, List.mem_cons_self .., h, trivial⟩
    · exact ⟨(0x1000, ()), by simp, h, trivial⟩

/-- The second byte after the branch site is the last byte of the segment. -/
def cert : Cert domain := ⟨[(0x1000, ()), (0x1001, ())], [(0x1003, ())]⟩

def code : Nat → Bool := fun a => decide (0x1000 ≤ a ∧ a < 0x1008)

/-- Enabled: `jnz 0x1000`. Disabled: one two-byte no-op. -/
def key : Site := ⟨0x1001, 2, [[0x75, 0x00], [0x66, 0x90]]⟩

/-- The disabled form written as two one-byte no-ops. -/
def torn : Site := ⟨0x1001, 2, [[0x75, 0x00], [0x90, 0x90]]⟩

def accepts (sites : List Site) (c : Cert domain) : Bool :=
  (parse elf false).any fun img => checkPatched domain img code sites () c

/- The single no-op is accepted. Two no-ops need a node inside the site, where the
enabled form does not decode. A table without the linked bytes is rejected. -/
/-- info: (true, false, false, false) -/
#guard_msgs in
#eval (accepts [key] cert, accepts [torn] cert,
  accepts [torn] ⟨(0x1002, ()) :: cert.nodes, cert.exits⟩,
  accepts [⟨0x1001, 2, [[0x66, 0x90]]⟩] cert)

/-- The machine retires the stored instruction, or rewrites the branch site. -/
def machine : MachineSemantics platform where
  step s l t :=
    (∃ i len, decode (fetch s.memory (pc s) 2) = some (i, len) ∧
      isa.retire i (pc s) len s l t ∧ t.memory = s.memory) ∨
    ∃ v ∈ key.variants, t.cpus = s.cpus ∧ t.memory = poke s.memory key.base v

theorem patching {img : Image} (ok : Solver.Machine.Image.check img = true)
    (init : MachineState platform) : Patching machine init img code [key] := by
  rintro s l t _ (⟨_, _, _, _, same⟩ | ⟨v, listed, _, same⟩)
  · rw [same]
    exact Keeps.refl ..
  rw [same]
  refine Keeps.poke ok _ (List.mem_singleton_self key)
    (fun y mem => Or.inl (List.mem_singleton.mp mem)) (fun y mem => ?_) listed ?_
  · cases List.mem_singleton.mp mem
    decide
  · simp only [key, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl <;> rfl

def Safe (s : MachineState platform) : Prop := 0x1000 ≤ pc s ∧ pc s ≤ 0x1003

theorem entry_safe {img : Image} {before : PhysicalMemory} {init : MachineState platform}
    (parsed : parse elf false = some img)
    (ok : checkPatched domain img code [key] () cert = true)
    (entry : img.entry = 0x1000)
    (memory : init.memory = load img before) (start : pc init = 0x1000)
    (halted : ∀ s l t, pc s = 0x1003 → machine.step s l t → pc t = 0x1003) :
    ∀ s, Reachable machine init s → Safe s := by
  refine elf_patched_safety domain parsed ok memory (patching (parse_check parsed) init)
    ?_ (start.trans entry.symm) trivial ?_ ?_
  · rintro s l t _ _ (⟨_, _, dec, step, _⟩ | ⟨_, _, cpus, _⟩)
    · refine Or.inr fun j n found => ?_
      cases dec.symm.trans found
      exact step
    · exact Or.inl ⟨congrArg (fun c => (c (0 : Nat)).arch) cpus, fun _ h => h⟩
  · rintro s ⟨n, mem, at_, _⟩ _
    change pc s = n.1 at at_
    simp only [cert, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> (unfold Safe; omega)
  · intro h _ exit s rest _
    obtain ⟨_, n, mem, at_, _⟩ := exit
    change pc h = n.1 at at_
    simp only [cert, List.mem_singleton] at mem
    subst mem
    have stays : pc s = 0x1003 := by
      obtain ⟨tr, steps⟩ := rest
      exact Steps.invariant_induction (Inv := fun u => pc u = 0x1003)
        (fun u l v at_end step => halted u l v at_end step) steps at_
    unfold Safe
    omega

end PatchedBootCheck
