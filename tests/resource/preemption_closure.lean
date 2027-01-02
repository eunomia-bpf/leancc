import Solver.EndToEnd.LinkedInterleave

open Solver Solver.Core Solver.EndToEnd Solver.EndToEnd.PreemptionClosure
open Solver.Resource.Shared Iris Iris.ORA

namespace CounterTest

def block : Resource.Block := ⟨[], [], true, [0], [], []⟩
def leaf : Resource.Fn := ⟨⟨0, 0, [0], []⟩, [block]⟩

example : accepts leaf block = true := by decide
example : ¬ (✓ view 1 2) := by rw [view_valid_iff]; decide
example : ✓ view 5 3 := view_valid_iff.mpr (by decide)

-- Balanced arithmetic alone cannot stand in for projected counter actions.
def active : Resource.Block := { block with acts := [.acq 1, .rel 1] }
def nested : Resource.Fn := ⟨⟨0, 1, [0], []⟩, [active]⟩
example : Resource.check (.leaf 0 nested) = true ∧ accepts nested active = false := by decide
example : accepts { leaf with sum := ⟨0, 0, [0, 1], []⟩ } block = false := by decide
example : accepts { leaf with sum := ⟨0, 0, [0], [3]⟩ } block = false := by decide

-- Both arms reach a return. Replacing the first RET with a tail jump or
-- inserting an actual counter store cannot earn a closed receipt.
def branches : LinkedBlock.Block := [[0x74, 1], [0xc3], [0xc3]]
example : LinkedGraph.accept 0 branches = true ∧
    returnsOnly (LinkedGraph.layout 0 branches) = true := by decide +kernel
example : returnsOnly (LinkedGraph.layout 0 [[0x74, 2], [0xeb, 0], [0xc3]]) = false :=
  by decide +kernel
example : LinkedGraph.accept 0 [[0x89, 0x08], [0xc3]] = false := by decide +kernel

-- Exhibit a real retirement, including when the word aliases the return stack.
example {p : Platform} (s : LinkedBlock.State p) (i : CpuId) (addr : X86.Val) :
    let xs : LinkedBlock.Block := [[0xc3]]
    let g := LinkedGraph.layout 0 xs
    let entry := LinkedBlock.entry s i 0 xs
    ∃ u, (LinkedGraph.machine p i g true).step entry .tau u ∧
      LinkedBlock.code u i = [] ∧ counter i addr u = counter i addr entry := by
  intro xs g entry
  have good : LinkedGraph.Good g entry i := LinkedGraph.good_install s i _
    (pc := 0) (xs := xs) (by decide +kernel)
    (LinkedBlock.fetched _ _ _ (by decide))
  have live : LinkedBlock.code entry i ≠ [] := by simp [entry, LinkedBlock.entry, xs]
  have cert := closed (f := leaf) (b := block) good live (by decide +kernel) rfl (by decide)
  obtain ⟨u, step⟩ := LinkedGraph.progress good live
  obtain ⟨_, _, b, a, mem, dec, _, run⟩ := LinkedGraph.checked_step good step
  have done : LinkedBlock.code u i = [] := by
    have bytes : b = [0xc3] := (Prod.mk.inj (List.mem_singleton.mp mem)).2
    rw [bytes] at dec
    have ret : LinkedGraph.decodeNode [0xc3] = some (.scalar .exit) := by rfl
    have eq := Option.some.inj (dec.symm.trans ret)
    rw [run, LinkedBlock.code_install, eq]
    rfl
  exact ⟨u, step, done, cert.balance ⟨_, Steps.single step⟩ done addr⟩

end CounterTest
