import Solver.EndToEnd.PrivateSlot

open Klean.Llvm Klean.Llvm.Effect Solver.EndToEnd Solver.Machine

private def localCopy (exit : Val) : Fn where
  name := "copy"
  params := []
  ret := .i 32
  blocks := [⟨"entry", [
    ⟨some "p", .alloca (.i 32) none⟩,
    ⟨none, .store (.i 32) (.reg "p") (.int 32 5) 4⟩,
    ⟨some "x", .load (.i 32) (.reg "p") 4⟩], .ret (some exit)⟩]

example : PrivateSlot.nonEscaping (localCopy (.reg "x")) "p" = true := by decide +kernel
example : PrivateSlot.nonEscaping (localCopy (.reg "p")) "p" = false := by decide +kernel

-- Overwriting only the middle of a poisoned slot cleans just that subrange.
private def dirty := (Mem.empty.alloc 4).1
private def marked := (dirty.storeLE 1 0 4 0 true).getD Mem.empty
private def updated := (marked.storeLE 1 1 2 5 false).getD Mem.empty

example : updated.hasPoison 1 1 2 = false := by
  have wf := (Mem.storeLE_spec (Mem.alloc_wf Mem.empty_wf 4)
    (show dirty.storeLE 1 0 4 0 true = some marked by rfl)).1
  exact LoadFrame.privateStore wf
    (show marked.storeLE 1 1 2 5 false = some updated by rfl) (by decide) (by decide)

example : updated.hasPoison 1 0 4 = true := by decide +kernel

-- A later physical write can re-poison an otherwise clean region.
example : DMA.hasPoison (DMA.mark (DMA.mark (fun _ => true) 8 4 false) 10 1 true) 8 4 =
    true := by decide +kernel
