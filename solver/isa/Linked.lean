import Solver.EndToEnd.LinkedWrites
import Solver.EndToEnd.LinkedRange
import Lean

/-! Search over proposed instruction boundaries in fixed-address executables.
The caller replays every accepted slice in the kernel. -/
open Solver.Machine.Image Solver.Isa.Jit Solver.EndToEnd.LinkedBlock

private def candidate (img : Image) (pc : Nat) (widths : List Nat) : Option Block := do
  let n := widths.sum
  guard (pc < 2^64 && Elf.backed img (BitVec.ofNat 64 pc) n)
  let bytes ← window img (fun _ => true) pc n
  guard (fetch (load img (fun _ => 0)) pc n == bytes)
  let mut rest := bytes
  let mut chunks := []
  for w in widths do
    chunks := ((rest.take w).map UInt8.toBitVec) :: chunks
    rest := rest.drop w
  let xs := chunks.reverse
  guard rest.isEmpty
  return xs

/-- Propagate ranks from exits in waves. Unresolved nodes keep rank zero.
The emitted proof rechecks the proposed ranks against every decoded edge. -/
private def rangeRanks (pc : Nat) (xs : Block) : Option (List Nat) := do
  let e : Solver.EndToEnd.LinkedRange.Extent := ⟨pc, xs.flatten.length⟩
  let g := Solver.EndToEnd.LinkedGraph.layout (BitVec.ofNat 64 pc) xs
  guard (Solver.EndToEnd.LinkedGraph.accept pc xs && Solver.EndToEnd.LinkedRange.hasJump e g)
  let mut ns := List.replicate g.length 0
  let nodes := Solver.EndToEnd.LinkedGraph.decoded g
  for k in [:g.length] do
    let r := Solver.EndToEnd.LinkedRange.ranks g ns
    let updated := nodes.map fun (addr, next, op) =>
      if r addr != 0 then r addr else
      match op with
      | none => 0
      | some a =>
        if Solver.EndToEnd.LinkedRange.successors e (fun dst => r dst != 0)
            next a then k+1 else 0
    if updated == ns then break
    ns := updated
  guard (ns.headD 0 != 0)
  return ns

def main (args : List String) : IO Unit := do
  let [path, spans] := args | throw (IO.userError "expected ELF and span list")
  let file ← IO.FS.readBinFile path
  unless le file 16 2 == some 2 && le file 18 2 == some 62 do
    throw (IO.userError "expected x86-64 ET_EXEC")
  let some img := parse file false | throw (IO.userError "invalid ELF64 load map")
  let input ← IO.FS.lines spans
  for line in input do
    let fields := line.splitOn " "
    let source := fields.head? == some "source"
    let landing := fields.head? == some "landing"
    let whole := fields.head? == some "range"
    let resume := fields.head? == some "resume"
    let args := if whole || source || landing || resume then fields.tail else fields
    let some (pc :: widths) := args.mapM String.toNat?
      | throw (IO.userError "invalid span list")
    if let some xs := candidate img pc widths then
      if resume then
        let call :: body := xs.map (List.map UInt8.ofBitVec) | continue
        let next := pc + call.length
        let some d := Solver.EndToEnd.LinkedWrites.Continuation.displacement call | continue
        let rip := BitVec.ofNat 64 next
        unless X86.canonical rip && X86.canonical (rip + d) do continue
        let some plan := Solver.EndToEnd.LinkedWrites.propose next body | continue
        IO.println (Lean.toJson (pc, Solver.EndToEnd.LinkedWrites.widths plan,
          xs.map (List.map BitVec.toNat))).compress
        continue
      if source || landing then
        let body := xs.map (List.map UInt8.ofBitVec)
        if source && Solver.EndToEnd.LinkedGraph.acceptExit pc xs then
          IO.println (Lean.toJson (pc, "exclusion", widths.sum, body.map (List.map UInt8.toNat))).compress
        let ok := if source then (Solver.Binary.lift (Solver.Binary.layout pc body)).isSome
          else (Solver.Binary.decode body.flatten).isSome
        if ok then
          IO.println (Lean.toJson (pc, fields.head!, widths.sum, body.map (List.map UInt8.toNat))).compress
        continue
      if whole then
        if let some ranks := rangeRanks pc xs then
          IO.println (Lean.toJson (pc, "range", ranks, xs.map (List.map BitVec.toNat))).compress
        continue
      let linear := accept pc xs
      if linear || Solver.EndToEnd.LinkedGraph.accept pc xs then
        let bounded := linear || Solver.EndToEnd.LinkedGraph.forwardTable
          (Solver.EndToEnd.LinkedGraph.layout (BitVec.ofNat 64 pc) xs)
        IO.println (Lean.toJson (pc, linear, bounded, xs.map (List.map BitVec.toNat))).compress
      else
        let body := xs.map (List.map UInt8.ofBitVec)
        if let some plan := Solver.EndToEnd.LinkedWrites.propose pc body then
          let stores := Solver.EndToEnd.LinkedWrites.widths plan
          IO.println (Lean.toJson (pc, "writes", stores, xs.map (List.map BitVec.toNat))).compress
