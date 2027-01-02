import Solver.Certificate.LinkedFlow

open Solver.Binary X86

-- Operand size, high bytes, REX extensions and exact instruction lengths.
example : decode [0x0f, 0x94, 0xc4] = some (.user ⟨.setcc .e (.reg .rax true), 3⟩) :=
  by decide +kernel
example : decode [0x41, 0x0f, 0x94, 0xc4] = some (.user ⟨.setcc .e (.reg .r12), 4⟩) :=
  by decide +kernel
example : decode [0x48, 0x63, 0x04, 0x8f] = some (.user
    ⟨.movx .sign .q .d .rax (.mem {base := some .rdi, index := some .rcx, scale := .s4}), 4⟩) :=
  by decide +kernel
example : decode [0x08, 0xc1] = some (.user ⟨.bin .or .b (.reg .rcx) (.reg .rax), 2⟩) :=
  by decide +kernel
example : decode [0x66, 0xc1, 0xc0, 8] = some (.user ⟨.rot .rol .w (.reg .rax) (.imm8 8), 4⟩) :=
  by decide +kernel
example : decode [0xf5] = some (.user ⟨.flagop .cmc, 1⟩) := by decide +kernel
example : decode [0xf8] = some (.user ⟨.flagop .clc, 1⟩) := by decide +kernel
example : decode [0xf9] = some (.user ⟨.flagop .stc, 1⟩) := by decide +kernel
#guard (decode [0xf5, 0x90]).isNone
#guard (decode [0xf8, 0xc3]).isNone
#guard (decode [0xf9, 0x90]).isNone
#guard (decode [0x41, 0x0f, 0x94]).isNone
#guard (decode [0x66, 0xc1, 0xc0]).isNone
#guard (decode [0x0f, 0x43, 0xc1, 0xc3]).isNone

-- Counter branches: rel8 only; `67` selects ECX over RCX.
example : decode [0xe3, 0xfe] = some (.user ⟨.jcxz false (-2), 2⟩) := by decide +kernel
example : decode [0x67, 0xe3, 0xfe] = some (.user ⟨.jcxz true (-2), 3⟩) := by decide +kernel
example : decode [0xe0, 0xfe] = some (.user ⟨.loop .loopne false (-2), 2⟩) := by decide +kernel
example : decode [0xe1, 0xfe] = some (.user ⟨.loop .loope false (-2), 2⟩) := by decide +kernel
example : decode [0xe2, 0xfe] = some (.user ⟨.loop .loop false (-2), 2⟩) := by decide +kernel
example : decode [0x67, 0xe0, 0xfe] = some (.user ⟨.loop .loopne true (-2), 3⟩) := by decide +kernel
example : decode [0x67, 0xe1, 0xfe] = some (.user ⟨.loop .loope true (-2), 3⟩) := by decide +kernel
example : decode [0x67, 0xe2, 0xfe] = some (.user ⟨.loop .loop true (-2), 3⟩) := by decide +kernel
-- The decoded predicate drives the step: RCX = 2 and ZF = 1, so `E0` (LOOPNE)
-- falls through while `E1` (LOOPE) and `E2` (LOOP) branch. All write RCX = 1.
private def counted (bs : List UInt8) : Option (BitVec 64 × BitVec 64) :=
  (decode bs).bind fun
    | .user i =>
      let s : Cpu := { rip := 0x40, regs := { rcx := 2 }, flags := { zf := true } }
      let t := step i s
      some (t.rip, t.regs.get .rcx)
    | _ => none

#guard counted [0xe0, 5] == some (0x42, 1)
#guard counted [0xe1, 5] == some (0x47, 1)
#guard counted [0xe2, 5] == some (0x47, 1)
#guard counted [0x67, 0xe0, 5] == some (0x43, 1)
#guard counted [0x67, 0xe1, 5] == some (0x48, 1)
#guard counted [0x67, 0xe2, 5] == some (0x48, 1)

#guard (decode [0xe3]).isNone
#guard (decode [0xe0]).isNone
#guard (decode [0x67, 0xe3]).isNone
#guard (decode [0x67, 0xe0]).isNone
#guard (decode [0xe3, 0xfe, 0x90]).isNone
#guard (decode [0x67, 0x67, 0xe3, 0xfe]).isNone
#guard (decode [0x66, 0xe3, 0xfe]).isNone
#guard (decode [0x48, 0xe3, 0xfe]).isNone

namespace FlowTest
open Solver.Certificate.LinkedFlow

-- Only the complete graph with the right contexts and permission can pass.
private def caller : Code := [((100, false), [0xe8, 1, 0, 0, 0])]
private def resumeAt : Code := [((105, false), [0xc3])]
private def callee : Code := [((106, true), [0xc3])]

example : Verified 100 0 (caller ++ resumeAt ++ callee) true :=
  verified (by decide +kernel)
#guard !check (caller ++ resumeAt ++ callee) false 100
#guard !check (caller ++ resumeAt) true 100
#guard !check (caller ++ callee) true 100
#guard !check (caller ++ resumeAt ++ [((106, false), [0xc3])]) true 100
#guard !check [((0, false), [0x75, 0xfe])] false 0
#guard !check [((0, false), [0x75, 1]), ((2, false), [0xc3])] false 0
#guard check [((0, false), [0xf5]), ((1, false), [0xc3])] false 0
#guard check [((0, false), [0xf8]), ((1, false), [0xc3])] false 0
#guard check [((0, false), [0xf9]), ((1, false), [0xc3])] false 0
#guard !check [((0, false), [0xf5, 0x90]), ((2, false), [0xc3])] false 0
#guard !check [((0, false), [0xf8, 0x90]), ((2, false), [0xc3])] false 0
#guard !check [((0, false), [0xf9, 0x90]), ((2, false), [0xc3])] false 0
example : Verified 0 0 [((0, false), [0xf5]), ((1, false), [0xc3])] false :=
  verified (by decide +kernel)
example : Verified 0 0 [((0, false), [0xf8]), ((1, false), [0xc3])] false :=
  verified (by decide +kernel)
example : Verified 0 0 [((0, false), [0xf9]), ((1, false), [0xc3])] false :=
  verified (by decide +kernel)

-- Both successors of a counter branch must be present: the taken
-- target and the fall-through. Dropping either rejects the graph.
#guard check [((0, false), [0xe3, 0xfe]), ((2, false), [0xc3])] false 0
#guard check [((0, false), [0xe3, 0x01]), ((2, false), [0xc3]), ((3, false), [0xc3])] false 0
#guard !check [((0, false), [0xe3, 0x01]), ((2, false), [0xc3])] false 0
#guard !check [((0, false), [0xe3, 0x01]), ((3, false), [0xc3])] false 0
#guard !check [((0, false), [0xe3, 0xfe])] false 0
#guard !check [((0, false), [0xe3])] false 0
#guard check [((0, false), [0x67, 0xe3, 0xfe]), ((1, false), [0xc3]), ((3, false), [0xc3])] false 0
#guard !check [((0, false), [0x67, 0xe3, 0xfe]), ((3, false), [0xc3])] false 0
#guard !check [((0, false), [0x67, 0xe3, 0xfe]), ((1, false), [0xc3])] false 0
#guard check [((0, false), [0xe0, 0xfe]), ((2, false), [0xc3])] false 0
#guard !check [((0, false), [0xe0, 0xfe])] false 0
#guard check [((0, false), [0xe0, 0x01]), ((2, false), [0xc3]), ((3, false), [0xc3])] false 0
#guard !check [((0, false), [0xe0, 0x01]), ((2, false), [0xc3])] false 0
#guard !check [((0, false), [0xe0, 0x01]), ((3, false), [0xc3])] false 0
#guard check [((0, false), [0xe1, 0x01]), ((2, false), [0xc3]), ((3, false), [0xc3])] false 0
#guard check [((0, false), [0xe2, 0x01]), ((2, false), [0xc3]), ((3, false), [0xc3])] false 0
#guard check [((0, false), [0x67, 0xe2, 0x01]), ((3, false), [0xc3]), ((4, false), [0xc3])] false 0
#guard !check [((0, false), [0x67, 0xe2, 0x01]), ((3, false), [0xc3])] false 0
#guard !check [((0, false), [0x67, 0xe2, 0x01]), ((4, false), [0xc3])] false 0

example : Verified 0 0 [((0, false), [0xe3, 0x01]), ((2, false), [0xc3]),
    ((3, false), [0xc3])] false := verified (by decide +kernel)
example : Verified 0 0 [((0, false), [0xe0, 0x01]), ((2, false), [0xc3]),
    ((3, false), [0xc3])] false := verified (by decide +kernel)

end FlowTest

namespace FrameEpilogueTest
open Solver.Certificate.LinkedFlow

-- PUSH immediates are sign-extended to a quadword.
private def opOf (bs : List UInt8) : Option Op :=
  (Solver.Certificate.LinkedFlow.decode bs).map Action.op

example : opOf [0x6a, 0xff] = some (.push .q (.imm (-1))) := by decide +kernel
example : opOf [0x68, 0x78, 0x56, 0x34, 0x92] =
    some (.push .q (.imm 0xffffffff92345678)) := by decide +kernel
example : opOf [0xc9] = some .leave := by decide +kernel
#guard (Solver.Certificate.LinkedFlow.decode [0x6a]).isNone
#guard (Solver.Certificate.LinkedFlow.decode [0x68, 0, 0, 0]).isNone
#guard (Solver.Certificate.LinkedFlow.decode [0x66, 0x6a, 1]).isNone
#guard (Solver.Certificate.LinkedFlow.decode [0x66, 0xc9]).isNone
#guard (Solver.Certificate.LinkedFlow.decode [0xc9, 0x90]).isNone

-- push $1; leave; ret
private def framed : Code :=
  [((0, false), [0x6a, 1]), ((2, false), [0xc9]), ((3, false), [0xc3])]

example : Verified 0 0 framed true := verified (by decide +kernel)
#guard !check framed false 0
#guard !check (framed.take 2) true 0
-- LEAVE moves RSP off the saved return word of a callee.
#guard !check [((0, false), [0xe8, 1, 0, 0, 0]), ((5, false), [0xc3]),
  ((6, true), [0xc9]), ((7, true), [0xc3])] true 0

end FrameEpilogueTest

namespace CanonicalFetchTest
open Solver.Certificate.LinkedFlow

/-- The last canonical low address starts a two-byte instruction whose
fallthrough crosses into the noncanonical half. Its taken target is canonical,
so the fetch span and fallthrough checks reject it. -/
private def boundaryLoop : Code :=
  [((0x0000_7fff_ffff_fffe, false), [0xe0, 0xfc]),
   ((0x0000_7fff_ffff_fffc, false), [0xc3]),
   ((0x0000_8000_0000_0000, false), [0xc3])]

/-- Two bytes lower, both successors and every fetch span stay canonical. -/
private def nearbyLoop : Code :=
  [((0x0000_7fff_ffff_fffc, false), [0xe0, 0xfc]),
   ((0x0000_7fff_ffff_fffa, false), [0xc3]),
   ((0x0000_7fff_ffff_fffe, false), [0xc3])]

#guard !check boundaryLoop false 0x0000_7fff_ffff_fffe
#guard check nearbyLoop false 0x0000_7fff_ffff_fffc

-- A sequential predecessor also ends at the noncanonical boundary.
private def boundaryNop : Code :=
  [((0x0000_7fff_ffff_fffe, false), [0x90]),
   ((0x0000_8000_0000_0000, false), [0xc3])]

private def nearbyNop : Code :=
  [((0x0000_7fff_ffff_fffd, false), [0x90]),
   ((0x0000_7fff_ffff_fffe, false), [0xc3])]

#guard !check boundaryNop false 0x0000_7fff_ffff_fffe
#guard check nearbyNop false 0x0000_7fff_ffff_fffd

-- A conditional branch whose fallthrough is noncanonical is rejected both
-- when entered directly and through its canonical taken edge.
private def boundaryBranch : Code :=
  [((0x0000_7fff_ffff_fffe, false), [0x75, 0xfc]),
   ((0x0000_7fff_ffff_fffc, false), [0xc3]),
   ((0x0000_8000_0000_0000, false), [0xc3])]

#guard !check boundaryBranch false 0x0000_7fff_ffff_fffe
#guard !check boundaryBranch false 0x0000_7fff_ffff_fffc

-- The noncanonical row can also be the entry itself.
private def highRow : Code :=
  [((0x0000_8000_0000_0000, false), [0xc3])]

private def canonicalLow : Code :=
  [((0x0000_7fff_ffff_fffe, false), [0xc3])]

#guard !check highRow false 0x0000_8000_0000_0000
#guard check canonicalLow false 0x0000_7fff_ffff_fffe

end CanonicalFetchTest
