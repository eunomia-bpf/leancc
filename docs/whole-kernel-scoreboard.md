# Whole-kernel scoreboard

## Property-relative coverage

This scoreboard is consolidated at `d270d80e` (PR #1797, the current
`origin/main` HEAD), superseding the `de38df78` (PR #1759)
consolidation below. No headline count in this refresh was
re-measured: every updated row reconciles against the exact merged
commit cited in its section, and the remaining rows retain their
earlier property-specific measurements. The commit after
`de38df78` proves the BusyBox echo real task-comm write and the
`do_group_exit` to `do_exit` transition from linked ELF bytes
(`d270d80e`, PR #1797): a new `OutputRoute` checkpoint chain ends
after the exit-code store at `do_exit + 0x148` via
`LinkedWrite.closedOutput`, extending the 1,052-instruction
execution described in the 4-layer handoff section below without
changing its headline count. The commits after `ee226d6e` are a
scoreboard provenance refresh (`08e64b3b`,
PR #1799), HTML comments ignored when scanning scoreboard
provenance (`9649679e`, PR #1795), surplus operands rejected in
freeze, casts and aggregate indices (`1d62b356`, PR #1785),
`llvm-as` probed for `-opaque-pointers` before fixture validation
(`f335ea9e`, PR #1793), cyclic SSA budgets, sentinel completion
and executed call bounds proved (`66962af2`, PR #1762) and
overlapping inline memcpy rejected with memory-intrinsic length
masked to overload width (`de38df78`, PR #1759). Of these only
`66962af2` changes a count cited here: the inductive loop-bound
inventory it replays (1,408 / 5,011 comparable, 2,347 expanded)
is the row refreshed below. The commits after
`d970dd5b` are a scoreboard provenance refresh (`bb92a3cc`,
PR #1701), fence character and length tracking in the scoreboard
prose scanner (`a47ecc13`, PR #1682), negative soundness pins for
loop bounds and lock order (`8dbff021`, PR #1712), recursive field
descent and signed callback installations (`846cd34c`, PR #1685),
branch, switch and select selectors read at their width
(`ad761d63`, PR #1643), negative soundness pins for
checked-overflow widths and operand kinds (`5e62de36`, PR #1693),
scoreboard self-edge rejection across abbreviation spellings
(`78ff03b7`, PR #1703), instructions kept that share a line with
their block label (`c206abdf`, PR #1457), LLVM comment text
ignored when joining instruction lines (`14e07807`, PR #1698),
opposite arms of a repeated condition rejected on the counter
route walk (`edf3886f`, PR #1670), linked x86 calls, exchanges and
locked arithmetic (`aee449b2`, PR #1705), negative soundness pins
for dangling targets and successors (`74ee05f0`, PR #1664),
competing ET_REL relocations checked by their write widths
(`1c5082e5`, PR #1713), negative soundness pins for width-1 casts
and special operands (`d4d40be9`, PR #1674), negative soundness
pins for out-of-range args, globals and unit operands
(`bebbd6e3`, PR #1680) and negative soundness pins for descending
loops and height bounds (`7c025ad9`, PR #1688) and resource-summary
and cache lookups keyed by LLVM symbol identity (`69c2a8df`,
PR #1727), a scoreboard provenance refresh (`ae40d79c`, PR #1733),
negative soundness pins for shift/division masking and poison
(`a69342cb`, PR #1721), negative soundness pins for narrow switch
widths (`52aca405`, PR #1743), comma-led alloca operands joined
across physical lines (`e43b9d85`, PR #1720), negative soundness
pins for sign-extension sign-bit boundaries (`1abee07f`, PR #1726),
preemption adequacy counted only for receipts that prove it
(`c3425ae7`, PR #1728) and negative soundness pins for unmodelled
terms and successor heights (`acd4551c`, PR #1738), competing LLVM
definitions counted by symbol identity (`1b177125`, PR #1697),
orphaned negative soundness suites wired into CI (`fc7cd26c`,
PR #1753), Flow barrier admission gated on the checked marker shape
(`792e93fe`, PR #1749) and `test_has_extram` wired into the Forward
selector certificates CI step (`66703b0a`, PR #1765), block
operands resolved by LLVM identity before assigning labels
(`13b48da5`, PR #1745), quoted names with spaces ignored in
`Instr.extram` detection (`81289533`, PR #1748), a scoreboard
provenance refresh (`d427886e`, PR #1773), guarded counter
replay extended and comparable consolidation changes measured
(`324db143`, PR #1750) and linked indirect calls, conditional
memory paths and framed transfers validated (`a74402b6`,
PR #1747), a scoreboard provenance refresh (`f0d9b891`,
PR #1786), all negative soundness tests wired into CI
(`03e26b12`, PR #1565) and constant global addresses read
as `ptrtoint` operands (`ee226d6e`, PR #1775). Of these
only `aee449b2` changed a count cited here: the inline-assembly
inventory it moves (21,820 / 17,086 / 14,278, 249 remaining) is
the row refreshed below. The header revision cited before the
earlier refresh, bc8d092b, does not resolve in this repository's
history and is not cited further.

Each row counts a separate property. A function can occur
in several rows. The SSA rows count proofs about the emitted
function on `Klean.Llvm.Effect.Hardware.machine`, except that callee execution uses
[a machine with a call stack](#write-exclusion-through-direct-callees) and selector proofs
for functions with calls use
[the machine in which calls return](#functions-that-make-calls). The linked rows count distinct
function ranges, instruction addresses, taken edges, interrupt flag updates
or data slots in the final executable. These populations overlap and differ from the SSA and
inline assembly inventories.

| Property and unit | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| [Preemption balance](../tests/extractor/preempt.toml), functions | 16,979 | 3,402 | 3,402 | [271 guarded](ssa-counter-return.md) |
| [Defined branch and switch selectors](../solver/Solver/Flow/Dispatch.lean), SSA functions | 16,979 | 2,813 | 2,813 | 400 |
| [Write exclusion](../solver/Solver/Flow/ReadOnly.lean), SSA functions | 16,979 | 1,545 | 1,545 | 1,545 |
| [Write exclusion with callee execution](#write-exclusion-through-direct-callees), SSA functions with direct calls | 16,979 | 241 | 241 | 241 |
| [Step bound with callee execution](#step-bounds-through-direct-callees), SSA functions with direct calls | 16,979 | 201 | 201 | 201 |
| [Step bound](../solver/Solver/Flow/StepBound.lean), SSA functions | 16,979 | 2,530 | 2,530 | 2,530 |
| [Step bound across straight-line assembly](#step-bounds-across-straight-line-inline-assembly), SSA functions with assembly | 16,979 | 1,788 | 1,788 | 0 |
| [Defined shared stores](../solver/Solver/Flow/DefinedStores.lean), SSA functions | 16,979 | 254 | 254 | 112 |
| [Read before write](../solver/Solver/Flow/AccessOrder.lean), SSA functions | 16,979 | 101 | 101 | 101 |
| [Canonical sequential effects](#linked-inline-segment-loads), inline assembly sites | 22,069 | 21,820 | 17,086 | 14,278 |
| [Sequential write exclusion](../solver/Solver/Certificate/LinkedBlock.lean), linked x86-64 ranges | 16,435 | 3,142 | 3,142 | 3,142 |
| [Scalar store footprints](../solver/Solver/EndToEnd/LinkedWrites.lean), linked x86-64 ranges | 16,435 | 414 | 414 | 414 |
| [Writes from direct call continuations](#writes-from-direct-call-continuations), linked x86-64 call sites | 48,056 | 1,300 | 1,300 | 1,300 |
| [Execution to first transfer with stores](#store-range-execution), linked x86-64 ranges | 16,435 | 414 | 414 | 414 |
| [Register recovery after stack allocation](#linked-entry-stack-allocation), linked entry prefixes | 16,435 | 1,853 | 1,853 | 1,853 |
| [Selected CPU write exclusion under interference](../solver/Solver/EndToEnd/LinkedInterleave.lean), linked x86-64 ranges | 16,435 | 2,842 | 2,842 | 2,842 |
| [Linked preemption counter preservation](#linked-preemption-counter-preservation), x86-64 ranges | 16,435 | 982 | 982 | 982 |
| [Translated instruction fetch and write exclusion](../solver/Solver/EndToEnd/TranslatedBlock.lean), linked x86-64 ranges | 16,435 | 1,833 | 1,833 | 1,833 |
| [Translated fetch, write exclusion, step count and TLB contents at every prefix](#translated-execution-prefixes), linked x86-64 ranges | 16,435 | 2,206 | 2,206 | 2,206 |
| [Interrupt admission](../solver/Solver/Machine/Interrupt/Shadow.lean), linked CLI or STI addresses | 676 | 616 | 616 | 616 |
| [STI and HLT wake-up](../solver/Solver/Machine/Interrupt/Shadow.lean), linked adjacent pairs | 1 | 1 | 1 | 1 |
| [Scalar port exchanges](../solver/Solver/Certificate/LinkedPort.lean), linked x86-64 addresses | 337 | 319 | 319 | 319 |
| [Polled byte trace](../solver/Solver/EndToEnd/SerialTrace.lean), linked OUT via DX addresses under driver invocation | 111 | 111 | 111 | 111 |
| [Absolute target and ENDBR64 step](../solver/Solver/Certificate/LinkedPointer.lean), linked slots | 4,193 | 3,944 | 3,944 | 3,944 |
| [Stable target and write exclusion through transfer](../solver/Solver/Certificate/LinkedPointer.lean), linked slots | 4,193 | 1,093 | 1,093 | 1,093 |
| [Fair exit through a pointer slot under interference](../solver/Solver/EndToEnd/LinkedInterleave.lean), linked slots | 4,193 | 1,099 | 1,099 | 1,099 |
| [First-transfer step bound](../solver/Solver/Certificate/LinkedBlock.lean), linked x86-64 ranges | 16,435 | 2,812 | 2,812 | 2,812 |
| [Selected CPU step bound under interference](#selected-cpu-write-exclusion-under-interference), linked x86-64 straight-line ranges | 16,435 | 2,356 | 2,356 | 2,356 |
| [Write exclusion through external conditional transfers](#write-exclusion-through-external-conditional-transfers), linked x86-64 source ranges | 249 | 107 | 107 | 107 |
| [Taken conditional RIP and first destination instruction](#external-conditional-destinations), linked x86-64 edges | 544 | 461 | 461 | 461 |
| [Range-exit bound through internal direct jumps](../solver/Solver/EndToEnd/LinkedRange.lean), linked x86-64 ranges | 16,435 | 80 | 80 | 80 |

The step-bound row above (2,530) is on the same 16,979-function extracted
inventory as the superseded 1,847 count; the callee-execution (201) and
ranked-loop rows remain disjoint subpopulations and are not added into it.
The defined-selector and defined-shared-store rows likewise take their
consolidated counts (2,813 / 400 and 254 / 112) from the later sections
below, which record the producing replays.
- **Extracted** counts the complete input inventory for each property.
- **LocallyCertified** requires successful reflective replay and axiom audit.
  The sweep checks a binary discipline for preemption increments and
  decrements. Of 860 active functions, 645 passed, 102 released an unheld
  resource, 40 had conflicting states, 33 had conflicting exits and 40
  hit a forbidden held state in this projection. The other 16,119 functions
  have no explicit actions or declared interface in this pack. The call
  graph replay certifies 2,757 of those functions. The other 13,362
  receive no credit.
- Of the 645 active certificates, **271** close on a nonzero,
  nonwrapping invocation through RET (271 / 645, 42.02%), up from 163
  (25.27%) at `e28f1e86` (PR #1341) and from 32. Each executes both GS
  updates. The [replay](ssa-counter-return.md)
  checks a nonempty domain for each selected path, including 25 walks
  across more than two SSA blocks. `babcadca` (PR #1436) closes 138
  direct calls, 103 calls while holding the counter, 39 balanced nested
  calls, 54 locked paths, 19 switch paths and 4 repeated-condition
  paths; these subclasses overlap. All 22 live witness paths are
  verified at `810cda5f` (PR #1403) and preserved at `babcadca`
  (PR #1436) in
  [`tests/resource/preempt_deps.lean`](../tests/resource/preempt_deps.lean).
  Other data branches remain open.
- **ConditionallyMachineVerified** requires a theorem on reachable states
  of one machine, with residual assumptions in its premises.
- **ClosedForProperty** requires transitive implementation, hardware and
  artifact obligations to be settled for the named property.

### Provenance refresh

This refresh consolidates `origin/main` at revision `d270d80e`
(PR #1797) as the provenance index, superseding the `de38df78`
(PR #1759) index it replaces. Every updated row cites the exact
merged commit that produced it; the remaining rows retain their
earlier property-specific measurements and are not re-measured here.
Every abbreviated commit id cited in this file resolves in git history.
An explicit provenance edge `` `prerequisite` → `producer` `` additionally
asserts that the prerequisite is a strict ancestor of the producer; the
checker enforces that ordering in full-history mode. Plain prose such as
"building on" or "supersedes" asserts no ordering:

```sh
python3 scripts/check_scoreboard.py --check-git --require-git-ok
```

| Consolidated area | Commit | Headline result |
| --- | --- | --- |
| Linked inline assembly | `aee449b2` (PR #1705) | 21,820 / 22,069 locally certified; 17,086 / 22,069 machine-verified; 14,278 / 22,069 closed (64.70%) |
| SSA preemption balance | `babcadca` (PR #1436) | 271 / 645 guarded returns (42.02%) |
| Whole-function mutable-memory certificates | `66f74569` (PR #1237) | 127 unmodified functions |
| Recursive SCC termination and Linux indirect calls | `021525bd` (PR #1409) | 12 recursive SCC proofs; 114 / 2,835 indirect calls |
| Inductive SSA loop bounds | `66962af2` (PR #1762) | 1,408 / 5,011 combined comparable; 2,347 expanded |
| Universal SSA-to-binary translation validation | `d116b91b` (PR #1499) | 1,263 strict / 1,351 body universal proofs |
| 4-layer closed null-write and exit-group handoff | `5602f72f` (PR #1554) | 1 / 1 / 1 / 1 over 1,052 linked ELF instructions |
| Echo task-comm write and `do_group_exit` → `do_exit` transition | `d270d80e` (PR #1797) | `LinkedWrite.closedOutput` ends at `do_exit + 0x148` after the exit-code store; extends the 1,052-instruction execution without changing its headline count |
| Current `origin/main` HEAD (loop bounds updated at `66962af2`; no other count changed since `aee449b2`) | `d270d80e` (PR #1797) | Echo task-comm write and `do_group_exit` → `do_exit` transition; no scoreboard count re-measured since `66962af2` (PR #1762) |
| Architecture consolidation | `3ffd0eb8` (PR #1466) | `EndToEnd/*.lean` 26, `Linked*.lean` 22 |
| Console replay: syscall register restore | `6bbaa611` (PR #1213) | `entry_SYSCALL_64` save/restore bound to loaded `vmlinux` bytes |
| Console replay: RAM-coherent user stores | `3949025c` (PR #1340) | Linux 7.4 `do_syscall_64` fast-path replay |
| External `eDieSeL` Lake dependency | `523a60f0` (PR #1285) | Pinned external dependency |
| License | `e058bc5e` (PR #1302) | MIT license |

#### Inductive SSA loop bounds (`--loop-visits 0`)

`66962af2` (PR #1762), superseding `65fcca87` (PR #1489), proves
inductive step bounds over **5,011** cyclic functions (musl 362,
BusyBox 224 and Linux 4,425) at `--loop-visits 0`, over 19,498
extracted functions in 2,238 files: **359** whole-function
internal-body proofs (39 musl, 30 BusyBox, 290 Linux), **1,049**
direct-caller proofs (87 musl, 54 BusyBox, 908 Linux),
**1,408 (28.10%)** comparable combined and **2,347 (46.84%)**
expanded combined, **939** returning proofs, **851** call-free
cycles (74 musl, 45 BusyBox, 732 Linux) and **153** nested
lexicographic proofs (13 musl, 5 BusyBox, 135 Linux). Comparable
is internal-body plus direct-caller; expanded adds the returning
proofs. All **262** internal bodies from `65fcca87` replay at
their original SSA identities, 261 with identical receipts; the
32-bit `arch/x86/boot/string.c` `strncmp` is retained in
`retained.json` and excluded from the current totals. The
`65fcca87` counts of 262 internal-body, 532 call-free cycles,
871 (17.38%) comparable and 1,219 (24.33%) expanded, and the
earlier `27bcebe9` (PR #1370) count of 914 / 5,011 (18.24%), are
superseded by the counts above; the 96-function ranked-loop
replay in its section remains a pre-nested internal count.
The production replay also records 21 universal executed-call
bounds and 12 completion certificates, none added to the
comparable or expanded totals. `dispatch.py`, `ssa.py` and
`sweep.py` share the `ReducedProduct` unification.

The 126 / 316 split is the earlier, disjoint baseline in
`tests/summary/README.md` (the `#1016` replay at `b8658368`, PR
#1136), not the consolidated 1,408 / 2,347 above, and the two must
not be added or compared as if they were the same population: the
126 are internal-body proofs for the whole function, while the 316
are caller-only proofs for functions that make direct calls, whose
bounds charge caller steps only, exclude callee work and give no
guarantee of callee termination: every reply, including poison or
a fault, is covered, and a callee can return. In that baseline,
94 of the 316 caller-only functions also pass the locality test
(call-free cycles), so 220 of the full baseline is the loop-local
count (126 internal-body plus 94 caller-only), leaving 222 with
calls in cycles under the historical classification, and all 126
internal proofs remain internal under the current checker.

| Baseline snapshot (`b8658368`) | Cyclic | Internal-body | Caller-only (direct calls) | Combined |
| --- | ---: | ---: | ---: | ---: |
| musl 1.2.5 | 362 | 15 | 27 | 42 |
| BusyBox 1.37.0 | 224 | 4 | 2 | 6 |
| Linux 7.4 | 4,425 | 107 | 287 | 394 |
| Total | 5,011 | 126 | 316 | 442 |

The Linux figures 107 and 287 in `tests/summary/README.md` are the
Linux row above, and remain separate from the 201 historical
direct-call step-bound functions, which count whole direct-call
trees on the callee-executing call-stack machine
([step bounds through direct callees](#step-bounds-through-direct-callees))
rather than caller-only loop bounds. The consolidated `66962af2` counts above supersede this
baseline; the baseline is kept only to record the internal-body
vs caller-only distinction.

The linked preemption counter proof has **22 live witness paths**
across 8 entrypoints, checked by `tests/resource/preempt_deps.lean`
(proof bodies only, no types, imports or axiom-audit registrations).
Verified at `810cda5f` (PR #1403) and preserved at `babcadca`
(PR #1436). The `LinkedCounter.Fast.replay` rows explicitly include
the real `CounterTransfer.transfer` edge, so the dependency chain is
`Fast.replay -> Fast.closed -> CounterTransfer.transfer -> ...`,
not a direct `Fast.closed -> FlowOwnership.verified` hop:

| Root | Target | Witness path (from `CounterTransfer.transfer`) |
| --- | --- | --- |
| `LinkedCounter.closed` | `Iris.BI.sep_mono_left` | `FlowOwnership.verified` → `UPred.ownM_update_frame` → `Iris.BI.sep_mono_left` |
| `LinkedCounter.closed` | `UPred.bupd_ownM_update` | `FlowOwnership.verified` → `UPred.ownM_update_frame` → `UPred.bupd_ownM_update` |
| `LinkedCounter.closed` | `MoverLogic.thread_effect_reducible` | `CounterTransfer.reducible` → `MoverLogic.thread_effect_reducible` |
| `LinkedCounter.closed` | `MoverLogic.right_commute_state` | `CounterTransfer.moves` → `MoverLogic.right_commute_state` |
| `LinkedCounter.Fast.replay` | `Iris.BI.sep_mono_left` | `Fast.closed` → `CounterTransfer.transfer` → `FlowOwnership.verified` → `UPred.ownM_update_frame` → `Iris.BI.sep_mono_left` |
| `LinkedCounter.Fast.replay` | `UPred.bupd_ownM_update` | `Fast.closed` → `CounterTransfer.transfer` → `FlowOwnership.verified` → `UPred.ownM_update_frame` → `UPred.bupd_ownM_update` |
| `LinkedCounter.Fast.replay` | `MoverLogic.thread_effect_reducible` | `Fast.closed` → `CounterTransfer.transfer` → `CounterTransfer.reducible` → `MoverLogic.thread_effect_reducible` |
| `LinkedCounter.Fast.replay` | `MoverLogic.right_commute_state` | `Fast.closed` → `CounterTransfer.transfer` → `CounterTransfer.moves` → `MoverLogic.right_commute_state` |

These 8 rows are the complete set of Iris / MoverLogic witness paths
checked by `tests/resource/preempt_deps.lean`: 4 targets from each of
`LinkedCounter.closed` and `LinkedCounter.Fast.replay`, namely
`Iris.BI.sep_mono_left`, `UPred.bupd_ownM_update`,
`MoverLogic.thread_effect_reducible` and
`MoverLogic.right_commute_state` (the file's `ownership` and `moves`
lists). The same file additionally checks, but this table does not
list, the machine-lift witness `Solver.Core.Reachable.invariant_induction`
from `PreemptionClosure.replay`, `Solver.Resource.verified`,
`verifiedNet`, `Correlated.verified_correlated`, `Nested.verified`
and `Shared.verified`.

#### Universal SSA-to-binary translation validation

`d116b91b` (PR #1499), building on `c6ff1a34` (PR #1224) (`c6ff1a34` → `d116b91b`), validates over 19,081 ELF symbols with 16,895
matched LLVM functions, with the `Simulation.satisfied_observed`
contract transferring under the stricter default. The strict default
and the body comparison are kept side by side:

| Measure | Strict default | Body comparison |
| --- | ---: | ---: |
| Universal proofs (total) | 1,263 | 1,351 |
| Universal proofs (Linux) | 1,098 | 1,180 |
| Universal proofs (musl) | 160 | 166 |
| Universal proofs (BusyBox) | 5 | 5 |
| Universal branching | 89 | 94 |
| Universal memory effects | 272 | 306 |
| Universal memory effects, framed spills | 23 | 26 |
| Executed direct `CALL` correspondences | 63 | 68 |
| Tail transfers | 324 | 348 |
| Sample-only proofs | 4 | 14 |

Mutable non-stack writes: **25** (14 Linux + 11 musl). **82** symbolic
translation statements are recorded in
[`.klean/AxiomCheck.lean`](../.klean/AxiomCheck.lean). An adversarial
`0x74` JE to `0x75` JNE ELF byte-flip is rejected. The earlier
`1114eb18` (PR #1373) count of 851 universal proofs is superseded by
the strict-default 1,263 above. The **633** figure sometimes
associated with this population is not a translation-validation
count: no 633-function population exists in this repository's
history, and the strict-default (1,263) and body (1,351) totals
above are the complete reconciliation of this population. The
only 633-sized figure in the tree is the unrelated `63309b96`
commit id (PR #1265), which is not a count.

#### Whole-function mutable-memory certificates

`66f74569` (PR #1237) certifies **127 unmodified functions** (91 Linux,
35 musl, 1 BusyBox) requiring real private writes, with 0 read-only
inflation, building on 385 private-object functions in PR #1125. This
is a separate whole-function property; it is not added to the
[Defined shared stores](../solver/Solver/Flow/DefinedStores.lean) row
above, which keeps its own honest count.

#### Recursive SCC termination and Linux indirect calls

`021525bd` (PR #1409) proves **12 well-founded recursive SCC** proofs
(8 Linux + 4 musl), 7 with full execution block bounds and negative
cycle rejection, and verifies **114 / 2,835** default Linux indirect
calls against 75 ELF relocation columns / 141 ordered entries, 14
read-only and 16 step-bounded. The earlier `57701666` (PR #1287)
count of 7 SCC proofs and 48 / 2,835 indirect calls is superseded.

#### 4-layer closed null-write and exit-group handoff

`5602f72f` (PR #1554) proves the single connected execution from
`echo_main` through `malloc`, a RAM-coherent payload, musl `write`,
`entry_SYSCALL_64`, `do_syscall_64`, `__x64_sys_write`, `ksys_write`,
`fdget_pos`, `vfs_write`, the loaded `null_fops.write` (`write_null`),
`arch_exit_to_user_mode_prepare`, `SYSRET`, `echo_main`'s status check
`0`, `free`, and musl `_Exit(0)` to `__x64_sys_exit_group + 13` at
`0xffffffff8105336d` in kernel mode with `RDI = 0` immediately before
`call do_group_exit`. It is one connected execution over **1,052**
linked ELF instructions of unmodified BusyBox 1.37.0
`busybox_unstripped`, musl 1.2.5 `libc.so` and Linux 7.4 `vmlinux`,
using `LinkedWrite.closed` plus the constructive non-vacuity
`LinkedWrite.nonempty` with ZERO `Dispatch.Returns`:

| Layer | Count |
| --- | ---: |
| Extracted | 1 |
| LocallyCertified | 1 |
| ConditionallyMachineVerified | 1 |
| ClosedForProperty | 1 |

`usecases/busybox/ci/test_closed_replay.py` passes 5/5 for the
null-write execution, with 4/4 genuine non-OOM Lean-kernel tamper
rejections. The comm execution `d270d80e` (PR #1797) extends the
same fixture through a one-byte write to the task name (`current->comm`
`[10] + [0]*15`) and the `do_group_exit` to `do_exit` transition,
ending after the exit-code store at `do_exit + 0x148` in 1,494
steps (`ClosedForProperty` 1), with `test_closed_output` plus six
comm tamper-rejection tests. The separate async TTY
[`usecases/busybox/scripts/console.py`](../usecases/busybox/scripts/console.py)
row stays honest at Extracted 1, LocallyCertified 1,
ConditionallyMachineVerified 1, ClosedForProperty 0 (9/9
`test_console.py` PASS). Merged progress behind those counts:
`6bbaa611` (PR #1213) bounds the `entry_SYSCALL_64` 21-push save and
14-pop exit and stack switch to loaded `vmlinux` bytes, and
`3949025c` (PR #1340) makes user stores RAM-coherent through
`Layout.space` and replays the decoded Linux 7.4 `vmlinux`
`do_syscall_64` fast path, rejecting a tampered body.

#### Architecture consolidation

`3ffd0eb8` (PR #1466), building on `810cda5f` (PR #1403), consolidates
the end-to-end layer: `EndToEnd/*.lean` is now **26** files (down
57.4% from 61), `Linked*.lean` is **22**, with **0** lower-layer
inversions and **0** target-side Lean files.

#### Guarded SSA preemption

`babcadca` (PR #1436) closes **271 / 645 (42.02%)** guarded counter
returns (138 direct calls, 103 calls while holding the counter, 39
balanced nested calls, 54 locked, 19 switches, 4 repeated conditions;
subclasses overlap). All **22** live witness paths in
`tests/resource/preempt_deps.lean` are preserved from `810cda5f`
(PR #1403).

#### Local inline assembly and `PrivAsmTCB` (`aee449b2`, PR #1705)

`aee449b2` (PR #1705) reconciles the 22,069-site inline-assembly
inventory with **ZERO discrepancy**: **21,820 LocallyCertified** plus
**249** remaining `PrivAsmTCB` sites, i.e. `21,820 + 249 = 22,069`.
The closed count is **14,278 / 22,069 (64.70%)**: **9,965** nonempty
linked instruction effects plus **4,313** empty compiler barriers,
i.e. `9,965 + 4,313 = 14,278`. The machine tier is **17,086 /
22,069**: 15,818 direct proofs plus 1,268 linked call transfers.
The `512e2b74` (PR #1430) count of 21,769 locally certified, 300
remaining and 12,427 closed (56.31%) is superseded, as is the
`db1629b2` (PR #1266) count of 10,732 closed (48.63%).
The #1237 count of 127 whole-function mutable-memory certificates is
a separate whole-function property and is not added to this row or
to the defined-shared-stores row.

### Linked executable memory preservation

The minimal `vmlinux` has SHA-256
`b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b`.
Its 16,490 nonempty function symbols describe 16,435 distinct pairs of
virtual address and size. Aliases at the same range count once. The
[sweep](../solver/isa/linked.py) closed **3,053** ranges for sequential
memory preservation through the first RET or unconditional direct JMP.
This retains all 1,833 ranges from `a871cf8` and adds 422 straight-line
ranges, 697 with conditional branches and 101 that transfer before the
symbol ends. The last group has no earlier conditional branch, so the
property covers the prefix through that transfer. Its receipts record the
symbol size as `extent`, and replays bound to a whole symbol skip them.
Of the remaining 13,382 ranges, 512 lacked a complete proposal ending in a
supported transfer. Lean rejected 12,870 proposals, including unsupported
instructions, unresolved conditional edges and windows outside executable
segments.

| Replay path | Closed ranges |
| --- | ---: |
| Straight line ending in a near return | 1,114 |
| Straight line ending in a direct jump | 1,242 |
| Conditional control flow | 697 |

Of the straight-line ranges, 924 returning and 998 jumping ranges contain
work before the transfer beyond ENDBR64. The conditional ranges contain
2,549 conditional jumps. Of these ranges, 241 contain a backward or
self edge and 596 contain multiple RET or JMP instructions. These counts
describe the decoded graph. A particular execution may visit only part of it.

GNU `readelf` supplies the inventory and `objdump` proposes instruction
lengths. Lean parses the ELF64 program headers with `Machine.Image`,
requires one executable file-backed segment via `Jit.Elf.backed` and
checks each window against loaded memory. The driver compares those bytes
with the disassembly. The kernel checks each literal address, byte list
and partition with `LinkedBlock.replay` or
[`LinkedGraph.replay`](../solver/Solver/Certificate/LinkedGraph.lean).
The file digest and symbol inventory are external provenance. The loader
theorem applies to any parsed image with the recorded window.

Each proof starts a live CPU at that address with the window copied over
arbitrary x86 memory. Data, stack and instruction fetches use that same
store. A failed decode would allow arbitrary changes. The invariant
excludes that case, and `ContractSatisfied` proves every step preserves
the store and its flat byte projection. `ForwardSim` relates concrete
fetches to the fixed instructions. Straight-line execution takes the
recorded number of steps. For short and near Jcc, both the fall-through
and the taken target must be instruction boundaries inside the range.
Every finite execution has a matching graph trace. Every reachable
nonterminal state can step, even on a cycle. Termination remains open.
Each receipt has an empty residual list and passes the axiom audit.

`LinkedBlock.Closed.bounded` gives each straight-line range a step bound on
the selected processor without interference. Execution from the entry
retires at most the recorded instruction count and can step exactly until
it reaches that count. `LinkedGraph.Receipt.bounded` gives the same upper
bound to conditional ranges whose successors all lie at higher addresses,
which can step until they exit. The bound covers 2,356 straight-line and 456
conditional ranges, at most 219 instructions in this build. Conditional
ranges with a backward or self edge receive no bound.

The first-transfer check ends at the first RET or unconditional direct JMP, including
a possible terminal fault. The destination has no implied contract.
This sequential result excludes concurrent interference, translation,
runtime patching, boot reachability, successful return and source
correspondence. No SSA or inline site receives credit from a matching name.

The separate `range_bound` check covers 80 whole symbols containing internal
direct jumps, out of 6,906 proposed partitions with such jumps. Lean checks
the executable mapping, symbol extent and instruction bytes. From the entry,
each ordinary successor, both conditional successors and every internal
direct jump must reach a checked boundary with a smaller positive rank.
A zero rank can only occur off the entry path. The selected processor
preserves the loaded store and can step until RET or an out-of-range JMP,
including possible terminal faults. The largest entry rank is 55. The same
sequential execution limits apply.

Of these 80 ranges, 26 lacked a first-transfer bound, 51 had a conditional
graph bound and three had a prefix bound. The counts overlap. A separate
traversal of LLVM disassembly found 125 internal jumps reachable from the
entry across 77 ranges, including backward jumps in 22 ranges. The other
three contain internal jumps only outside the entry path. This traversal
counts graph paths without testing flag feasibility.

### Store range execution

Every range with a [scalar store footprint](../solver/Solver/EndToEnd/LinkedWrites.lean)
also has a [`LinkedWrites.Bounded`](../solver/Solver/EndToEnd/LinkedWrites.lean)
theorem, **414** on the minimal image. The longest has 66 instructions. From a
live entry and for each `k` up to the recorded count, the selected processor
has exactly one execution of `k` steps. It preserves bytes outside the spans of
those `k` instructions and, below the count, stops on the `k`-th recorded
boundary. Fetch reads the loaded ELF bytes. The count ends at the first RET or
unconditional direct JMP. Execution after that transfer, terminal faults,
interference and the other processors remain open.

The shared decoder also reads the byte and one-bit or `CL` shift and rotate
forms, byte `INC`/`DEC`, `POPCNT`, `TZCNT`, `LZCNT` and the `66`
operand-size prefix into this fragment. On the same image the first-transfer
check now accepts **3,142** ranges, 89 more than the sweep above: 37 use the
operand-size prefix, 32 a bit count, 20 a byte shift or rotate and 6 a byte
increment or decrement (a range may use more than one). All 3,142 first-transfer
receipts passed the Lean kernel check and axiom audit. Memory destinations
remain rejected. The other linked rows were not swept again and keep their
recorded counts.

### Writes from direct call continuations

Of 48,056 distinct direct CALL addresses proposed by GNU objdump on the
minimal linked `vmlinux` (SHA-256
`b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b`),
**1,300** closed across 1,175 enclosing function ranges. The continuations
contain 2,371 writes. They end at RET in 603 cases and direct JMP in 697,
with at most 71 instructions from resumption through the transfer. Counts
are by call site, including sites inside functions whose entry paths remain
open. Aliases count once. An independent LLVM disassembly gives the same
bytes for every call and continuation instruction of the closed sites.

[Continuation.replay](../solver/Solver/EndToEnd/LinkedWrites.lean) checks
the enclosing ELF symbol and fetches the call and continuation from the same
executable mapping. A live CALL saves exactly the start address of the
checked continuation. From any live state at that address, the selected
processor has one execution for each prefix length up to the transfer.
Bytes outside the dynamic footprint of each prefix keep their values at
resumption. Instruction fetch uses immutable text and data accesses use the
sequential virtual store. The result does not establish that the call is
reachable, that its callee returns or preserves any state, or that the final
transfer succeeds.

The sweep found 163 sites outside sized functions, 33,805 without a
straight path to a supported exit inside the symbol and 1,042 without a
matching executable mapping or symbol binding. Of the 13,046 remaining
proposals, 11,746 lacked an accepted plan with at least one write.
The default linked sweep includes `continuation_writes`. To replay only this
property in a fresh output directory, run

```sh
.lake/build/bin/klean-solve linked "$BUILD/vmlinux" --continuation-writes --work-dir "$WORK/resumed"
```

The SHA-256 of `continuation-writes.jsonl` is
`48497422692c203f050d269c923ab37d17214b235377527b1872c6af83408ab8`.

### Write exclusion through external conditional transfers

On the same minimal image, 249 distinct source ranges contain a proposed
external Jcc. The `conditional_write_exclusion` sweep closed **107 additional
ranges** from symbol entry through RET, direct JMP or a taken external Jcc.
Their 884 instructions include 16 short and 113 near external branches.
The ranges in `conditional-write-exclusion.jsonl` share no entry addresses
with the 3,053 first-transfer receipts above.

[`LinkedExit.exclusion`](../solver/Solver/EndToEnd/LinkedRange.lean) checks
the full function extent and bytes against an executable ELF mapping.
The [graph](../solver/Solver/Certificate/LinkedGraph.lean) requires a decoded
boundary for fall-through and every in-range target. It checks that the
taken target is canonical and uses the retired RIP to decide whether the
branch left the symbol. Every live state can step and every step preserves
memory. This does not establish termination, branch reachability or any
behavior after the transfer. The separate edge check below starts at the
branch and requires a destination fetch.

### External conditional destinations

The minimal image has **544** proposed external conditional edges.
Lean verified **461** from 171 source ranges to 358 distinct entries.
Short branches account for 25 positive and 3 negative displacements.
Near branches account for 322 positive and 111 negative displacements.
The other 83 edges lack a checked partition of the entire source function.

The `conditional_targets` report counts each pair of branch and destination
addresses once. Aliases with the same address and extent share a receipt. The
ledger `conditional-targets.jsonl` records the source and target names,
instruction bytes, displacement, theorem and index within its batch.
Different extents proposed for the same destination remain open.

[`LinkedExit`](../solver/Solver/EndToEnd/LinkedRange.lean) checks both
function symbols and the complete source partition against one ELF64 file.
Each proposed Jcc must occur at a decoded boundary. For a live CPU at that
boundary with the condition true, the byte machine and lifted graph take
the same step. RIP advances by the instruction length plus the sign-extended
rel8 or rel32 displacement. Its canonical result must equal the proposed
entry outside the source extent. The first instruction there must decode
in full within the destination symbol and the file-backed part of an
executable load segment. Its bytes are fetched from the resulting state.

The property stops before executing the destination. It gives no credit
for source write exclusion, reachability of the branch, address translation
or destination behavior.

### Linked scalar store footprints

The same executable yielded **414** straight-line ranges with scalar or
stack writes through the first RET or direct JMP, 316 ending in RET and 98 in
a direct JMP. Of these, 381 cover the whole symbol and 33 stop before it ends.
A shorter receipt records the symbol size as `extent`, and its theorem says
nothing about the bytes after the transfer.

The 3,177 instructions include 1,012 stores (57 byte, 30 word, 216 doubleword
and 709 quadword). There are 219 ranges with multiple stores. PUSH reads
its operand before decrementing the stack pointer and writes at the new
address. A register POP reads the current store without writing memory.
Arithmetic and logic updates read the destination from the current store.
ADC and SBB use the incoming carry, and SETcc writes one byte. CMP and TEST
contribute no writes. Memory-destination POP and LOCK-prefixed updates
remain outside this check.

[LinkedWrites.replay](../solver/Solver/EndToEnd/LinkedWrites.lean) checks
the symbol size, executable mapping and every checked byte against the ELF
literal. The shared decoder must lift the entire partition to the proposed
instruction chain. From a live CPU at entry, the proof constructs a trace
through the terminal instruction on the byte machine. The step contract
gives each store's address, width and value from the state at that step.
All bytes outside the accumulated spans retain their initial values.
Overlapping writes count separately, even when the stored value is unchanged.

Instruction fetch uses the immutable load image at link addresses. Data
and return-stack operands use the CPU's total virtual store. The property
does not establish permissions, text and data coherence, stack balance,
successful return, destination behavior, boot reachability or source equivalence.

### Linked entry stack allocation

The `--saves` replay found 1,965 entry prefixes with optional ENDBR64,
one or more non-RSP register pushes and an immediate positive subtraction
from RSP. Of these, 112 lacked a file-backed executable load window.
The other **1,853** entries cover **9,323** saved words. They include
1,623 short and 230 long immediate encodings. These entries overlap other
properties and do not increase the counts through a transfer.

[LinkedAllocation.batch](../solver/Solver/EndToEnd/LinkedWrites.lean)
checks the exact ELF64 function extent, loaded prefix bytes and decoded
instructions. From a live entry CPU, the sequential machine executes the
prefix to a live endpoint. With `n` pushes and reservation `a`, RSP falls
by `8*n + a` modulo 2^64. The last pushed value is readable at final RSP
plus `a`, with earlier entry values at successive eight-byte offsets.
All bytes outside those slots retain their entry values, including the
reserved space. The step contract permits at most a quadword push below
the current RSP. Instruction fetch uses immutable physical text and the
stack uses local ISA memory. The proof ends immediately after SUB and
does not establish stack mapping, interference safety or a return.

`allocated.jsonl` records register order, written and reserved byte counts
and the theorem in `Allocated.lean`. Its SHA-256 is
`c0a06423218606410c1f1906d7c9b2fe5cf73d07edcaaa2f1460bee0d5c1a524`.

### Selected CPU write exclusion under interference

The [interleaved replay](../solver/Solver/EndToEnd/LinkedInterleave.lean)
checks **2,842** ranges on the same executable. The earlier straight-line
result applies to 2,206 of them. The new graph proof also covers 636
conditional ranges, including 204 with backward or self edges. These are the
sequential row's ranges except the 101 prefixes, which have no receipt bound
to the whole symbol. Each counts once per property.

Lean checks the complete ELF literal, executable symbol extent and virtual
load map, then starts execution in the loaded store. All 21,204 instruction
spans (74,110 bytes) were also checked against LLVM disassembly. For every
finite interleaving, the graph reproduces the trace and final state.
Until the first RET or direct JMP the selected CPU can take another step.
Each selected step preserves memory, including the terminal step.

Outside steps may write data and change flags and registers. They must
preserve RIP, control, liveness and every graph instruction window, and
keep shared memory coherent with the ISA store. A back edge can revisit
earlier bytes. `LinkedGraph.keeps_poke` proves that a byte store outside
all windows is permitted. The result closes this restricted property only.
It leaves actual handler
behavior, runtime patching, address translation and boot reachability open.

For straight-line ranges, `LinkedBlock.Mixed` also records whether each
transition belongs to the selected CPU, since both kinds carry the same
label. `LinkedBlock.SelectedBounded` bounds the selected steps by the
instruction count of the recorded partition for any number of outside steps.
Below that count the selected CPU can still step; at that count it cannot.
Lean checked **2,356** such bounds on the same executable, up to 219
instructions, including 101 prefixes that end before their symbol does.
Conditional graphs have no such bound. The theorem does not say that the
selected CPU is ever scheduled and bounds neither outside steps nor elapsed
time.

### Linked preemption counter preservation

The [counter replay](../solver/flow/linked_resource.py) closed **982** distinct
ranges in the minimal executable, covering 3,900 instruction spans and
13,223 bytes. Two ranges contain conditional branches. The replay selects
unambiguous names shared by the ELF inventory and the
[counter pack](../tests/resource/preempt.toml) analysis of the 16,979 emitted
functions. Each candidate has a single
returning resource block, no actions or assumed callees, and zero entry
requirement, peak and net change. Aliases count once. These results use a
different property and unit from the source Flow row.

Lean checks the complete function symbol and executable load window again.
The [binding proof](../solver/Solver/EndToEnd/PreemptionClosure.lean)
projects each selected instruction onto the checked resource stack.
Intermediate steps leave it unchanged and RET pops it. Every 32-bit word
in the entry store is covered, including a counter at any fixed per-CPU
address. The [Iris proof](../solver/Solver/Iris/Adequacy.lean) derives
valid ownership for every split of that word and restores the caller's
share and the original word on return. After interference the guarantee
restarts from the current word. Other CPUs may have changed it.

The proof covers sequential execution at link addresses. It provides no
termination or compiler correspondence guarantee. Functions with counter
updates, calls or tail jumps receive no credit here. The replay proof
SHA-256 is `c54a93eae95079d92eb15e475ac8aa5e481eba06e212d81df5f134e75f2f3f79`.

To reproduce with the sweep's emitted IR and the linked replay's proposals,
run the following after building the libraries.

```sh
python3 solver/flow/linked_resource.py "$BUILD/vmlinux" \
  --ir "$WORK/sweep/ir" --pack tests/resource/preempt.toml --resource pinned \
  --ledger "$WORK/binary/interleaved.jsonl" --work "$WORK/counter"
```

### Linked scalar port exchanges

The same image has 337 distinct scalar IN or OUT addresses proposed by
GNU objdump. Lean checked 319 executable windows, covering 88 inputs
and 231 outputs. Of these, 202 use DX and 117 use an immediate port.
The other 18 lie in a writable PT_LOAD without execute permission.
They remain open pending evidence of the runtime mapping.

[LinkedPort.replay](../solver/Solver/Certificate/LinkedPort.lean) checks
the literal bytes at each address and their encoding. Its loader theorem
applies to every matching ELF projection with relocations disjoint from
executable text. Starting with a live kernel CPU at that address, a
retirement is possible exactly when the selected register bank accepts
the request through `Bus.issue`. The proof covers the visible event,
accumulator update, instruction pointer, flags, memory preservation and
validity of the bank and posted queue. It quantifies over register banks.
A blocked request cannot retire. The result gives no device progress,
physical output, fault handling, boot reachability or source binding
guarantee. External device conformance remains a `deviceSpec` obligation.

### Polled byte output

The minimal image has 111 distinct byte OUT via DX addresses, all already
counted in the scalar row. In the same executable segment Lean found
34 byte IN via DX addresses and 24 TEST AL / backward JE pairs. Two pairs
use the ready mask from the [serial regression](../tests/boot/serial_trace.lean).
The receipt quantifies over all choices from these sets. It counts each
output address once, regardless of the number of possible combinations.

The polling driver supplies the entry PCs, port arguments and payload.
For a live supervisor CPU with an empty posted queue, the checked
instructions sample the status port, branch on the masked AL byte and
write one byte on fall-through. Every finite sample sequence has a run.
Every run emits exactly the payload prefix selected by the number of ready
samples. Enough ready samples give the entire payload. The observation
ends at the synchronous bus. This does not establish a path between
fragments in the original program, timeout behavior, device progress,
physical delivery or additional whole-function or inline assembly coverage.

### Linked data slots and target execution

The [pointer sweep](../solver/isa/pointers.py) scans every eight-byte aligned
word in allocated, non-executable PROGBITS sections of the same fixed-address
ELF. It proposes each distinct slot whose little-endian value matches a
sized function entry. This finds 4,193 slots. Of these, 247 lack an
executable file-backed destination window and two lack ENDBR64.

For **3,944 slots at 2,953 distinct targets**, Lean checks the load map and
bytes against a literal of the entire file. The [file reader](../solver/Solver/Certificate/LoadMap.lean)
supplies a tree of numeric literals. Lean reduces individual reads through
[Artifact](../solver/Solver/Binary/Artifact.lean) and checks the shared
virtual-address loader. The slot load selects RIP in the same
store that serves data, instruction fetch and stack reads. The first step
must advance RIP by four and preserve the rest of the CPU and memory.
A frame proof keeps the slot value fixed in every reachable state.

For **1,093 of those slots at 783 targets**, Lean checks a defined function
symbol, its executable section, entry address and exact extent in the file.
Lean selects the execution proof from the bytes and partition. The
straight-line checker proves completion for 597 slots ending in a near
return and 393 ending in a direct jump. The graph checker covers 103
slots at 71 conditional targets. Every finite execution preserves memory
and the slot value and has a matching path in the lifted graph. Every
reachable running state can step. Twenty slots lead to graphs with a
backward or self edge. These proofs leave termination open.

Across both paths, 960 slots lead to work beyond ENDBR64 and the transfer.
The remaining 2,851 landing proofs give no credit for body execution.
The 783 targets overlap the linked range inventory. The slot counts use
the decoder at `169aee8`.

For **1,099 slots at 784 targets**, Lean also checks a fair exit under
interference. These are the slots whose graph is accepted and has only
forward edges. Between selected instructions, other agents may change data,
including the slot, and registers, while preserving RIP, liveness and every
instruction window. The slot must name the destination when the transfer reads
it, not afterwards. Every run that is weakly fair to the selected CPU takes the
transfer leaving the range, and such a run exists. The claim does not say where
a return goes. This measurement used the current decoder, which closes write
exclusion for 1,121 slots on the same image.

Candidate enumeration and alias names are external. A matching word may be data
that no caller uses. The proof starts at the selected entry and covers
sequential execution at link-time addresses. It establishes neither the
dispatching call site nor runtime relocation, patching, hardware branch
tracking, successful return or boot reachability.

### Instruction fetch from physical memory

The 1,833 translated ranges in the table record the earlier measurement
of fetch and write exclusion. The stronger prefix row supersedes that
measurement on the same executable.

The [translated replay](../solver/Solver/EndToEnd/TranslatedBlock.lean)
closed all **2,206** straight-line ranges spanning a full symbol, covering
8,542 instruction spans and 32,370 bytes. Every range has distinct physical
and virtual addresses. Three cross a 4 KiB boundary. At the time of that
run it excluded 636 conditional graphs, 101 prefixes that end before the
symbol does, and 13,492 ranges without a flat proof.
The SHA-256 of `translated.jsonl` is
`4c01f598f91cc73fa94fa01740f8d4f79484e016229fcd8a0ec6bc93387b888c`.

Lean embeds the ELF file once as a balanced tree of natural number literals
and checks the virtual and physical load maps. For each range it checks a function
symbol in an allocated executable section, the exact extent, and the common
file offset of the executable windows in both load maps.
The disassembler supplies only proposed instruction boundaries.
The external SHA-256 identifies the input file. Symbol names are labels.

Each receipt constructs a byte-granular page table for that range and an
empty TLB. It also covers every fixed page table and initial TLB whose
effective translations reach the same physical bytes. Fetches use cached
hits first, walk on misses and retain fills across instructions. A stale
hit can change the fetched bytes. The contract excludes failed fetches,
decode failures and writes through the terminal instruction. A forward
simulation gives the same final ISA state as the lifted sequence. Admissible
physical relocation writes outside the window preserve this result.

Data and stack operands still use the total virtual ISA store. The result
does not establish the boot-time page tables, execute permissions, data
translation, successful return, concurrent safety or source correspondence.

### Translated execution prefixes

The same **2,206** ranges closed for prefix progress and TLB contents.
The longest has 21 instructions. Of these ranges, 1,851 contain work
before the final transfer beyond an optional ENDBR64.

Each straight-line [translated receipt](../solver/Solver/EndToEnd/TranslatedBlock.lean)
proves `Prefixes` for **every** finite path from entry. After `k` steps the
remaining instructions are the checked partition with its first `k` spans
removed. The invocation can step exactly while `k` is less than the span
count. This includes the last RET or direct JMP even if it faults.

The selected CPU's byte-granular TLB maps each byte of those first `k`
spans to its corresponding physical load address. Every other entry keeps
its initial value, including entries for instructions yet to execute.
A warm hit can override a page-table walk. The initial effective translations
must cover the window, and the proof also constructs a cold start. Disjoint
admissible relocation writes preserve the result.

These ranges overlap the flat and translated write-exclusion counts.
The prefix result excludes conditional graphs, interference, data translation
and execution at the transfer destination.

### Interrupt admission across a linked flag update

The [sweep](../solver/isa/shadow.py) found 301 CLI and 375 STI addresses
in this image. Lean closed 277 CLI and 339 STI windows. Each window
includes the next instruction. Of the 60 open proposals, 39 lacked a
single executable file-backed segment, 20 needed other successor
semantics, including locked operations, and one is followed by HLT and
has the separate receipt below.

GNU objdump proposes boundaries. The kernel checks the full ELF literal
with `Binary.Artifact`, checks the executable mapping and both fetches,
and lifts the successor with `Binary.BlockLift`. LLVM disassembly agreed
on both instructions for every receipt. Each theorem starts a live CPU
in kernel mode at the proposed address with an empty local service stack.

CLI blocks maskable delivery. STI creates a one-instruction shadow only
when IF was clear. If IF was already set, the controller may immediately
deliver a selected request. During a blocked interval, every finite
interleaving of controller steps and memory events preserving the next
instruction leaves that CPU unchanged. Requests can still arrive. A
pending request routed only to that CPU stays pending. After the next
ordinary ISA step, the admission test again uses IF, routing, masks and
priority without a shadow.

This property uses link-time addresses and local ISA data. It does not
establish instruction reachability from boot, data coherence, successful
retirement on hardware, fault handling, runtime text patching, eventual
delivery or software preemption balance. It gives no source-site credit.

### Wake-up across linked STI and HLT

The same sweep lists adjacent `fb f4` bytes separately. Its one pair is at
`0xffffffff81300be4`. The kernel checks both bytes against the load map.
Each theorem starts a running CPU in kernel mode with IF clear and an empty
local service stack, and assumes that the raised request wins arbitration.
There is a run which issues STI, raises the request, issues HLT, sleeps and
delivers the request, saving the address after HLT. After STI, every finite
sequence of controller steps leaves that CPU unchanged and keeps a pending
request routed only to it. This sequence does not include memory events.
The receipt covers no handler, eventual delivery, reachability from boot,
NMI or virtualization.

### Defined branch and switch selectors

[Dispatch.verified](../solver/Solver/Flow/Dispatch.lean) proves that
whenever the selected CPU reaches a conditional branch or switch with
no instructions left in the block, the selector evaluates to a word.
The theorem starts at `Effect.enter` with one word per parameter. It covers
every reachable state of `Hardware.machine` for arbitrary platform, device,
address binding and CPU, including other CPU steps and raw hardware steps.

Of 16,979 extracted functions, 11,896 contain at least one conditional
branch or switch. The 1,973 certified functions span 414 translation units,
9,744 blocks, 4,045 conditional branches and 190 switches. In 460 functions
the proof needs register facts on entry to a non-entry block. Counts
refer to syntax in the certified bodies, without assuming every block runs.

The [search](../usecases/linux/scripts/dispatch.py) propagates register
requirements backwards to a fixed point. Lean checks parameter bindings,
each instruction and every outgoing edge, including back edges, against
the emitted function. An overwrite drops the old fact unless the new
value is proved concrete. The sweep skips bodies with inline assembly,
unsupported transfers or unresolved aggregate offsets. It gives no credit for
branches whose selectors depend on an intrinsic without a scalar evaluator. Selectors that depend on a callee's result are conditional
on [the call-result contract](#selectors-over-callee-results).

`View.frameLift_sound` lifts the register invariant to the selected CPU.
For 1,676 functions, `AllAssumptionsHold` retains a `softwareContract` requiring
`ContractSatisfied` for defined load results. On a reachable step that
resumes execution after a named load, the destination register must hold
a word. This covers both private and shared loads. The other 297 functions
have an empty residual list in that search. `Verified.discharge` consumes the exact
selector contract for the same machine, entry and CPU while retaining
the load premise when needed and the caller's remaining obligations.

Closure here concerns only selector definedness on the emitted SSA.
The proof allows earlier faults and does not establish termination,
correct lowering of the source, or correspondence to linked instruction
bytes. **Zero functions are closed for this property on the linked kernel.**
Function counts for different properties can overlap.

| Selector definedness by scope | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| mm | 1,680 | 194 | 194 | 30 |
| fs | 2,224 | 231 | 231 | 33 |
| ipc | 0 | 0 | 0 | 0 |
| kernel/locking | 138 | 14 | 14 | 1 |
| kernel/sched | 672 | 88 | 88 | 9 |
| drivers | 2,386 | 361 | 361 | 44 |
| net | 0 | 0 | 0 | 0 |
| crypto | 0 | 0 | 0 | 0 |
| kernel/bpf | 2,544 | 280 | 280 | 72 |
| Other | 7,335 | 805 | 805 | 108 |
| Total (earlier search) | 16,979 | 1,973 | 1,973 | 297 |

#### Casts, addresses, allocations and shifts

The selector search follows `ptrtoint` and `inttoptr` over integral 64-bit
pointers, which the extractor emits as integer casts. It also follows `gep`,
`alloca` and shifts by a literal below the width without an `exact`, `nsw`
or `nuw` flag. A `gep` needs a word for its base and every index.

A replay over the emitted functions of the minimal build had the kernel accept
all 1,973 proposals, 243 more than the 1,730 of the previous search, with
29 more closed. The replay skipped the inventory identity check of the full
sweep. The tables here use its counts. The consolidated count at the
top of this file is **2,813** certified / **400** closed, from the
later replay in
[Selector load dependencies and guarded store payloads](#selector-load-dependencies-and-guarded-store-payloads);
the 1,973 / 297 figures above describe the earlier search.

#### Scalar intrinsics

`Dispatch.scalarResult` tracks a direct scalar intrinsic when its arguments
are known words and `ScalarOp.preservesWords` holds. On successful evaluation
the destination contains a word. This covers population counts, bit and byte
reversals, funnel shifts, integer minima and maxima, and saturating arithmetic.
The rule excludes `abs`, `ctlz` and `cttz`, which can produce poison.

A separate Linux 7.4 `minimal-boot` replay with Clang 19.1.7 used 773 IR
files and 16,979 functions. With the inventory checks enabled, Lean accepted
all 1,973 previous certificates and 16 more. The closed count rose from
297 to 298. The other 15 additions still require defined load results.

This replay used a different configuration from the reference build, so the
tables retain their earlier counts. Its configuration SHA-256 was
`c474203f1453ca8ce1ccafae3e72f66052110172be3afcf7b6576a77b3ae17bb`
and its IR map SHA-256 was
`7d699d2d96db3d3b1030eab7fcaf980ed0469a04e9836130bd973604e70c7f65`.

#### Functions that make calls

The hardware machine has no response for an external call.
[Dispatch.verifiedReturning](../solver/Solver/Flow/Dispatch.lean) proves
the same property with a return step for every direct or indirect external call.
The callee may leave shared state arbitrary and return any value. It cannot
rebind its caller's SSA registers. A call that returns more than once, as
`setjmp` does, is outside this model, so the sweep skips every function with
calls in a module that mentions `returns_twice`. No module in this build does.

The sweep submits functions with calls against this theorem and the others
against `Dispatch.verified`. Of the certified functions, 423 make no calls
and 76 of those are closed. The other 1,550 make calls and 221 are closed.
`dispatch.returning` in the summary reports the second group and each receipt
records its machine in `returning`. Functions with inline assembly are not
proposed. Checked arithmetic is an instruction rather than a call here.

To check the proposals from the emitted function to the kernel, run
`python3 tests/extractor/test_dispatch_sweep.py` after `lake build`.

#### Selectors through phis

A certificate lists, per block, the phi results it relies on. Every edge into
the block, back edges included, must give each of them a definite input, and
the entry block may list none.
[Dispatch.verifiedJoins](../solver/Solver/Flow/Dispatch.lean) and its
returning and call-result forms carry this through execution. An `unreachable`
terminator has no selector, so its block is admitted. Reaching it is outside
this property.

A replay over the emitted functions of the minimal build had the kernel accept
4,159 selector proposals with no failed batch, up from 3,569. The closed count
rose from 298 to 332. As below, this replay skipped the inventory identity
check, so the tables here keep their earlier counts.

#### Selectors over callee results

[Dispatch.verifiedDefinedCalls](../solver/Solver/Flow/Dispatch.lean)
covers selectors computed from the result of a direct or indirect call to a
function that is not an LLVM intrinsic. The returning machine accepts any
register state on return, so no contract over it can promise a word. The
theorem instead takes any machine whose steps refine the returning machine and
asks for `ContractSatisfied` on two guarantees: a return into a named result
leaves a word there, and, where needed, loads do too. `answering_answers` and
`answering_returns` show that the call premise holds on the restricted machine
and that a pending call can still return there. Every such certificate is
conditional. It does not show that any callee in this build meets the premise.

A replay over the emitted functions of the minimal build had the kernel accept
3,569 selector proposals with no failed batch. Of these, 1,580 rest on the
call premise, 813 of them also on the load premise. The closed count is 298.
The replay skipped the inventory identity check of the full sweep, so the
tables here keep their earlier counts.
### Write exclusion through direct callees

[CallGraph.ReadOnly.verified](../solver/Solver/CallGraph/ReadOnly.lean)
enters each callee body, saves the caller continuation and shows that no
step of the selected CPU writes RAM or MMIO. The whole-build search binds
a direct call to a non-weak definition in the same unit, or else to the
one strong definition among the objects in `vmlinux.a`. It keeps the
functions whose whole call tree stores nothing. Indirect calls, inline
assembly, LLVM intrinsics without a scalar evaluator and unbound symbols
exclude a function from this count.

[CallGraph.ReadOnly.verifiedTemplates](../solver/Solver/CallGraph/AsmReadOnly.lean)
also admits blank templates and the read templates of
[Isa.ReadTemplate](../solver/Solver/Isa/ReadTemplate.lean) anywhere in the
tree. It keeps a `binaryBinding` premise: while such a statement is pending,
the implementation takes a hardware interleaving step or returns from it. A
blank template executes no instruction and a read template executes one of
its encodings. On `3a2c62e9` with the same IR snapshot, 49 further functions
with direct calls are `ConditionallyMachineVerified` under that premise. None
is counted as `ClosedForProperty`. Their receipts are in
`read-only-callees-templates.jsonl`.

On `beeee83a` with the IR snapshot below, 241 functions with direct calls
are closed, 180 of them through a callee in another unit. The 1,545
functions of the write exclusion row make no such call, so the two rows
are disjoint. Symbol binding, like extraction, is an input to the theorem.
The claim does not cover other CPUs, devices or runtime text patching.

To repeat the count, extract with `klean-extract llvm --pack
tests/extractor/preempt.toml --work-dir W/ir --json W/extract.json` and run
`python3 usecases/linux/scripts/callees.py --build-dir B --work-dir W
--inventory W/extract.json --lock W/lock`.

### Step bounds through direct callees

[CallGraph.Budget.verified](../solver/Solver/CallGraph/Budget.lean)
bounds the steps of the selected CPU from function entry, including every
step of every callee, the call and the pop. The bound holds on unfinished
executions and under interference from other CPUs and devices. It does not
say that the function returns. Symbol binding follows the write exclusion
search above. The search keeps a function only if its whole call tree has
no call cycle, no CFG cycle, no indirect call, no inline assembly, no
unbound symbol and no LLVM intrinsic without a scalar evaluator. Callees
may store.

On `23835f86` with the minimal build IR, 201 functions with direct calls
are closed, 157 of them through a callee in another unit. The median bound
is 32 steps, the largest 156, and the largest tree has 7 callees. The step
bound row counts functions without returning calls, so the two rows are
disjoint. A function here can also occur in the
[returning call](#write-exclusion-and-access-order-across-returning-calls)
count, which bounds only its own steps.

To repeat the count, extract as above and run
`python3 usecases/linux/scripts/callees.py --step-bounds --build-dir B
--work-dir W --inventory W/extract.json --lock W/lock`.

### Pointer casts and checked arithmetic

The write exclusion and step bound searches also accept `ptrtoint`,
`inttoptr`, checked arithmetic and the field reads of its result. Both
properties hold for every register value, so they do not depend on the
pointer provenance that an integer round trip loses. Defined stores does
not use this admission.

A replay over 16,979 emitted functions compared the searches before and
after this change. The kernel accepted every newly proposed certificate,
for 918 functions. The replay did not repeat the inventory identity check
of the full sweep, so the table above keeps its earlier measurement.

| Proposal | Before | After |
| --- | ---: | ---: |
| Write exclusion | 1,761 | 1,854 |
| Step bound | 2,034 | 2,143 |
| Step bound with returning calls | 6,257 | 7,040 |

The earlier column counts proposals made by the previous search on the same
input. Only the new certificates were checked in this replay.

### Step bounds for ranked loops

The whole-build SSA replay also submits call-free functions with loops to
`InductiveBound`, which the fixture replay in `solver/flow/forward.py`
already used. Only certificates Lean can check from their edge rows are
proposed; path enumeration is not. These functions have no acyclic rank,
so the row does not overlap the step bound row above.

| Proposal over 16,979 emitted functions | Accepted by the kernel |
| --- | ---: |
| Step bound for functions with ranked loops | 96 |

All 96 use linear ranking. A bound can be as large as the counter's word
range and says nothing about successful return. Loops in functions that
make calls are excluded. The replay did not repeat the inventory identity
check of the full sweep, so the table above keeps its earlier measurement.
This 96 is superseded as a headline by the consolidated inductive
loop-bound counts at `66962af2` (PR #1762): 1,408 / 5,011
comparable combined and 2,347 expanded; see the Inductive SSA loop bounds
section above.
A later nested-loop replay in
[`tests/summary/README.md`](../tests/summary/README.md) raises the
Linux internal-body count to 107 and records 287 separate caller-only
proofs for functions that make direct calls; the 96 above is the
pre-nested internal count of this replay.

### Step bounds through `asm goto`

`StepBound.VerifiedBranching` adds to the returning-call machine a step from
an output-free inline-assembly `callbr` to any of its listed labels, with
arbitrary memory. Each branch and each call return counts once; callee and
assembly instructions do not. `Term.callbr` now carries every indirect label.

| Proposal over 16,979 emitted functions | Accepted by the kernel |
| --- | ---: |
| Step bound for functions with `asm goto` | 58 |

The emitted functions with an output-free `asm goto` include others that have
further assembly statements or loops; this search does not submit them. The
replay did not repeat the inventory identity check of the full sweep, so the
table above keeps its earlier measurement.

### Step bounds for ranked loops in functions that make calls

The same edge rows are checked on the returning-call machine
(`LoopBound.VerifiedReturning`). A return from a call counts as one step of
the caller and may leave any value in the result register, so a counter that
depends on a call result stays unranked. Callee steps are excluded, and
neither termination of a callee nor a return from it is claimed. The table
below excludes functions with an assembly template that is not blank, which
are [counted separately](#ranked-loops-with-inline-assembly).

| Proposal over 16,979 emitted functions | Accepted by the kernel |
| --- | ---: |
| Step bound for functions with ranked loops and calls | 318 |

These functions make external calls, and the rows above for ranked loops and
for returning calls do not include them. The replay did not repeat the
inventory identity check of the full sweep.

### Write exclusion across read-only inline assembly

[ReadOnly.verifiedTemplates](../solver/Solver/EndToEnd/AsmReadOnly.lean)
extends the returning-call exclusion to three template shapes: a `mov` from
`%fs` or `%gs` memory, the bit-counting instructions between substituted
operands, and `pause`.
[ReadTemplate.frame](../solver/Solver/Isa/ReadTemplate.lean) proves that every
encoding of these shapes preserves x86 memory. That each template return in an
implementation executes one of those encodings is the residual
`binaryBinding` premise. These certificates therefore count as conditionally
machine verified and not as closed.

A replay over 16,979 emitted functions proposed 397 functions, and the kernel
accepted all of them. The replay did not repeat the inventory identity check
of the full sweep. The returning-call search rejects every one of these
functions, so the counts do not overlap. The sweep reports them as
`read_only.read_templates`. Templates that store, lock a read-modify-write,
access a port or hold more than one instruction remain rejected.

### Step bounds across straight-line inline assembly

[StepBound.verifiedTemplates](../solver/Solver/EndToEnd/StepBound.lean)
bounds the own steps of a function on the returning-call machine, counting
each assembly statement once, when every template passes
[StraightTemplate.straight](../solver/Solver/Isa/StraightTemplate.lean).
That check admits only listed mnemonics, optionally after `lock`, and so
rejects jumps, calls, returns, `rep`, labels and assembler directives. It also
rejects a trailing `lock`, quotes, block comments and unread escapes. The
result is a text check paired with a bound on the abstract SSA machine. No
theorem relates it to the linked image: that each statement executes just those
instructions is the residual `binaryBinding` premise, so none of these
certificates is closed. Callee steps are excluded.

A replay over 16,979 emitted functions proposed 1,788 functions with
assembly, and the kernel accepted all of them. The sweep reports them as
`step_bounds.straight_templates`. The replay did not repeat the inventory
identity check of the full sweep.

### Write exclusion and access order across returning calls

[ReadOnly.verifiedReturning](../solver/Solver/Flow/ReadOnly.lean) and
[AccessOrder.verifiedReturning](../solver/Solver/Flow/AccessOrder.lean)
cover functions that make calls, on the same returning-call machine. Both
claims concern the steps of this invocation only: a callee may read and
write anything. Inline assembly and `llvm.*` intrinsics without a scalar
evaluator are effects of the caller, so these two searches do not propose
functions containing them, apart from the blank templates below. The sweep
reports these rows as `returning_calls`, apart from the call-free rows, and
skips modules that mention `returns_twice`.

A blank assembly template is the exception: it executes no instruction, so
the search proposes functions whose only assembly is such a barrier. Over the
emitted functions of the minimal build this adds 28 write exclusion and 61
access order certificates, all accepted by the kernel. This replay also skipped
the inventory identity check.

A replay over the emitted functions of the minimal build had the kernel
accept 4,315 write exclusion and 484 access order certificates. No batch
failed. The replay skipped the inventory identity check of the full sweep,
so these counts are not part of the tables above.

### Step bounds across inline assembly

[StepBound.verifiedReturning](../solver/Solver/Flow/StepBound.lean)
applies to any call without a scalar evaluator, so the step bound search also
submits functions that contain inline assembly. A statement counts once. The
bound claims nothing about the instructions inside it, including whether they
finish, and `callbr` stays excluded. No other claim of this search changes.

A replay over the 16,979 emitted functions of the minimal build had the kernel
accept **2,742** additional step bounds with no residual premise, and reject
none. In 197 of them every assembly statement is a blank barrier. The replay
skipped the inventory identity check of the full sweep, so these are not part
of the tables above. The sweep reports them within the returning-call row and
again as `step_bounds.returning_calls.inline_assembly`.

### Ranked loops with inline assembly

The two rules above compose. A ranked loop may contain assembly statements,
each counting once on the returning-call machine, with or without other calls.
A counter that depends on a statement's output stays unranked, and `callbr`
stays excluded.

A replay over the emitted functions of the minimal build had the kernel accept
**98** further step bounds in functions with a non-blank template, and reject
none. These functions appear in neither table above. The replay skipped the
inventory identity check. The sweep reports them within the returning-loop row
and again as `step_bounds.returning_loops.nonblank_assembly`. The wider
`inline_assembly` subset of that row also counts functions whose statements are
all blank barriers, 5 more in the same replay.

The returning-call search also reads either field of a two-word call result,
whose value the machine leaves arbitrary. A field read of any other aggregate,
including one that reaches it through a phi or select, is replayed as an
unmodelled member, whose value is likewise arbitrary.
Replayed over the emitted functions of the minimal build, this adds **63** step
bound, **10** write exclusion and **11** access order certificates, all
accepted by the kernel. These too are outside the tables above.

### Functions that access their own stack slots

[PrivateSlot](../solver/Solver/EndToEnd/PrivateSlot.lean) runs integer
accesses and lifetime markers on a non-escaping `alloca` slot on the frame's
own memory. Its machines differ from `Hardware.machine`, so the sweep reports
these rows apart, as `private_slots` and `private_slots_returning`, and only
for functions that no ordinary search proposes for the same property.

A replay over 16,979 emitted functions had the kernel accept every proposal.
It did not repeat the inventory identity check of the full sweep.

| Property | Without external calls | Across returning calls |
| --- | ---: | ---: |
| Write exclusion outside the slots | 3 | 3 |
| Access order outside the slots | 9 | 4 |

The yield is small because few slots stay private: of 4,834 slots, 305 are
used only as the address of an integer access or lifetime marker, and most of
the others are passed to a call. The certificates do not show that a lowered
binary keeps a slot apart from shared memory.

### Write, progress and order contracts for emitted SSA

For these four properties the sweep checks every source unit, symbol
and canonical function hash against the extraction inventory.
It emits one SSA definition per candidate and audits a separate theorem for each applicable property. Functions with
unsupported instruction placeholders are excluded. Each receipt records
the definition digest, proof inputs and residual categories.

The [control projection](../solver/Solver/Flow/SSA.lean) distinguishes
a step of the selected LLVM CPU from interference, even when the event
labels coincide. `View.frameLift_sound` lifts each control invariant to
reachable states. Other CPUs and devices may run between steps.
`Verified.discharge` consumes only the matching `ContractSatisfied` proof
at the same entry, preserving the caller's remaining obligations.

- **Write exclusion** covers 1,545 functions in 348 units. Every selected
  step preserves physical memory and its metadata. MMIO reads can still
  change device state.
- **Step bounds** cover 1,847 functions in 377 units in the sweep
  recorded here. Lean checks a budget
  for each block against the emitted body length and every successor.
  The largest entry budget is 98. Erasing the counter preserves executions.
  The bound counts only steps by this invocation. It gives no scheduling,
  return or fault-freedom guarantee.
- **Defined stores** cover 414 stores in 167 functions in the sweep
  recorded here. A backwards
  register analysis proposes the invariant checked at every assignment.
  The CPU cannot request a shared poison store or add poison marks to RAM.
  For 99 functions, `AllAssumptionsHold` still requires the exact
  `softwareContract` for defined results of relevant loads. The other
  68 need no load premise in that sweep. Order or progress proofs cannot supply it.
  The consolidated count at the top of this file is **254** certified /
  **112** closed, from the later replay in
  [Selector load dependencies and guarded store payloads](#selector-load-dependencies-and-guarded-store-payloads).
- **Access order** covers 101 functions containing both loads and stores.
  Lean checks a set of block entries reachable after a store, including
  back edges. After a RAM or MMIO write, no later step by this invocation
  issues a RAM or MMIO read. Visibility and device drain remain open.

Closure here ends at the emitted SSA definition. The sweep does not
establish faithful lowering from the source or binding to linked bytes.

### Selector load dependencies and guarded store payloads

A separate Linux 7.4 minimal build replay used Clang 19.1.7 and checked
the same 16,979 function identities from 773 C units before and after
the change. The baseline search at `07f02929` already includes scalar
intrinsics and later extraction changes. The historical tables above
retain their original measurements.

| Register search | Certified before | Closed before | Certified after | Closed after |
| --- | ---: | ---: | ---: | ---: |
| Branch and switch selectors | 1,989 | 298 | 2,813 | 400 |
| Shared store payloads | 221 | 89 | 254 | 112 |
| Caller store payloads with external returns | — | — | 482 | 482 |

Every previous certificate was retained. The 102 additional closed selectors
are newly admitted functions, including 70 with assembly. The emitted SSA
treats assembly as a call that may return any value and change memory.
No fact is inferred about its result. This says nothing about execution
of the assembly itself.

`Dispatch.verifiedSlice` and `verifiedReturningSlice` check the
`required_loads` list in each conditional receipt. Removing a needed
binding fails replay. Across the 1,691 baseline conditional functions,
the load contract now covers 3,687 of 6,685 named loads. In the older
1,676-function cohort it covers 3,628 of 6,613 loads, reducing obligations
in 1,117 functions. Each still needs at least one load. The largest group
has 917 functions whose required loads all use GEP results as addresses.

Eight previously conditional store certificates closed and 15 newly
admitted ones closed. A load followed immediately by a comparison and a
branch on that comparison cannot carry poison into a successor. Poison
would fault at the branch. This proves a store property only. It does
not prove the branch selector itself defined. The separate returning-call
row allows arbitrary return values and memory changes and excludes callee
writes. Its coverage may overlap the reduced product below.

[LoadFrame](../solver/Solver/EndToEnd/LoadFrame.lean) connects both load
contracts to private and translated RAM bytes at the read. A defined
store covers a private subrange. A non-escaping slot supports exact
forwarding on the private-slot machine. On the ordinary hardware machine,
private placement needs evidence from the embedding. Initialized globals
and earlier RAM writes require preservation of the relevant physical
poison marks across interference. The sweep leaves these obligations
open wherever it lacks that evidence.

### Defined store payloads across returning calls

The [reduced product](../solver/Solver/Llvm/ReducedProduct.lean) checks
store operands at every reachable instruction using predecessor-specific
register bounds, including phi snapshots and widened loop invariants.
`Reduced.verifiedStores` proves `DefinedStores.contract` on
`Dispatch.returning` for entry with the declared number of word arguments.
The caller cannot request a poison shared store or set a new RAM poison
mark in its own CPU steps. Calls can change memory and return poison.
Callee writes, selector safety, termination and linked execution are
outside this property.

The search treats inline assembly and intrinsics without a result
rule as calls. A reply can change the result register. Values saved
in other SSA registers survive. A store of the reply itself requires
evidence of definedness. The property excludes writes inside assembly
and intrinsics, including memory copies and fills. The sweep still
rejects intrinsic range attributes, unsupported lowering and units
with `returns_twice`.

A store-only replay compared both searches on 773 freshly extracted
units of the minimal build. The search at `ae5b2b78` closed 574 of
the 8,113 functions containing a store. All 574 proofs replayed with
the same cuts. Of the 921 additions, the old search excluded 228 for
inline assembly, 490 for intrinsics and 203 for both. Of the 431
functions with assembly, 393 had a nonblank template. These counts
give no credit for the instructions inside those templates.

| Emitted SSA functions | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Minimal build, caller store payloads | 16,979 | 1,495 | 1,495 | 1,495 |

The earlier replay at `a298668a` included 96 cyclic functions and 454
with external calls among its 574 proofs. It covered all 89 functions
closed by the register search under a different entry contract.
Keep the two counts separate.

The Linux and musl sweeps record `defined_stores.reduced_product` and
`reduced-stores.jsonl`. The standalone `klean-solve flow --reduced-product`
command used by the BusyBox sweep reports `defined_stores` alongside the
selector tiers. Store and selector certificates are audited independently.

### What the conditional Flow count means

The function sweep at `1327b9f` used two proofs of the same
`Flow.balance` contract. The counts
are disjoint. Every function in both groups still requires a binding to
the actual execution.

#### 645 functions with local invariants

The sweep reconstructs each candidate from the frozen LLVM files, matches
its source, symbol, IR hash, status and interface hash to the call graph,
and replays the scanned invariant in Lean. It audits the resulting machine
theorem for each function, including those with warm cache hits. The graph
SHA-256 is `10b37717d275f5bd8143359b88615548018857a41ce2ec4fd2ebc0515c97340c`.

At every reachable block entry, the ordered effects respect resource
exclusions and release only held resources. A return restores the
declared exit state.
The proof uses `View.frameLift_sound` and retains two premises in
`AllAssumptionsHold`.

- `binaryBinding` fixes the observed entry and requires each change of
  observation to follow a graph edge or a return. Other steps may stutter.
- `softwareContract` requires `ContractSatisfied` for the actual block
  effects, including calls, on the same machine and initial state.
  The effect interpreter can fail. The proof rules out that failure.

A caller can consume the exact balance contract through
`Verified.discharge`, retaining both premises and its own dependencies.
These counts cover balance and exclusions in the selected projection.
Linked execution and callee implementations remain unproved. For other
packs, additional `req:` guards stay local to the scanned certificate.

#### 2,757 functions with transitive resource preservation

The sweep compares the call inventory with the extractor and resolves
direct targets by source unit and visibility. It removes bodies with
inline assembly, declared effects, explicit interfaces, unsupported
transfers or unresolved, ambiguous or indirect calls. It propagates
each removal back to callers until no edge leaves the remaining set.
This includes 2,431 leaves and 326 callers with 413 distinct directed
edges. Of those edges, 280 cross translation units. Six functions call
themselves directly.

Lean checks the indexed graph and the projected actions of each reconstructed CFG.
Each projected action must be a return and every call must resolve
inside the set. The transition relation permits arbitrary call order,
recursion and return. A missing body or open effect permits arbitrary
resource changes. The invariant keeps every stack entry inside the
checked set and preserves the incoming holdings, including duplicates.
`View.frameLift_sound` lifts this invariant to reachable machine states.
`CallFrame.effects` supplies `ContractSatisfied` for the exact block
effects required by `Flow.balance`.

Two `binaryBinding` premises remain in `AllAssumptionsHold`. The block
observation must match entry and control transfers. The invocation
stack and resource observation must match entry and every machine step,
including interference, by stuttering or following a projected move.
Neither call resolution nor the local instruction receipts prove these
bindings for the Flow row. The [linked counter proof](#linked-preemption-counter-preservation)
discharges a separate preserving case directly from executable bytes.

### Subsystem totals

The [scope manifest](../usecases/linux/packs/sweep.toml) partitions C
inputs by source path. Flow local and conditional counts coincide. Frame
proofs form a subset of Flow. Empty scopes have no compiled C inputs.

| Scope | C units | Functions | Flow | Frame proofs | Sites | Sites local | Sites conditional | Sites closed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| mm | 58 | 1,680 | 246 | 185 | 2,947 | 2,933 | 2,267 | 1,522 |
| fs | 95 | 2,224 | 385 | 217 | 3,255 | 3,237 | 2,600 | 1,896 |
| ipc | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| kernel/locking | 9 | 138 | 29 | 10 | 561 | 560 | 456 | 293 |
| kernel/sched | 4 | 672 | 187 | 114 | 1,285 | 1,284 | 1,046 | 790 |
| drivers | 88 | 2,386 | 286 | 280 | 1,171 | 1,171 | 698 | 371 |
| net | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| crypto | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| kernel/bpf | 60 | 2,544 | 676 | 570 | 2,901 | 2,891 | 2,302 | 1,622 |
| Other | 459 | 7,335 | 1,593 | 1,381 | 9,949 | 9,654 | 6,449 | 4,238 |
| Total (earlier sweep) | 773 | 16,979 | 3,402 | 2,757 | 22,069 | 21,730 | 15,818 | 10,732 |

For the following four properties the local and conditional counts coincide. Only the
defined-store property has a smaller closed count.

| Scope | Write exclusion | Step bound | Stores conditional | Stores closed | Access order |
| --- | ---: | ---: | ---: | ---: | ---: |
| mm | 90 | 113 | 8 | 2 | 6 |
| fs | 132 | 170 | 33 | 11 | 17 |
| ipc | 0 | 0 | 0 | 0 | 0 |
| kernel/locking | 6 | 9 | 2 | 2 | 0 |
| kernel/sched | 54 | 72 | 9 | 4 | 7 |
| drivers | 153 | 194 | 19 | 11 | 17 |
| net | 0 | 0 | 0 | 0 | 0 |
| crypto | 0 | 0 | 0 | 0 | 0 |
| kernel/bpf | 292 | 314 | 24 | 11 | 19 |
| Other | 818 | 975 | 72 | 27 | 35 |
| Total (earlier sweep) | 1,545 | 1,847 | 167 | 68 | 101 |

## Minimal build and assembly accounting

| Input | Value |
| --- | --- |
| Linux | 7.4.0+ at `f69035c81d74357401522b7e4275fa6d7f482a85` |
| Build | x86-64 `build-minimal`, LLVM=1, SMP, BPF JIT |
| Config SHA-256 | `55270e65c591b8f013435708716d5629223a4e97619eab11c448e72c4df92edc` |
| Compilation database SHA-256 | `09c08aad8a502ce306bf7229c331150f0e24714f6a566b4a3b84145a7683ae3d` |
| Records | 818 total, 773 C units and 45 standalone assembly inputs |
| LLVM | 826,857 operations, zero unknown operations |
| Ordered site SHA-256 | `1002fef04e1e2e36631e78f454aee0a9d973198ab475baa0a3d1109d9278c00e` |

The sweep hashes all 773 LLVM files before and after replay. The SHA-256
of the compact, sorted JSON map from file names to SHA-256 digests is
`ea104f36a17a7cce908da414c2249d050ec702924fcf0ed8a0874788894550f9`.
The names include the source paths, so relocating the inputs changes this digest.

**22,069 inline assembly sites** is the denominator throughout. Counting
only through each function's first multiline `callbr` reproduces the older
20,436. The other 1,633 sites occur later in those same functions.
Standalone assembly files are outside this count.

The old cutoff omitted 1,330 instruction receipts, 233 empty compiler
barriers and 70 unresolved sites. The latter comprise 18 control-flow,
44 ISA contract, 3 privilege and 5 interrupt obligations. Every omitted
site still needs binary binding. The sweep checks the two disjoint parts
against the full stream at each tier and reconciles each part across
subsystems. Read `callbr_partition` under `assembly` or an individual
scope for both sets of tiers and the later sites' primary debt.

The linked replay at `db1629b2` (PR #1266) closes 10,732 of the
22,069 sites, broken down by linked effect:

| Linked effect | Sites |
| --- | ---: |
| Segment reads | 2,388 |
| Register scans, BT and LEA | 1,182 |
| Segment INC and DEC | 2,316 |
| Empty compiler memory barriers | 4,313 |
| LOCK OR and AND byte updates | 511 |
| Register to segment MOV stores | 22 |
| **ClosedForProperty** | **10,732 (48.63%)** (superseded by 12,427 / 56.31% at `512e2b74`, PR #1430) |

The remaining local `PrivAsmTCB` inventory is 334, as recorded in
[`usecases/linux/SUBSYSTEM_REPORT.md`](../usecases/linux/SUBSYSTEM_REPORT.md).
That inventory is superseded by `512e2b74` (PR #1430): 21,769
locally certified plus 300 remaining `PrivAsmTCB` sites
(21,769 + 300 = 22,069), with 12,427 closed (56.31%); see
[Local inline assembly and `PrivAsmTCB`](#local-inline-assembly-and-privasmtcb-aee449b2-pr-1705).

**Atomic ops = 0** counts the LLVM opcodes `atomicrmw`, `cmpxchg` and `fence`.
The sweep cross-checks these counts against Clang IR. It separately
finds zero `load atomic` and zero `store atomic` instructions in this build.
The LLVM counter excludes inline instructions.
Of 3,455 locked x86 templates, 3,453 have sequential instruction
proofs and two `cmpxchg16b` sites use the system interface. The same 3,453
also have atomicity receipts in the x86-TSO word model. Ordering between
cells and closed atomicity remain open.

The sweep groups the locked templates by extracted instruction kind.
The same sites have different proof obligations in the two rows below.
The sequential receipts cover 2,337 read-modify-write, 584 compare-exchange
and 534 exchange-and-add sites. None of them alone establishes atomicity under
interference. These counts are subsets of the 22,069 sites and do not increase that total.

| Property on locked inline sites | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Canonical sequential effects | 3,455 | 3,455 | 3,453 | 0 |
| Concurrent atomicity | 3,455 | 3,453 | 3,453 | 0 |

`Solver.Isa.LockedAtomic.receipt` covers 2,337 read-modify-write, 582
compare-exchange and 534 exchange-and-add sites through 30 instruction
receipts. For every interleaving of other processors between LOCK and unlock,
the value read is the one in shared memory when the lock was taken, and shared
memory changes only by the store the decoded instruction computes from it.
Peers may keep buffering stores while the lock is held. The status is
conditional on two assumptions: processors implement LOCK as the
[x86-TSO](https://www.cl.cam.ac.uk/~pes20/weakmemory/x86tso-paper.tphols.pdf)
model does, and accesses to one cell all use its address and width. Accesses
that overlap at other widths, page translation and device memory are outside
the model. No source-level lock or ordering property follows.

Of 12,308 sites with a memory clobber, 4,427 are empty compiler barriers,
7,743 have other local certificates and 138 remain unresolved. Of the
locked templates, 3,247 also carry a memory clobber. These populations
overlap. A clobber constrains the compiler and alone cannot establish
device visibility.

| Assembly result | Through first `callbr` | Full stream |
| --- | ---: | ---: |
| Empty memory clobber | 4,194 | 4,427 |
| Empty register constraint | 70 | 75 |
| Sequential x86lean | 13,789 | 14,725 |
| System interface | 2,114 | 2,503 |
| LNSym | 0 | 0 |
| PrivAsmTCB | 269 | 339 |
| Total | 20,436 | 22,069 |

The assembly command and sweep agree on 21,730 locally certified sites
in the `db1629b2` measurement, superseded by 21,769 at `512e2b74`
(PR #1430).
Of these, 17,303 reference 236 distinct instruction certificates. Another
4,427 match one audited empty barrier template. Of 5,457 functions with
sites, 5,258 have no residual site in the assembly command's classification.

The sweep independently rechecks site keys, lowering, canonical bytes
and machine proofs. Of 15,818 conditional results, 11,391 direct sites
use 90 distinct effects lifted by
[`Instruction.replay`](../solver/Solver/Isa/Instruction.lean) to
contracts on the issuing CPU. The `binaryBinding` premise requires dispatch, bytes,
operand allocation and the sequential step rule. Multi-instruction paths
and system interfaces receive no credit from a constituent alone.

For the other 4,427 sites, Lean checks `Site.isBarrier` and the identity
effect of zero instructions in both interpreters. The theorem
[`Occurrence.barrierReplay`](../solver/Solver/Isa/Dispatch.lean)
preserves the compiler marker on the full trace. Binding must establish
a zero-instruction interval at the selected key and its compiler marker.
The entire state stays unchanged, including the interrupt shadow. No
hardware ordering follows. Empty templates with input dependencies
are excluded from this rule.

The sweep reads the solver's debt assignment for each residual site.
The first five rows partition all 339 residuals. The last row counts
sites without a linked receipt, including all five residual categories.

| Debt | Sites | Next obligation |
| --- | ---: | --- |
| ControlFlowLiftingDebt | 108 | Branching assembly and alternatives |
| IsaContractDebt | 202 | Operand constraints, decoding and remaining instruction effects |
| MissingInterruptSemantics | 8 | Interrupt acceptance and restore |
| MissingPrivilegeSemantics | 10 | Privileged register effects |
| MissingDeviceSemantics | 11 | Remaining device interactions |
| MissingBinaryBinding | 21,641 | Link final instruction bytes, operands and relocations |

### Linked inline segment loads

[LinkedInline.replay](../solver/Solver/EndToEnd/LinkedInline.lean) closes
**10,732 of 22,069** sites (48.63%) at distinct instruction addresses
at `db1629b2` (PR #1266), superseded by 12,427 of 22,069 (56.31%) at
`512e2b74` (PR #1430), including the original 428 GS loads with an
eight-byte symbolic operand. The new families add 4,313 compiler
barriers, 511 `LOCK OR`/`AND` atomic byte updates with disjoint-address
preservation and fence ordering, and 22 register-to-memory segment
stores. They are a subset of the 11,391 direct sites. The [driver](../usecases/linux/scripts/linked_sites.py)
requires one extracted definition, one nonempty template in that function
and one matching load in its linked range. Empty compiler barriers can
coexist with the load and receive no linked credit. Of 434 unique proposals,
six lacked executable file backing.

Lean checks the extracted key and constraints, both named ELF symbols,
the instruction extent and the bytes in the same file. For any prior memory,
loading that image gives the checked fetch. `Binary.decode` must recover
the segment, resolved displacement, destination register and length. At
that RIP a live issuer takes a byte-machine step satisfying `x86Rule` for
the load, including RIP advance and shadow retirement. Each receipt passes
the axiom audit before counting. The join uses the extraction and symbol
inventory as provenance. It does not establish compiler correctness,
reachability, runtime text patching, address translation or fault behavior.

### Faultable accesses that resume in line

Some sites pair one instruction with an exception table entry that resumes
at the next instruction. The sweep now matches 18 of them that it left
residual: 11 quadword loads, five `lock cmpxchg`, one `xchg` and one
`lock xadd`. The loads use
[FaultMove](../solver/Solver/Isa/FaultMove.lean). The other seven use
[FaultUpdate](../solver/Solver/Isa/FaultUpdate.lean), which requires store
permission for every byte before any effect and proves that a denied access
leaves the store, RAX and RCX unchanged at the faulting instruction.

On the ordered site stream above, the same driver before and after this
change gives these totals. No earlier discharge is lost. The earlier column
includes the [divider-clearing alternative](#divider-clearing-alternative).

| Assembly sites | Before | After |
| --- | ---: | ---: |
| LocallyCertified | 21,735 | 21,753 |
| ConditionallyMachineVerified | 15,818 | 15,818 |
| PrivAsmTCB | 334 | 316 |
| IsaContractDebt | 202 | 184 |
| Functions with every site discharged | 5,263 | 5,274 |

The consolidated local `PrivAsmTCB` inventory at `db1629b2` is 334, as
recorded in
[`usecases/linux/SUBSYSTEM_REPORT.md`](../usecases/linux/SUBSYSTEM_REPORT.md);
the before/after table above records an earlier driver run. The other
tables in this section describe earlier revisions. The new
sites receive no machine or closed result. The table tag, the handler's
fixup, register allocation, atomicity under interference and binary binding
remain open. `512e2b74` (PR #1430) supersedes the 334 inventory with
300 remaining `PrivAsmTCB` sites and 21,769 locally certified sites.

### Register instructions

[PlatformRegister.effect](../solver/Solver/Isa/PlatformRegister.lean)
covers 20 sites: SERIALIZE (5), XGETBV (2), RDRAND (3), RDSEED (2),
RDFSBASE (3), RDGSBASE (1), WRFSBASE (2), WRGSBASE (1) and STR (1).
SERIALIZE retires only with an empty issuer store buffer. The CR4 gates,
the canonical address check for base writes and the zeroed arithmetic
flags of the random instructions are part of the model. Values of XGETBV,
RDRAND, RDSEED and STR come from an external response source. Feature
support, fault delivery, operand allocation and binary binding remain
open, so no site gains a conditional or closed result. WBINVD and VERW
stay residual because their effect on caches and CPU buffers is not
modelled.

The same family reads the ES, DS, FS and GS selectors into a 32-bit
register, which zero-extends to 64 bits. The selector is an external
response. These 16 sites are included in the system interface total.
They gain no conditional or closed result.

### String moves

The assembly command also accepts the single-element `movsb`, `movsw`,
`movsl` and `movsq` interface with RDI and RSI tied to early-clobber
outputs. The counts include four `movsb` and `movsw` sites in
`memcpy_fromio` and `memcpy_toio`. The certificate covers either
direction flag on the virtual byte view. Device behaviour, fault delivery
and binary binding remain premises.

### Divider-clearing alternative

The assembly command accepts an alternative whose original path is empty and
whose replacement is an input-only `div $2` on the literal 32-bit values 0, 0
and 1. Both paths are recorded, and the replacement uses the checked register
divide certificate. The literal inputs leave EAX and EDX unchanged, which the
constraint list assumes. On a separate run, five sites move from
`ControlFlowLiftingDebt` to `x86lean`, taking the full-stream `PrivAsmTCB` from
339 to 334. Path selection, patching, operand allocation and binary binding
remain premises. The sweep tables above were not re-measured for this change.

## Reproduce

Set SOURCE and BUILD to the existing Linux source and build directories.
To reproduce just the inline assembly row in an isolated checkout, use
the build's `source` link and a fresh output directory.

```sh
export LAKE_JOBS=2
lake build Solver klean-extract klean-solve
OUT=$(mktemp -d)
.lake/build/bin/klean-extract llvm --build-dir "$BUILD" --work-dir "$OUT/ir" \
  --pack tests/extractor/preempt.toml --jobs 2 --asm-jsonl "$OUT/sites.jsonl" --json "$OUT/extract.json"
.lake/build/bin/klean-solve asm "$OUT/sites.jsonl" --json "$OUT/asm.json" --mapping "$OUT/asm-index.jsonl"
python3 usecases/linux/scripts/linked_sites.py "$BUILD/vmlinux" "$OUT"
```

`asm.json` records the canonical baseline. Read `inline-summary.json` for
the linked tiers and per-scope counts. `inline-linked.jsonl` binds site
hashes to addresses, symbols, bytes and audited theorems. Its SHA-256 is
`9df7cf2504d5b11d1b326505f1c43fd4489a32b9ceb5efb39a0fe3d27da34187`.
The full sweep includes these receipts under `assembly.linked` when
`vmlinux` is present. For that sweep use an external scratch directory
and a shared build lock.

```sh
export LAKE_JOBS=2
WORK=$(mktemp -d)
flock "$LOCK" lake build Solver EnvSpec Extractor Klean klean-extract klean-solve
lake env lean .klean/AxiomCheck.lean
python3 usecases/linux/scripts/sweep.py --source-dir "$SOURCE" --build-dir "$BUILD" \
  --work-dir "$WORK/sweep" --lock "$LOCK"
```

When `$BUILD/vmlinux` exists the sweep includes `linked` and `linked_shadow`.
To replay the linked checks after building, use a fresh directory.

```sh
flock "$LOCK" .lake/build/bin/klean-solve linked "$BUILD/vmlinux" --work-dir "$WORK/binary"
.lake/build/bin/klean-solve linked "$BUILD/vmlinux" --saves --work-dir "$WORK/allocated"
.lake/build/bin/klean-solve linked --ports "$BUILD/vmlinux" --work-dir "$WORK/ports"
flock "$LOCK" .lake/build/bin/klean-solve linked --shadow "$BUILD/vmlinux" --work-dir "$WORK/shadow"
```

`shadow.jsonl` records each checked address, operation and byte sequence.
Its SHA-256 is
`e61d1001e9ef960cc263cb6745f9823d4e9b0ee427fd256f1419abd780bc412f`.
The shadow summary also records the digests of the input image,
`spans.txt` and `ShadowReplay.lean`.

`linked.jsonl` records addresses, symbol aliases, widths, bytes, replay
paths and theorem names. Its SHA-256 is
`71c8289079aa43df1c36151198a7336e03d45f7b03bf0090486c08dcf8883401`.
`summary.json` also records the digest of `LinkedReplay.lean`.
The sweep reports range-exit bounds under `linked.range_bound`. The standalone
command emits `RangeBounds.lean` and `range-bounds.jsonl` with offsets,
symbol slots, widths, bytes, per-instruction ranks and entry bounds. The
receipt SHA-256 is
`c777056ce43f9bc59c86a31de7597f86c129d62ab8917fa5219bf17d275e8d66`.

The sweep exposes scalar store footprints under `linked.writes`. The
standalone report uses `writes`. The ordered store widths in `writes.jsonl`
are checked in `Writes.lean`. The receipt SHA-256 is
`7632023b9619cf9e1fc42324fe8cb6f04afa77cc0b0f33f494653788c606ab4c`.

The port results are in `ports.tiers` and `ports.rejected` under `linked`
in the sweep. The standalone command writes these fields at the report
root alongside the range results. It emits `PortReplay.lean` and
`ports.jsonl` with receipt SHA-256
`447830e43b5bd478c3bdb9f8d971de022df6357fb76059d5a71309a5e151b19f`.
The full and port-only commands both report `ports.serial` in `summary.json`.
Its batches identify the input and output addresses, branch sites, masks
and theorem names. `SerialReplay.lean` imports the same checked `ElfData`
as translated replay. Its SHA-256 is
`bd8f8bbec4fc221815563b970c3a5d76ecccac2f32e7c7b138699d8b637522be`.
`pointers.jsonl` records each accepted slot, target and batch theorem (SHA-256 `a10cf57ac5d63a2c6069dc1fb3fc083bfe4cca94e86fa9383fc13855fb841f2b`), and `summary.json` records the digests of `LinkedReplay.lean`, `PortsReplay.lean` and `Pointers.lean`. The full sweep exposes these counts under `linked.pointers`.

The [slot bound replay](https://github.com/eunomia-bpf/leancc/pull/396)
used the same range receipts and added a theorem and row index for each
bounded slot. Its `pointers.jsonl` has SHA-256
`9d7f9ec239f56bec923cb4c920a9961fec4733c8efad29c7a6b93f7fc0aa3565`.
The `pointers.step_bound` report counts 990 straight-line slots and 83
forward-branch slots. The 20 cyclic or backward-edge slots retain only
their stability result.

The Linux sweep reports `linked.interleaved`. The standalone report uses
`interleaved`. Each row in `interleaved.jsonl` identifies the symbol slot,
file offset, partition and audited theorem. Its SHA-256 is
`32119a1b850b83b5cd543aadbd54843411f2dbf67a2fb3b5697062764504dc3a`.

The translated result is under `linked.translated` in the Linux sweep and
`translated` in the standalone report. `translated.jsonl` adds physical
addresses, file offsets and checked symbol slots. The `prefixes` field
under `translated` reports the four tiers and the largest straight-line
bound. Each `prefix_steps` is the number of spans in the same checked
partition used by the named translated theorem. To repeat only the Lean
checks with the original executable and generated files, run

```sh
DIR="$WORK/binary"
LEANCC_ELF="$BUILD/vmlinux" lake env lean -DwarningAsError=true --root="$DIR" \
  -o "$DIR/ElfData.olean" "$DIR/ElfData.lean"
LEAN_PATH="$DIR" lake env lean -DwarningAsError=true "$DIR/TranslatedReplay.lean"
LEAN_PATH="$DIR" lake env lean -DwarningAsError=true "$DIR/InterleavedReplay.lean"
```

The default Flow property uses `tests/extractor/preempt.toml`. Pass
`--pack usecases/linux/packs/resources.toml` for a separate resource
sweep in a fresh directory. The subsystem boundaries stay the same.

The sweep checks function identities, cold and warm graph hashes, proof
counts, ordered site hashes and per-instruction receipts before writing
`summary.json`. Read `tiers` for Flow, `dispatch.tiers` for selector
definedness and `assembly.tiers` for instruction effects. The `ir` field
records the module digest and atomic load and store counts.
`flow_machine` and `call_frames` give the separate proof counts and residual
categories. The latter records digests of the replay and `frames.jsonl`,
which maps graph indices to source units, symbols, IR hashes and callees.
The cold and warm cache counts cover only the local invariant path.
`dispatch.jsonl` records function identities, definition digests, block
entry facts, residual categories and branch and switch counts. Its SHA-256
is `960453e5131760ea2bf7dd7aa46bb86dbb84fd8cc4e550c02b23946fdf23aea4`.
The `read_only`, `step_bounds`, `defined_stores` and `access_order` entries
give SSA tiers and receipt digests. Their JSONL file names use hyphens in
place of underscores. Each `scopes` entry reports all seven sets of tiers.
`assembly.machine` records the direct and barrier references and proof shard digests. The
`atomic_opcodes` breakdown must sum to `atomic_ops`. The assembly report
retains the category counts through and after the first `callbr`.
The per-scope `primary_debt` partition excludes `MissingBinaryBinding`,
which counts the sites still missing a linked receipt. `locked_by_category` and
`memory_clobbers_by_category` are overlapping counts. The latter includes
nonempty assembly with a memory clobber. The sweep checks the compiler
barrier flag against the extracted constraints at each site.

The `assembly.locked_tiers` totals and `locked_kinds` entries separate
sequential effects from concurrent atomicity. The sweep reconciles the
scoped kinds with the extractor and the solver's site categories.
