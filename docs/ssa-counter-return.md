# SSA preemption balance on a guarded return

Lean verified **271 of 645 guarded Linux 7.4 functions (42.02%)** on the
minimal x86-64 image. The replay retained all 163 functions from the
Boolean-guard baseline (25.27%) and added 108. Each receipt has a distinct
entry address and executes a caller increment and guarded decrement.
A return that bypasses the pair does not count. The separate preserving
ELF ranges do not contribute to this total.

| Measurement on 2027-01-02 UTC | Functions |
| --- | ---: |
| Extracted from 773 C units | 16,979 |
| Guarded Flow certificates | 645 |
| Closed on a nonzero, nonwrapping return path | 271 |
| With an executed direct call | 138 |
| With a call between the outer updates | 103 |
| With a callee updating the same word and restoring it | 39 |
| With that callee pair inside the outer holding | 19 |
| With an executed LOCK prefix | 54 |
| Traversing an SSA switch | 19 |

The categories overlap. Of the 108 additions, 62 executed direct calls,
34 entered a second call before returning from the first, 16 ran balanced
callee updates, 46 executed a locked instruction and 18 traversed a
switch. Four of the 271 selected walks tested a single SSA condition
more than once. The recorded arms agreed in all four, including one
newly closed function. This is a count of observed paths.

Both runs used the same
[minimal build](whole-kernel-scoreboard.md#minimal-build-and-assembly-accounting)
and extracted IR with Clang 19.1.7 and Lean 4.35.0. The original
straight-line receipt is unchanged. Digests identify the inputs.

| Replay output | Value |
| --- | --- |
| ELF SHA-256 | `b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b` |
| Function | `strict_work_handler` at `0xffffffff810ab4d0` |
| SSA hash | `743a15937e27e25d299ae94f1436824c02a8f77f8312aa34155bd2c074a10a16` |
| GS object | `__preempt_count` at `0xffffffff8187d010`, 8 bytes |
| Executed bytes | `f30f1efa6548ff05341b7d006548ff0d2c1b7d007401c3` |
| Receipt | `counter0`, 23 bytes of a 29-byte symbol |

## Where coverage stops

At the baseline (`4fbc77a9`), the 482 unresolved entries split into
10 ambiguous SSA names, 225 with no returning trace in the search,
182 with returns but no supported single outer pair, 63 that failed to
match an SSA walk and two without a passing domain witness. Among the
182, 167 only returned on paths that skipped the pair. In the group
without returns, the longest observed attempts stopped at a LOCK prefix
in 78 cases, outside the available instruction table in 58 and at PUSHF
in 43. A different input or a broader decoder may recover these cases.

The replay explores sparse entry examples and brings direct callees
into the instruction table for three rounds. It searches the original
CFG by block and position in the caller event sequence. A switch can
consume several jumps. A computed Boolean may lower to a comparison
with either zero or one. The search matches the ordered calls, the
exact updates in each block, and store counts allowing for bounded
copies and stack spills. Only the false successor of the release's
assume and truncation sequence is eligible. The kernel checks the chosen
machine trace and the SSA resource walk independently. Correspondence
of their data predicates remains outside the proof.

| First unsuccessful stage | Functions |
| --- | ---: |
| No unique linked entry | 10 |
| No returning trace found | 146 |
| Return without a supported caller pair and symbol walk | 200 |
| No matching SSA route and executable mapping | 13 |
| No accepted invocation witness | 5 |
| **Total open** | **374** |

Of the 200 entries with a return but no supported pair, 167 bypassed
both updates, 27 had two updates but failed the required trace shape
and six had another update pattern. Of 146 entries with no return,
the longest attempts stopped at PUSHF in 44, outside the instruction
table in 39, at CLI in 14, at an unsupported LOCK in 11 and at a
repeated address in 11. The other 27 include indirect control transfers
and unsupported instructions.

The search excludes repeated instruction addresses and indirect calls.
A failed search gives no counterexample.

## What closes

A live CPU starts at the named entry with a local GS word `n` satisfying
`0 < n < 2^64 - 1`. The original five-instruction proof covers this entire
domain. For the remaining functions, `Fast.domain` selects inputs that
follow the recorded walk, including address, stack, return and nested
headroom checks. A kernel-checked witness proves the domain nonempty.
The theorem covers every input in that domain. Restoration follows from
the proof. A witness makes no claim about reachability in a live kernel.

There are 254 executed CALL instructions in the receipts. For example,
`rhtab_map_delete_elem` at `0xffffffff8111bc60` calls `rhtab_lookup_elem`
at `0xffffffff8111bc70` with the outer holding live. The callee enters at
`0xffffffff8111f5f0`, updates the same GS word at `0xffffffff8111f608`
and `0xffffffff8111f786`, and returns before the outer release.
The receipt records 41 instructions including both returns.

`Fast.symbolWalk` checks the active symbol's extent and the relative
CALL target. Lean checks the named ELF symbols, executable mapping and
actual bytes, then decodes the slices. `Fast.run_path` proves machine
steps and counter preservation across each segment. It tracks the saved
continuation, stack pointer and depth at each call. A nested RET must
restore all three. A nested release cannot consume its caller's holding.
Unit INC/DEC and immediate ADD/SUB use the decoded length and distinct
carry semantics. Stack saves, CALL pushes, scalar stores, XCHG, CMPXCHG
and XADD require byte separation from the observed word. Even a failed
comparison needs separation. XADD excludes addresses depending on its
source register. A LOCK prefix must be legal for the decoded memory
destination. No atomicity against another writer is assumed or proved.

`Fast.restoreMask` proves restoration of any masked bits on a successful
nonzero walk, including modular cancellation at the outer wrap boundary.
`Fast.domain` still excludes that boundary for natural-number ownership.
`Transfer.flags` gives preservation of high bits at the interior cut
when the low field has room. The full calling convention remains open.

`Fast.closed` proves a walk from the original CFG entry, exclusion
safety and empty exit holdings using the original invariant, and
applies `CounterTransfer.transfer` directly to the certificate and
actions from `Route.sound`. It concatenates the selected block actions
on each side of the DEC branch. The resulting two-block projection
must pass its own Flow check. Concrete execution supplies its
observations at entry, after the branch and after RET, with an
interior ownership cut after INC. All equal-length paths on the
selected CPU agree at the three cuts.

## Inspect the proof dependencies

`tests/resource/preempt_deps.lean` breadth-first searches theorem bodies
with `Expr.getUsedConstants`. It fails if any requested endpoint is
unreachable. The following lines are its output for the two production
roots. Each arrow denotes a direct constant reference in the proof term.

```text
Solver.EndToEnd.LinkedCounter.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.FlowOwnership.verified -> UPred.ownM_update_frame -> Iris.BI.sep_mono_left
Solver.EndToEnd.LinkedCounter.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.FlowOwnership.verified -> UPred.ownM_update_frame -> UPred.bupd_ownM_update
Solver.EndToEnd.LinkedCounter.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.CounterTransfer.reducible -> MoverLogic.thread_effect_reducible
Solver.EndToEnd.LinkedCounter.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.CounterTransfer.moves -> MoverLogic.right_commute_state
Solver.EndToEnd.LinkedCounter.Fast.replay -> Solver.EndToEnd.LinkedCounter.Fast.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.FlowOwnership.verified -> UPred.ownM_update_frame -> Iris.BI.sep_mono_left
Solver.EndToEnd.LinkedCounter.Fast.replay -> Solver.EndToEnd.LinkedCounter.Fast.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.FlowOwnership.verified -> UPred.ownM_update_frame -> UPred.bupd_ownM_update
Solver.EndToEnd.LinkedCounter.Fast.replay -> Solver.EndToEnd.LinkedCounter.Fast.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.CounterTransfer.reducible -> MoverLogic.thread_effect_reducible
Solver.EndToEnd.LinkedCounter.Fast.replay -> Solver.EndToEnd.LinkedCounter.Fast.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.CounterTransfer.moves -> MoverLogic.right_commute_state
```

The Iris path frames ownership updates. The authoritative view also uses
`Shared.stateInterp_update` and `Shared.view_update`. For the observed
pair, `CounterTransfer.reducible` constructs a verified yielding thread
and obtains acceptance of each effect sequence realizing its judgment.
`CounterTransfer.moves` supplies both execution orders for an enabled
operation on a distinct thread's cell. These paths establish dependencies
of the checked proof terms. They do not establish that every possible
proof of balance needs those libraries.

The guarded replay uses sequential execution with immutable text and local
virtual data. The commutation result concerns the projected operations
on distinct cells. Concurrent writes to the same word, page translation,
runtime text changes, extraction, compiler equivalence, zero-entry
scheduling, ownership across wraparound and executions outside the selected paths remain open.

## Preemption between the instructions

The 270 longer `Fast.Receipt` paths prove sequential guarded returns.
The five-instruction `LinkedCounter.Receipt` also carries
`LinkedCounter.Preempted`, proved by `LinkedCounter.preempt` from the
same decoded bytes. It instantiates `Resource.Shared.Adequate` with a
block whose actions are `acq 1` and `rel 1`.
Each selected instruction maps to zero or one shared counter step. This holds
for every split of the entry word into an outside frame and an own share, and
the share is returned when the call stack empties. Between two selected
instructions an outside step may change other data memory and other CPUs.

The interleaving result assumes that outside steps keep this CPU's
registers and flags, the text, and the counter word. Selected steps stop once RSP leaves its entry value. There is no fairness
claim, and no atomicity claim against another writer of the word.

## Summary activity

In the counter report, a non-call action is inert only when it is `acq 0` or
`rel 0`; needs, saves, restores, sets, nonzero weights and callers of active
functions stay active. On the 16,979-function extracted inventory the
classification leaves **8,646** summarized functions, **2,114** active and
**6,532** preserving summaries, and **0** net-only rows before and after the
change; no zero-weight action appears on a bounded summary path in this IR.

## Reproduce

Set `BUILD` to the reference kernel build and `WORK` to a fresh directory.
The replay reports only the functions certified by this linked check in
its tier counts. The generated proofs import `EnvSpec.Flow` and
`Solver.AxiomGate` from the existing build cache.

```sh
export LAKE_JOBS=1 LEAN_NUM_THREADS=1
lake build Solver.Resource Solver.Certificate.CounterTransfer Solver.EndToEnd.PreemptionClosure Solver.EndToEnd.LinkedCounter Solver.Binary.Decode
lake env lean -j1 -DwarningAsError=true tests/resource/guarded_atomic.lean
lake env lean -j1 tests/resource/preempt_deps.lean
lake env lean -j1 .klean/AxiomCheck.lean
python3 -m unittest discover -s tests/resource -p test_linked_counter.py
python3 extractor/llvm/extract.py --build-dir "$BUILD" --work-dir "$WORK/ir" \
  --pack tests/extractor/preempt.toml --jobs 2 \
  --asm-jsonl "$WORK/sites.jsonl" --json "$WORK/extract.json"
python3 tests/resource/guarded_replay.py "$BUILD/vmlinux" --ir "$WORK/ir" \
  --pack tests/extractor/preempt.toml --work "$WORK/return"
cat "$WORK/return/counter.json"
```
