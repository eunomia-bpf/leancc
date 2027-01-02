# Forward selector certificates

After building the project, run from the repository root.

```sh
.lake/build/bin/klean-solve flow --reduced-product --work-dir tests/summary \
    --shard-size 16 --json .lake/forward.json --emit-lean .lake/cutpoints
python3 tests/summary/compare.py tests/summary .lake/forward.json
python3 tests/summary/check.py
```

Use a directory of extracted `.ll` files in place of `tests/summary` to
measure another inventory. By default the comparison replays the backward
dispatch search. To compare two audited forward runs, save the earlier
report and pass `--before earlier.json` to the comparison. Both reports
must refer to the same files. The comparison checks input hashes, function
identities and the emitted SSA hashes of closed functions.

## Step bounds for cyclic control flow

Run with and without residual path search on the same emitted functions.

```sh
.lake/build/bin/klean-solve flow --work-dir tests/summary --loop-visits 0 \
    --cutpoints .lake/static.json
.lake/build/bin/klean-solve flow --work-dir tests/summary \
    --cutpoints .lake/paths.json
```

The fast path ranks acyclic graphs by block. For a self-loop with a
phi updated by a constant unsigned division or logical right shift, the
solver first tries induction. The reduced product widens incoming edge
intervals at back edges, narrows them, and refines both sides of the last
comparison. Each incoming edge has a separate phi snapshot. The checker
reads successors by array index and rechecks both labels, the invariant
and the remaining credit. Sorted selector and store certificates use a
binary search over a shared cut array, with an existential search on a
miss for unordered or duplicate entries.

The rank is the unsigned word carried on the self edge. For example, if
the rank lies in [1,25] and the update divides by ten, its image lies in
[0,2]. Split at 3. The high band can re-enter only in the low band and
the low band must exit when the quotient is zero. Lean checks the split,
the strict decrease of the actual word and every feasible successor. The
first iteration is paid separately. Each remaining band pays for one
whole block including its terminator. Removing the ranked self edges must
leave an acyclic graph. Unresolved cycles can still use the path search.

`--loop-visits` limits only that last search (default 384, zero disables
it). A visit tracks the predecessor, word facts and steps spent. Unknown
selectors retain every successor. Exhaustion earns no bound. The JSONL
StepBound plan for a successful search records `visits` and `limit`.
For induction it records `rows`, `induction` (number of ranked headers)
and `limit`. Both search methods establish `LoopBound.Verified` for arbitrary
argument lists and runtimes. The checker seeds a first-parameter
word fact only when an empty argument list faults immediately. Other CPUs and device steps
do not consume the budget. The bound permits faults and gives no guarantee
of scheduling, successful return or linked execution. For the contracting case,
`InductiveBound.defined_iff` shows that the same limit suffices whenever
a successful replay exists.

Linear ranking cuts the continuing edges of a counter update. The
update can precede the header phi or occur after a guard in another
block. A function may have several sequential components. Removing the
proposed cuts must leave a graph with a finite block budget. A certificate
uses two sets of incoming edges. The first traversal assumes nothing
about the counter. On subsequent traversals a row has credit `base + scale * rank`. Ordinary edges preserve the
word and spend base credit. A strict edge lowers the rank and can
spend one scale unit, enough for another traversal. Exits reserve the
full cost of their successors, including any later loops.

For an increasing counter the rank is `2^width - x`. A positive
`add nuw` followed by an integer comparison on its result can continue
only with a concrete, strictly larger word. Overflow yields poison
and cannot justify a jump. For a countdown the rank is `x`. The
continuing branch must establish a lower bound covering the next
decrement. This admits both `sub` and negative `add`, including strides
greater than one. The checker follows predecessor-specific parallel
phi copies and checks for intervening redefinitions. An arbitrary load
cannot establish the counter's value. The bounds use the full word
range and may be much larger than a tight trip count.

A guard on the old word can establish the next step's minimum or
concreteness. The checker follows a forced comparison through selects,
true conjunctions and false disjunctions. It checks every arm of a
diamond and every switch target including the default. For a switch the
successor indices are packed in order, least significant first, in base
equal to the table size. Large tables can be checked in consecutive
ranges. The joining theorem covers the same array from zero to its size.

A nonzero constant `add nsw` can use the distance to the signed endpoint
in the direction of the update. The rank reserves zero for poison. A
defined sum must stay in range, and a poisoned result cannot satisfy
another comparison on the counter. Signed lower guards can justify
unsigned countdowns when they exclude the negative
half and cover the stride. A positive logical right shift decreases a
nonzero counter. An AND consuming a decrement, as in `x & (x - 1)`, can
only reduce the result further. The checker follows both operands through
the actual register writes.

A positive constant GEP can use an unsigned comparison of the old
`ptrtoint` offset against an end offset. The update and cast must read the
same incoming pointer. The checker computes byte displacement from the
element layout. A variable end permits a unit step. Larger strides need a
constant bound leaving room before offset wrap. Cross-block pointer order,
unrelated loads and the size of an unknown allocation supply no progress
fact.

A separate `pointer-distance` certificate checks a byte traversal. The
entry GEP must derive the end from the starting pointer. The checker
tracks the exact incoming phi, preserves the end and checks a unit byte
GEP on the continuing path. For unequal pointers in the same block, the
forward distance modulo 2^64 drops by one, including at the offset
boundary. A stride of two can skip an odd displacement forever, so the
rule rejects it. The proof bounds selected steps on emitted SSA. It
does not establish that memory accesses are valid or that a fault cannot
occur.

For nested components the search cuts a latch, then recursively ranks
each remaining cyclic component. A lexicographic plan stores its
enclosing axes from outermost to innermost. Total credit is the base
plus the sum of each scale times its rank. The checker can skip a common
prefix only when its registers and any distance endpoints are preserved.
One axis then pays for the block and the worst-case reset of every lower
axis. Every branch, including early exits, must pay for its successor.
Strong induction on total credit bounds the whole execution.

### Replay of production cyclic functions

[Summary](production/summary.json) · [all cyclic identities and complete tables](production/cycles.jsonl) · [historical internal replays](production/retained.json)

The unit of counting is a pair of IR file and function name. The input
is the Clang 19.1.7 snapshot of musl 1.2.5, BusyBox 1.37.0 and Linux 7.4
(2,238 files, 19,498 extracted functions). The search uses zero loop
visits. Each checked row has one budget. A separate locality proof can
also contribute to the call-free column. Counts for nested ranks are by
function, regardless of depth.

| Inventory | Cyclic | Internal | Direct | Comparable | Returning | Expanded | Call-free cycles | Nested |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Published #1489 | 5,011 | 262 | 609 | 871 | 348 | 1,219 | 532 | 115 |
| musl 1.2.5 | 362 | 39 | 87 | 126 | 25 | 151 | 74 | 13 |
| BusyBox 1.37.0 | 224 | 30 | 54 | 84 | 17 | 101 | 45 | 5 |
| Linux 7.4 | 4,425 | 290 | 908 | 1,198 | 897 | 2,095 | 732 | 135 |
| Total | 5,011 | 359 | 1,049 | 1,408 | 939 | 2,347 | 851 | 153 |

**Coverage boundaries.** The first two columns of proofs cover the
internal machine and direct callers. Their sum is the comparable
measurement. The expanded measurement adds callers on the returning
machine. All three are prefix bounds. They allow a fault and make no
claim about wall-clock time.

The offset proof carries a conditional invariant through loads, preserved
registers and phi copies. A concrete pointer reply fits in a word and has
block number zero. A poison reply cannot supply a demanded word. The SSA
semantics rejects a change of offset on block zero. Lean rechecks every
removed transition against the full original body, then uses strong
induction on edge credit. This can include a fault before the first
back edge. It says nothing about whether a native pointer would fault.

Of the 2,347 checked cyclic bodies, 1,280 retain a recurrence rank
(280 internal). In the other 1,067, including 79 internal bodies, the
inductive offset invariant leaves an acyclic pricing graph. In particular,
the 775-point arithmetic table for Linux `check_func_args` exceeded the
replay heap. The offset proof instead verifies a budget of 16 on exactly
the same emitted function. That receipt has no lexicographic rank.

Fifty selected proofs use a byte-loop lowering of nonvolatile
`llvm.memcpy` or `llvm.memset`. These include 15 internal and 42
lexicographic proofs. The other selected declarations account for 344
internal and 111 lexicographic proofs. The new loops expose byte accesses
inside the surrounding loop. The theorem covers that emitted SSA. It
does not prove atomicity or equivalence under interference. Each affected
row records `byteLoops`. The input IR remains unchanged.

All 262 internal bodies from #1489 replay at their original SSA identities.
The current extraction retains 261 identical internal receipts. The
32-bit `arch/x86/boot/string.c` `strncmp` uses a GEP index width now
rejected at extraction. Its complete earlier declaration and replay
are in `retained.json` and excluded from the current totals.

**Successful completion.** [Heap certificates](production/heap.json) include
the entire emitted bodies, predicates, arguments and kernel proofs.
For Linux `lib/string.c` `strchrnul(x, 0)`, `Sentinel.terminated` requires an
initialized, private, non-poison byte span with its first zero at displacement
n. Each increment, including the last, must be defined without offset wrap.
The needle truncates to zero. Both comparisons are false on each of the n
nonzero bytes. The first zero takes the exit, which returns the current
pointer before the increment. `Sentinel.complete` proves a concrete word result
at that pointer in a budget of n + 3 block visits for every such span.

A witness uses bytes `[65,66,0,68,69,70,71,72]` in block 1. Replacing byte
2 by 88 falsifies the layout and makes five visits insufficient. Eleven
more functions in that unit have concrete initialized-memory return proofs
with a changed-result or failed-run check on the same mutation. These are
`strchr`, `strrchr`, `strnchr`, `strnchrnul`, `memchr`, `memscan`, `strcpy`,
`stpcpy`, `strcat`, `strcmp` and `strncmp`. The copy proofs check the output
bytes too. The two `strlen` proofs remain exit-only. None of these
conditional results is added to the unconditional counts.

**Executed calls.** [Full certificates](production/pairs.json) contain both
bodies, every call site, caller and callee tables, return types and the
complete Lean proofs. A prefix may end in a callee or resume through a
matched pop. The bound is C × (L + 2), where C is the caller limit and L
the maximum checked target limit. In `xattr_supports_user_prefix` the bound
covers both `strncmp` and the additional noncyclic call to `is_bad_inode`.
Only the cyclic pair counts. Cross-unit candidates require strong definitions
in the same Linux archive. Binding and return checks run on emitted SSA.
The historical `ip4_string` has a used pointer result, which the current
integer return check excludes.

There are 21 universal bounds and 15 concrete call-site witnesses.
[Trace.lean](production/Trace.lean) checks execution from a specified
cyclic instruction, callee entry, a real sequence of steps to a returned
word, transfer of that word to the destination when used, and one more
caller step. For a discarded result the emitted interface still accepts a
word. The six other bounds have no concrete return witness here. Call-site
registers, load replies and callee arguments are supplied explicitly.
These witnesses establish local execution. They do not prove reachability
of the supplied register state from caller entry, ABI argument transfer,
or hardware execution.

The universal prefix bound starts at caller entry. Two additional proofs
start at entry and apply that bound to the concrete prefix.
`tty_value_to_baud(8)` takes five steps to the site, then 14 callee steps,
push, pop and one resumed step for a total of 22. For an eight-byte
request, `prandom_bytes_state` takes four steps to the site, 38 callee
steps, push, pop and a resumed step for a total of 45.

The [cross-tab](production/cross-tab.json) joins both endpoints by unit and
symbol against every one of the 201 historical roots and their reachable
callees. Pair indices refer to the zero-based order in `pairs.json`.
The reconstruction uses the implementation of #1196 at `637ce749` on the
same IR (157 cross-unit roots, maximum limit 156). No new root is a
historical root. Four distinct cyclic targets occur among the descendants
of six historical roots.

**Shared invariants.** The [executable test](production/reuse.py) invokes
the Linux sweep on three production definitions. It checks a single
inference, Python object identity of the product and edge map across all
three consumers, and exact cut encodings in every proof. The [trace](production/reuse.json)
includes each incoming interval, its stable identifier, the returned
sweep counts, full proof text and per-property residual work. Dispatch
checks selector operands, stores check payloads, and step bounds check
edge credit and increasing singleton bands. The latter proof can split a
large reduction into segments while retaining the original table.

| Linux function | Self-edge register | Interval | Step limit |
| --- | --- | --- | ---: |
| `early_ioremap_setup` | `%6` | [1, 7] | 66 |
| `wait_bit_init` | `%6` | [1, 255] | 2,562 |
| `xz_crc32_init` | `%40` | [1, 255] | 10,754 |

On each function, replacing the back-edge interval with [1, 1] makes
all three Lean checks fail. All other cutpoints and the body stay fixed.

**Reproduction.** With both certificate modules built, run
`python3 tests/summary/production/replay.py` to audit the archived heap,
call and reuse proofs directly, including their negative tests. The full
inventory replay below also requires the IR.

Run from the repository root. Use a fresh output directory. IR filenames below each of
`busybox/`, `linux/` and `musl/` are flattened relative source paths with
a `.ll` suffix. The build directory contains the Linux compilation database
and `vmlinux.a`. Historical proposals use the specified commits in memory.
All Lean checks use the current implementation.

```sh
export LAKE_JOBS=1 LEAN_NUM_THREADS=1
p=tests/summary/production
python3 "$p/cycles.py" "$ir" "$out" --loop-visits 0
python3 "$p/history.py" internal "$ir" "$build" "$out/prior"
python3 "$p/cycles.py" "$ir" "$out/prior" --loop-visits 0 --phase check
python3 "$p/history.py" direct "$ir" "$build" "$out"
python3 "$p/heap.py" "$ir"
python3 "$p/pairs.py" "$ir" "$build"
python3 "$p/reuse.py" "$ir"
python3 "$p/report.py" "$out" "$out/prior" "$out/201.json" "$out/results.json"
```

### Explicit addresses and nested ranks for #1016

Run the zero-visit command below once per Clang 19.1.7 inventory. Count
one kernel-checked inductive receipt per (IR file, function). The two
comparison rows distinguish the published measurement from a fresh run
at its merge commit.

| Snapshot | Cyclic | Internal | Direct | Internal + direct | Returning | All inductive | Call-free cycles | Nested |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| musl 1.2.5 | 362 | 39 | 82 | 121 | 13 | 134 | 73 | 13 |
| BusyBox 1.37.0 | 224 | 29 | 38 | 67 | 7 | 74 | 42 | 5 |
| Linux 7.4 | 4,425 | 194 | 489 | 683 | 328 | 1,011 | 417 | 97 |
| Total | 5,011 | 262 | 609 | 871 | 348 | 1,219 | 532 | 115 |
| Replay at a7fc2dfc | 5,011 | 224 | 508 | 732 | 283 | 1,015 | 440 | 92 |
| Published #1422 | 5,011 | 224 | 479 | 703 | 277 | 980 | 434 | 85 |

The recursive allocation layout expansion in #1409 accounts for the
35 additional callers at the merge commit. Using the earlier allocation
resolver on the same IR excludes 3 musl, 3 BusyBox and 29 Linux bodies.
The remaining 980 emitted definitions match the replay by file, function
and SSA identity. All 1,015 pairs retain their proof category. Only the
three previously unsized musl bodies change SSA. No inductive receipt
uses an unsized placeholder.

**What the bounds cover.** Internal checks the entire emitted body.
The 270 additional call-free proofs establish cycle locality separately
from their caller budgets. Nested counts functions once regardless of
depth. Neither a caller budget nor a step bound proves memory safety,
a successful return, or execution time on a linked machine.

**Address arithmetic.** With `--step-only --loop-visits 0`, an open
cycle can retry with `explicitAddresses` in its plan. Extraction makes
constant global byte addresses and integer projections explicit at
their uses. On integral 64-bit layouts a positive single-index inbounds
GEP retains its pointer result only when the new unsigned offset exceeds
the old offset. The alternative is poison. The checker follows both
casts, the comparison and select, and requires a concrete old word.
An unchecked GEP can wrap. A load can repeat the same byte indefinitely.
Neither alone proves descent. A conditional sentinel proof still checks
the original compact body, separately from any expanded step bound.

**Concrete transfers.** For little-endian IR, constant byte stores of
one, two, four or eight bytes can use integer stores. A non-atomic,
non-volatile 128-bit integer vector copy can use two 64-bit accesses at
each original transfer site. All uses of a split load must be matching
stores. This accounts for each emitted step and changes access granularity.
It gives no atomicity or equivalence guarantee. Vector arithmetic and
unresolved operands remain excluded. In units with `returns_twice`,
the forward pass checks declarations, definitions and call-site
attribute groups before proposing locality. Unknown targets stay open.

### Address-dependent induction and direct execution for #1016

Use the zero-visit command below on the same Clang 19.1.7 inventories,
with `LAKE_JOBS=1` and `LEAN_NUM_THREADS=1`. The prior replay is the
comparison baseline. Each row counts distinct (IR file, function) pairs
with kernel-checked certificates and a successful AxiomGate audit.

| Snapshot | Cyclic | Internal | Direct | Internal + direct | Returning | All inductive | Call-free cycles | Nested |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| musl 1.2.5 | 362 | 27 | 41 | 68 | 13 | 81 | 45 | 6 |
| BusyBox 1.37.0 | 224 | 16 | 15 | 31 | 4 | 35 | 24 | 3 |
| Linux 7.4 | 4,425 | 181 | 423 | 604 | 260 | 864 | 365 | 76 |
| Total | 5,011 | 224 | 479 | 703 | 277 | 980 | 434 | 85 |
| Prior | 5,011 | 208 | 446 | 654 | 260 | 914 | 405 | 72 |

All 914 prior pairs remain. Internal requires the whole emitted body to
pass `Cutpoint.internalBody`. The call-free cycle column adds 210 callers
with a separate `LocalCycles` proof. The nested column includes 17 internal,
43 direct and 25 returning proofs. Three internal musl functions contain
unsized access placeholders (`wmemcpy`, `__procfdname`, `__dn_expand`).
Excluding them leaves 221 internal, 700 comparable, 977 total, 431 with
call-free cycles and 84 nested. The same exclusion previously left 207
internal. A step bound permits faults and gives no memory safety guarantee.

The new rules follow concrete operands backwards from executed addresses
and branch conditions, including GEP indices and the condition of a
select. They never require an unused select arm. The checker distinguishes
a signed no-overflow step observed on another edge, a contracting unsigned
division, and a unit step towards a stable word modulo its width. None of
these rules assumes that an arbitrary sequence of loads eventually changes.

Of 462 internal cyclic bodies remaining after the extractor exclusions,
238 are still open. Classify each by the first matching pattern in a
cyclic component without a proposed rank. In 95, an add, subtract, shift
or unsigned division has a phi result as its left operand. Another 118
use a phi result as a GEP base. The remaining 25 have neither pattern.
This profile describes the remaining search space.

**Loaded termination.** Two separate Linux `strlen` bodies in
`arch/x86/boot/compressed/string.c` and `lib/string.c` have a `Sentinel`
receipt. For an initialized, unpoisoned private span with its first zero
at offset n, replay reaches the exit after n + 2 block visits including
entry. The increment also runs on the final byte, so the layout must
allow that additional address without wrapping. These conditional
results add nothing to the unconditional counts above.

**Executed calls.** Three Linux direct callers also have a `Transitive`
receipt. Each binds all external calls to one in-unit body, with a call
inside a cyclic component. The bound covers every prefix, including
prefixes ending inside the callee. For caller limit C and callee limit L, the bound is C × (L + 2),
allowing for a push and a pop on each invocation.

| Caller | Callee | Callee limit | Combined limit |
| --- | --- | ---: | ---: |
| `prandom_bytes_state` | `prandom_u32_state` | 38 | 13281655733070877165320 |
| `ip4_string` | `put_dec_trunc8` | 47 | 9038904612112138508514 |
| `__next_mem_range_rev` | `should_skip_region` | 38 | 313059777567263386470421791813342309915960 |

A separate kernel check witnessed a 101-step prefix of `prandom_bytes_state`
with an eight-byte request, zero-initialized private blocks of 16 and 12
bytes, and two completed 38-step calls. The 23 caller steps include the
two calls, with two more steps for pops.

The execution relation is at the SSA effect interface. It quantifies
over callee inputs and propagates the return response. It does not
establish binary linkage, ABI argument transfer or a bound on the linked
hardware machine. Root overlap with the 201 direct-call step bounds is
zero. Their search excludes every cyclic CFG, and `callees.step_calls`
rejected each of these roots. Keep the two theorem families separate.

**Shared analysis.** The Linux sweep passes one `ReducedProduct` per
function to selector, store and loop proposals. When a step proof admits
short argument lists, the weaker entry facts get a separate fixed point
if needed. Conditional selector proofs retain the backward slice for
load and call contracts. On 16,979 Linux functions, three used one
inference and four incoming cuts each across all three properties
(`xz_crc32_init`, `wait_bit_init`, `early_ioremap_setup`). Linear ranks
use the reachable labels and check every edge independently. Interval
ranks also embed the cut environments. `test_shared_cuts` checks object
identity, one fixed point, the emitted interval rows and both replays.

### Zero-visit loop replay for #1016

Run once per snapshot on the same three Clang 19.1.7 IR inventories
as #1136. Use a fresh JSON path for each run.

```sh
export LAKE_JOBS=1 LEAN_NUM_THREADS=1
lake build Solver.Certificate.LoopBound Solver.Certificate.InductiveBound
python3 solver/flow/solve.py --work-dir "$IR" \
    --step-only --loop-visits 0 --cutpoints "$OUT.json"
```

Count unique (IR file, function) pairs with an `induction` plan in the
adjacent JSONL file. An entry is written only after kernel replay and
AxiomGate. The denominator includes all cyclic functions, even those
rejected before search.

The first comparison uses the same two proof categories as #1136.
`Internal` requires `LoopBound.Verified` for the entire function.
`Direct` requires `LoopBound.Responding` for a caller with named calls.
The nested column gives internal + direct, already included in the total.

| Snapshot | Cyclic | Internal | Direct | Combined | Nested now | Pointer distance |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| musl 1.2.5 | 362 | 15 → 22 | 27 → 35 | 42 → 57 | 1 + 2 | 0 |
| BusyBox 1.37.0 | 224 | 4 → 13 | 2 → 12 | 6 → 25 | 2 + 1 | 2 |
| Linux 7.4 | 4,425 | 107 → 173 | 287 → 399 | 394 → 572 | 13 + 34 | 0 |
| Total | 5,011 | 126 → 208 | 316 → 446 | 442 → 654 | 16 + 37 | 2 |

These categories cover 13.05% of cyclic functions. The whole-function
internal count is 4.15%, 42 short of 250. The two byte walks are internal
and use the pointer distance itself for progress. Each has a conservative
limit of 276701161105643274259 steps. An arbitrary sentinel load supplies
no such distance. As in #1136 one musl receipt includes an unsized
access placeholder. Excluding it gives 207 internal and 653 combined
in the original categories.

The full report also includes the disjoint `Returning` category from
#1145 for indirect calls or inline assembly. Its theorem is
`LoopBound.VerifiedReturning` on the returning-call machine. Neither
caller theorem charges callee work or guarantees a return. An arbitrary
reply cannot invalidate the caller's step bound. This does not verify
assembly behavior. For the full totals, `Responding = Direct + Returning`
and `Inductive = Internal + Responding`. The nested column gives the
disjoint internal + caller-only counts.

| Snapshot | Returning | Caller-only | All inductive | Nested returning | All nested |
| --- | ---: | ---: | ---: | ---: | ---: |
| musl | 10 | 45 | 67 | 2 | 1 + 4 |
| BusyBox | 4 | 16 | 29 | 0 | 2 + 1 |
| Linux | 246 | 645 | 818 | 17 | 13 + 51 |
| Total | 260 | 706 | 914 (18.24%) | 19 | 16 + 56 |

**Where calls occur.** A caller can still have entirely internal loops.
`OutsideOnly` counts caller proofs with a second theorem, `LocalCycles`.
Every CFG edge preserves or lowers a component number and every edge
leaving a block with an external call strictly lowers it. Such a block
cannot lie on a cycle. This covers even unreachable cycles. Adding these
proofs to `Internal` answers the loop-local question. They remain
caller-only for the whole-function comparison.

| Snapshot | Outside only (direct + returning) | No external calls in cycles | Calls in cycles | Nested without + with calls in cycles |
| --- | ---: | ---: | ---: | ---: |
| musl | 12 + 3 | 37 | 30 | 2 + 3 |
| BusyBox | 6 + 1 | 20 | 9 | 3 + 0 |
| Linux | 113 + 62 | 348 | 470 | 17 + 47 |
| Total | 131 + 66 | 405 | 509 | 22 + 50 |

For the original two categories alone, 339 have call-free cycles and
315 have a call in a cycle. The nested split on this basis is 18 + 35.

**Baseline reconciliation.** The current checker replayed all 442
inductive plans from the historical extractor and proposer at `b8658368`
against their original emitted functions. Of the 316 direct callers, 94
also passed the locality test. That gives 220 with call-free cycles and
222 with calls in cycles under the historical classification. The 31
nested receipts split as 11 internal and 20 direct, or 12 with call-free
cycles and 19 with calls in cycles.

Matching by (IR file, function), the two original categories retain 432
functions and gain 222. All 126 internal proofs remain internal. Six
former direct callers now qualify as internal. Ten former direct callers
(one musl and nine Linux) now emit `Instr.extram` for an unresolved
alloca type and earn no credit. The comparison includes upstream changes
to extraction and lifetime markers through `523a60f0`.

**Initial rejection profile.** At `63309b96`, 345 of 471 cyclic functions
classified as internal lacked an inductive receipt. This diagnostic
snapshot predates the lifetime marker change. Grouping by the first
matching row gives the following disjoint counts. The last rows describe
instructions in the remaining cyclic component, without assuming that
any of them proves progress.

| First exclusion or shape | musl | BusyBox | Linux | Total |
| --- | ---: | ---: | ---: | ---: |
| Extra instruction | 2 | 0 | 5 | 7 |
| Unsupported operand | 0 | 0 | 13 | 13 |
| Unsized access | 3 | 0 | 0 | 3 |
| Switch | 5 | 8 | 50 | 63 |
| Multiple cyclic components | 6 | 3 | 33 | 42 |
| No phi | 0 | 0 | 4 | 4 |
| Add | 6 | 9 | 108 | 123 |
| GEP | 5 | 11 | 70 | 86 |
| Shift | 0 | 0 | 1 | 1 |
| Other | 0 | 2 | 1 | 3 |

### Earlier zero-visit replay for #1016 at `b8658368`

Run the following once per IR directory at `edb352b5` and again with the
new checker, using distinct output paths. These snapshots use Clang
19.1.7 and the minimal x86-64 Linux build.

```sh
LEAN_NUM_THREADS=1 lake build Solver.Certificate.LoopBound Solver.Certificate.InductiveBound
LEAN_NUM_THREADS=1 python3 solver/flow/solve.py --work-dir "$IR" \
    --step-only --loop-visits 0 --cutpoints "$OUT.json"
```

The denominator counts each (IR file, function) with a cyclic CFG
component once, including self-edges, unsupported instructions and
unreachable cycles. Classification precedes filtering. The numerator
requires a kernel proof and AxiomGate audit of the emitted function. Count
JSONL rows with an `induction` field in either plan. An inner and outer
loop in one function contribute one receipt.

* `StepBound` retains the internal-body requirement of `LoopBound.Verified`.
  The table counts just its inductive rows. Acyclic receipts are excluded.
* `CallerBound` proves `LoopBound.Responding` for named calls. Every response,
  including poison or a fault, is covered by `Within`. The caller pays one
  step for the call. The bound excludes work inside callees and makes no
  assumption that a callee terminates. Assembly, indirect calls and
  unresolved operands do not qualify for this extension.
* Both prove the same selected-CPU caller budget. The `Loops` summary
  reports their disjoint counts as `Internal` and `Responding`. `Inductive`
  sums them. `Nested` is a subset. The ordinary `StepBound` property totals
  remain separate from the direct-call results.

| Snapshot | IR files | Extracted | Cyclic | Before internal | After internal | Direct callers | All inductive / cyclic | Nested |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| musl 1.2.5 | 1,317 | 1,843 | 362 | 14 (3.87%) | 15 (4.14%) | 27 | 42/362 (11.60%) | 1 |
| BusyBox 1.37.0 | 148 | 676 | 224 | 4 (1.79%) | 4 (1.79%) | 2 | 6/224 (2.68%) | 0 |
| Linux 7.4 | 773 | 16,979 | 4,425 | 96 (2.17%) | 107 (2.42%) | 287 | 394/4,425 (8.90%) | 30 |
| Total | 2,238 | 19,498 | 5,011 | 114 (2.27%) | 126 (2.51%) | 316 | 442/5,011 (8.82%) | 31 |

All 114 baseline inductive receipts replayed again. The earlier 117
figure includes three more Linux functions than this baseline. At
`edb352b5` the Linux search proposed 99 and the existing unsupported-value
filter excluded three before replay. Of the 31 nested proofs, 11 are
internal and 20 are direct callers. The three new sweeps took 28, 4 and
223 seconds respectively in one single-threaded run.

The existing internal checker accepts one musl receipt containing an
unsized access placeholder in both runs. This is a bound on emitted SSA.
It gives no evidence about the width of the original access.

The table below groups functions lacking an inductive receipt, before
and after, using the first matching column from left to right. Unresolved
covers emitted extra instructions, unsupported operands and unsized
accesses. Control covers switch, invoke and callbr. The last column
includes local recurrences for which search found no complete ranking.

| Snapshot | Unresolved | Control | Inline assembly | Indirect calls | Other direct calls | Remaining local |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| musl | 89 → 89 | 63 → 63 | 44 → 44 | 21 → 21 | 114 → 87 | 17 → 16 |
| BusyBox | 20 → 20 | 48 → 48 | 12 → 12 | 7 → 7 | 108 → 106 | 25 → 25 |
| Linux | 1,292 → 1,292 | 518 → 518 | 933 → 933 | 197 → 197 | 1,162 → 875 | 227 → 216 |

### Earlier release comparison for #1087

Use the same Clang 19.1.7 IR for each pair of runs. The Linux snapshot
uses the x86-64 minimal build. Run once per IR directory and budget
with distinct output names. The property filter keeps unrelated
selector and store obligations out of this measurement.

```sh
for visits in 0 384; do
    LEAN_NUM_THREADS=1 python3 solver/flow/solve.py --work-dir "$IR" \
        --step-only --loop-visits "$visits" --cutpoints "$OUT-$visits.json"
done
```

To reproduce the baseline on `95bb6780`, which predates the filter,
use its original solver and replay with the same property projection.

```sh
PYTHONPATH=solver/flow LEAN_NUM_THREADS=1 python3 - "$IR" "$OUT" <<'PYTHON'
from pathlib import Path
import sys
import forward

def steps(fn, loop_visits):
    step = forward.solve(fn, loop_visits=loop_visits).get("StepBound")
    return {"StepBound": step} if step else {}

forward.search = steps
for visits in (0, 384):
    forward.replay(Path(sys.argv[1]), None, Path(f"{sys.argv[2]}-{visits}.json"),
                   loop_visits=visits)
PYTHON
```

Count audited JSONL receipts by translation unit and function name.
The first two result columns give StepBound `ClosedForProperty`.
The last counts only functions with `plans.StepBound.induction` at
zero visits. A function with several ranked headers counts once.

| Snapshot | IR files | Extracted | Cyclic | 0 visits | 384 visits | By induction |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| musl 1.2.5 | 1,317 | 1,843 | 362 | 248 → 261 | 250 → 262 | 1 → 14 |
| BusyBox 1.37.0 | 148 | 676 | 224 | 25 → 27 | 28 → 29 | 2 → 4 |
| Linux 7.4 | 773 | 16,979 | 4,425 | 2,143 → 2,242 | 2,161 → 2,247 | 0 → 99 |

All prior step receipts remain covered. Of 114 new inductive proofs,
77 cover a multi-block loop and 15 replace a bounded search at 384
visits. The original contracting proofs for `l64a`, `smart_ulltoa4`
and `smart_ulltoa5` retain their limits.

## Invariants and returns

Each incoming edge carries a sparse map of defined registers with optional
inclusive word intervals. Unlisted registers may be poison. A missing edge
represents bottom. The initial edge has an empty predecessor. Search widens
on non-increasing edges in block order and then narrows. Lean checks the
resulting maps. An empty cut list in a summary row instead asks Lean to
check the parameter invariant at every block without a phi snapshot. This
saves repeated edge lookups on large switches.

Leading phi operands read one predecessor snapshot. Replay reduces masks,
signed ranges and packed pointer displacements to unsigned bounds and can
refine both edges of an unsigned comparison. Arithmetic checks include
shift counts, wrap flags, nonzero divisors and signed division overflow.
For `udiv exact` and `sdiv exact`, replay also proves zero remainder when
the dividend is zero, the divisor is a unit (1 or signed −1), or both
operands are constants and the divisor divides the dividend. Other cases
remain inconclusive, even if both dividend endpoints are divisible.

For signed and unsigned `llvm.*.with.overflow` addition, subtraction and
multiplication, both inputs must be defined words. Even on overflow,
field 0 lies in `[0, 2^w - 1]` for the positive operand width `w` and
field 1 lies in `[0, 1]`. The checker keeps the pair name and width in
`Reduced.State.source` through consecutive `extractvalue` instructions in
the same block. Only projections from that pair yield scalar bounds.
At a block entry, `Reduced.start` uses the predecessor snapshot instead.
Run `python3 tests/summary/overflow_pair.py` to replay a branch on the
flag and a caller using the returned low bits.

For unsigned division, replay divides the smallest dividend by the largest
divisor for the lower bound and the largest dividend by the smallest divisor
for the upper bound. A remainder is at most the dividend and strictly below
the divisor. If the entire dividend interval lies below every divisor,
the remainder keeps that interval. In `calls.ll`, `quotient` returns a value
in [1, 31]. Its caller uses that value as a shift count and its remainder
modulo 32 as a nonzero divisor. The separate `remainder` function returns
a value in [0, 31], enough to justify a shift even for an arbitrary dividend.

For arithmetic right shifts, replay chooses the shift count for each
unsigned endpoint independently. Larger counts move nonnegative words
toward zero and negative words toward minus one. For example, shifting
the eight-bit interval `[124,131]` by one or two places gives unsigned
bounds `[31,224]`. Both extremes use a shift of two. The checker still
requires every count to be below the width and leaves `ashr exact`
unproved. Run `python3 tests/summary/ashr.py` to check all legal interval
pairs at widths one through five and replay the call certificates.

For AND, OR and XOR, the bits above the highest difference between
interval endpoints are fixed. Every lower bit may vary, even if the
endpoints agree on it. AND intersects the required and possible masks
and caps the result at both input upper bounds. Plain OR unions each
pair of masks and keeps both input lower bounds. If the possible masks
are disjoint and the upper sum fits, replay uses the tighter sum of
intervals for either OR form. Overlap leaves `or disjoint` unproved.

XOR fixes each bit where both inputs are fixed. For example, XOR of
`[12,15]` and `[10,11]` cancels bit 3 and keeps bit 2 set, yielding
`[4,7]`. The caller can use that result as both an eight-bit shift count
and a nonzero divisor. Run `python3 tests/summary/bitwise.py` to replay
all three operations across calls and reject stale return bounds,
poison operands and a false disjointness promise.

Search first tries arbitrary external replies. When a selector needs a call
result, the solver checks the scalar ABI, layout and linkage, then includes
the actual definitions used by the proof. A flat effect name must resolve
consistently across the included bodies. The report's `dependencies` are
zero-based indices into `functions`. Each certificate digest covers the
generated declaration and proof text, including the transitive table.

A callee can establish a bound on every successful return even when one of
its own selectors is unproved. Only a row checking its own selectors can
earn dispatch credit. The recursive rule uses `Solver.CallGraph.bottomUp`.
A lower rank supplies a complete proof. At the same rank only a strictly
shorter execution can supply a result. A higher rank gives no value fact.

## Callback arguments and borrowed fields

The default `klean-solve flow scc --work-dir IR --json graph.json --out-lean replay.lean`
and its `--memory` variant join the direct callers of local and hidden definitions.
The analysis follows pointer parameters through wrappers, recursive forwarding,
phi nodes and selects. A null input needs a matching default selection. Unknown
arms, missing callers, address taking and incompatible signatures keep the
whole site open. Use `--closed-dso` only when the snapshot includes **every**
caller of its `dso_local` definitions. That linkage alone does not imply a
closed caller set. The report records this premise as `stats.assumes_closed_dso`.

A callback stored in an entry allocation needs a dominating initializer.
A recursive call can pass the same record and update disjoint bytes.
If a callback receives the record, every possible destination for that
argument must be a local, non-capturing reader. Escapes or even one byte
of overlap keep the site open.

A separate case covers a null-initialized local or hidden pointer with
one direct installation. Every incoming edge to the call block must test
that the loaded register is non-null. A second store, unknown use or
publication invalidates the proposal. The machine projection must justify
that every step preserves the observation or installs that exact relocation.

`stats.callback_sites` is a subset of `resolved_indirect`. For each such site
`callback_ports` lists pairs of input count and parent indices, starting with
the called value at port zero. Consecutive slices of `callback_inputs` give
each port's inputs in table order. Direct arguments identify the supplying
call. Fields record the allocation, offset, extent, initializer and separate
writes. Guarded installations record the slot and tests.

`ObjectFrame.route` proves that each finite forwarding path originates at
one of the checked inputs. It uses `ObjectFrame.discharge` on the same table
as the SCC graph. Table indices enumerate alternatives across invocations.
Binding actual edges, guards, address decoding and machine steps (including
interference) to this projection remains an obligation. These counts give
no linked execution or return-range credit.

## Indirect return ranges

`klean-solve flow scc --dispatch` also checks callers that need results
from immutable callback tables. Each indirect SSA register gets a separate
interval spanning every candidate's successful returns. Lean checks that
the interface covers every target and that the caller's cutpoints hold
after the response crosses the 64-bit effect interface. Each invocation
can select a different target.

The JSON field `symbolic_dispatch.return_ranges` records the bounds before
conversion, keyed by register. A null upper bound means any defined word.
These callers count separately from `dispatch.ClosedForProperty`. The proof
uses symbolic imports and leaves physical table binding open.

Run `python3 -m unittest tests/callgraph/test_indirect_targets.py` to replay
a divisor in [1, 32] and a shift count in [0, 31] in the same caller. The
test also checks zero, excessive shifts, poison and mutable alternatives.

## Scope of the count

Each counted function contains a conditional branch or switch. An audited
`Reduced.Certified` proof supplies both of the following results.

* `Dispatch.Verified fn false` proves selector definedness on the emitted
  SSA hardware machine for a selected CPU entering with word parameters.
  This machine has no external call handler.
* `Reduced.Prefix` additionally covers returning calls on the supplied
  SSA table. A callee starts with arbitrary word arguments. Its actual
  result crosses the 64-bit effect interface. Unknown calls admit any
  reply, including poison. The `arbitrary_results` flag identifies proofs
  containing scalar placeholders, inline assembly or indirect calls.
  The prefix proof also permits these instructions to resume with an
  arbitrary scalar result. It makes no claim about their implementation.

Loads supply no definedness fact. A syntactic stack slot does not establish
private block ownership, and a constant declaration does not constrain
physical memory under arbitrary address bindings. The proofs allow earlier
faults and do not establish termination, memory safety, link resolution,
source correspondence or execution of linked bytes.

The tests include a simultaneous phi swap, widening and narrowing, a
three-body call chain, nonzero pointer returns, mutually recursive calls
and stale certificates replayed against altered definitions.

## Pointer comparisons

The scalar evaluator compares packed block and byte offset for pointer
equality. Within one block it uses the signed or unsigned 64-bit offset
order. Across blocks the embedding supplies `Rt.ptrOrder`. The default
`false` is one replay choice and gives no evidence about address order.
The selector proof covers both outcomes. Only integer comparisons against
a literal can tighten the outgoing unsigned bounds.

Standalone replay assigns each global name a symbolic nonzero pointer.
`Rt.globalAddr` can supply actual bindings, including aliases or a null
weak reference. The forward checker treats a global as an arbitrary
defined word. Unsupported pointer expressions, non-integral address
spaces and explicitly non-64-bit pointer layouts remain open.

## Unsigned guards

When a branch uses the immediately preceding `icmp ult` result, replay
checks that the compared register already fits the integer width. It
masks the literal to that width. For a threshold `k`, the true edge
implies `x < k` and the false edge implies `x ≥ k`. An infeasible edge
keeps a singleton at the nearest endpoint. If both edges have the same
destination, its cut must cover both outcomes.

Run `python3 tests/summary/guard_bounds.py` to replay a shift and division
on opposite paths and a caller whose divisor comes from a phi. Comparing
with `i8 -8` gives the false edge a lower bound of 248. The fallback value
250 keeps the joined return interval within [248, 255].

## Pointer values across SSA choices

`choices.ll` exercises pointer literals in both branches of a selection,
predecessor-specific phi inputs and a nested return summary. An integral
64-bit pointer literal is first read at its source integer width, then
zero-extended or truncated. The same conversion applies to comparisons,
freezes, cast operands and GEP bases. An unsupported pointer expression
in a value alternative yields poison in replay. This keeps an unknown
address from silently taking the null path.

A defined condition with a known truth value requires only the selected
arm to be defined. Otherwise the checker requires both arms and joins
their full word intervals. Freezing a defined word preserves its bounds.
Freezing poison or undef provides a defined word with no bound. For
example, the two possible results in `choose_address` give a caller
the interval [3, 7] through a freeze and a call. The caller needs both
endpoints to justify its shift and remainder. The tests replay the same
certificates after changing either bound or introducing poison.

## Subtraction across calls

For masked intervals `[a,b]` and `[c,d]`, subtraction yields `[a-d,b-c]`
when `d ≤ a`. When `b < c`, every pair borrows, so replay adds the word
modulus to both differences. Otherwise the result can include both zero
and the maximum word. Replay then retains only definedness. In all cases
the existing checks for `nuw` and `nsw` must succeed.

The summary checks include `subtraction.ll`. Run
`python3 tests/summary/subtraction.py` to isolate the shift, division and
mixed-borrow callers and the rejected return promises and body mutations.

## Integer minimum and maximum

Replay masks both operands at the intrinsic width. For `llvm.smin` and
`llvm.smax` it takes the minimum or maximum of the signed endpoints and
intersects the result with the signed range of that width. A negative
interval maps back to the upper half of the word range. An interval
covering negative values and zero needs the full unsigned range.

Run `python3 tests/summary/extrema.py` to check both signed and unsigned
clamps. The signed byte caller needs a lower bound of 1 for division and
an upper bound of 7 for shifting. The negative clamp returns words in
[240, 252], representing signed values from -16 through -4.

Run `python3 tests/summary/negative_max.py` to check signed maximum on a
wholly negative span. A masked offset becomes [-8, -1] and the signed
floor minus four clamps it to [-4, -1], encoded as [252, 255], which is
the exact unsigned interval the replay table promises. Subtracting 251 gives
a shift count and divisor in [1, 4]. The script also checks all unsigned
intervals and constants at widths two through five against signed maximum
and checks the sign boundary at byte and word widths. For a full byte
with a floor of four, signed maximum yields [4, 127]. Switching to
unsigned maximum invalidates that table and yields [4, 255].
