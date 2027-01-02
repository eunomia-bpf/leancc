#!/usr/bin/env python3
"""Incremental Klean.Flow checks and source-qualified call graph export.

After lake build, supply a current snapshot of Clang .ll files, for example:

  python3 solver/flow/cache.py --work-dir /tmp/ir --cache /tmp/flow.sqlite \
      --graph-jsonl /tmp/graph.jsonl --jobs 2

Unit reuse requires identical input bytes. For changed units, each ir_hash
covers the target, function text, referenced type layouts, numbered metadata
and attribute groups in local order. It ignores comments, debug records and
source locations. It does not cover global variable definitions.
Proof reuse also requires matching checker, source, callee contracts and
exact Flow inputs.

The snapshot is authoritative. Use a dedicated directory containing only
current units. Paths relative to it distinguish duplicate source basenames.
With --build-dir use only the C units from compile_commands.json, identified
by source path. Regenerate stale IR before running either mode.
--graph-only needs no Lean installation. Each JSON line includes one function,
even for leaves. Indirect calls are grouped by operand and optional !callees
list. Candidate symbols use the same visibility and invalidation rules as
direct calls. Their contracts do not supply Flow actions at indirect sites.
Unresolved calls (including aliases) and ambiguous symbols remain explicit.
--specs accepts a JSON object mapping external symbols to contract revisions.
--pack selects TOML rules for direct calls, assembly globals and EnvSpec.Asm kinds
to assign resource effects. Without a pack no call effects are inferred.
See tests/extractor/README.md. Pack
contracts default to empty entry and exit states.
Lean processes share a 6656 MiB allocation budget. Use --jobs 1 to give a
large obligation the whole budget on retry.

The database is a trusted local build cache. A hit reports a previous Lean
check and AxiomGate audit of the same local CFG obligation. It is not proof
of link resolution, callee correctness or interprocedural safety. Candidate
interfaces drive invalidation. Failed batches are rechecked per function,
with one exclusive retry for a singleton that failed under a shared budget.
A successful replay means all candidates passed. Inspect status counts for
unsupported functions and inconclusive invariants.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import closing, nullcontext
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import fcntl

import summary
import pack
from summary import digest

ROOT = Path(__file__).resolve().parents[2]


def fingerprint(paths):
    return digest([hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in paths])


def inputs(work, build):
    if build is None:
        for path in sorted(work.rglob("*.ll")):
            yield path.relative_to(work).as_posix(), path
        return
    # Match the extractor's naming and fail on flattened path collisions.
    paths = {}
    for entry in json.loads((build / "compile_commands.json").read_text()):
        source = entry["file"]
        if source.endswith(".c"):
            path = Path(summary.extract.ll_path(work, entry))
            if path in paths:
                raise ValueError(f"nonunique IR path for {paths[path]} and {source}")
            paths[path] = source
    for path, source in sorted(paths.items()):
        yield source, path


def packed_key(key, selectors, rules):
    return digest([key, rules.get(("target", "conventions"), {}),
                   [(s, summary.lookup(tuple(s), rules)) for s in selectors]])


def index(db, inputs, stats, rules=None):
    """Cache compact records per TU. Rebuild visibility from live units only."""
    rules = rules or {}
    db.executescript("""
        CREATE TABLE IF NOT EXISTS units (id TEXT PRIMARY KEY, records TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS checked (id TEXT PRIMARY KEY);
        CREATE TABLE IF NOT EXISTS selectors (id TEXT PRIMARY KEY, names TEXT NOT NULL);
    """)
    version = fingerprint([summary.__file__, summary.extract.__file__,
                           summary.flow.__file__, pack.__file__])
    units = {}
    public = defaultdict(list)
    for unit, path in inputs:
        data = path.read_bytes()
        if not data:
            raise ValueError(f"empty unit: {unit}")
        ir = digest([version, hashlib.sha256(data).hexdigest()])
        # Selectors depend only on the IR and parser, including sites
        # that have no rule in the current pack.
        names = db.execute("SELECT names FROM selectors WHERE id=?", (ir,)).fetchone()
        key = packed_key(ir, json.loads(names[0]), rules) if names else None
        hit = db.execute("SELECT records FROM units WHERE id=?", (key,)).fetchone()
        if hit:
            records = json.loads(hit[0])
            stats["unit_hits"] += 1
        else:
            selectors = set()
            records = list(summary.summarize(data.decode(), rules, selectors))
            if len({r["name"] for r in records}) != len(records):
                raise ValueError(f"duplicate function in {unit}")
            with db:
                names = sorted(selectors)
                key = packed_key(ir, names, rules)
                db.execute("INSERT OR IGNORE INTO selectors VALUES (?,?)", (ir, json.dumps(names)))
                db.execute("INSERT OR IGNORE INTO units VALUES (?,?)", (key, json.dumps(records)))
        units[unit] = key
        stats["units"] += 1
        for row in records:
            if not row["local"]:
                public[row["name"]].append(
                    (unit, row["spec_hash"], row.get("contract_origin", "assumed")))
        del records, data, hit
    if not units:
        raise ValueError("no input units")
    return units, public


def dependencies(calls, local, public, specs):
    def resolve(name):
        targets = local.get(name) or public.get(name, [])
        if not targets:
            kind = "external"
        elif len(targets) > 1:
            kind = "ambiguous"
        else:
            kind = "direct"
        # ADR-008: a caller may trust a callee interface only as `assumed`
        # unless that exact target's own certificate discharged it.
        origin = (targets[0][2] if kind == "direct"
                  and len(targets[0]) > 2 else "assumed")
        return dict(callee=name, kind=kind, targets=[unit for unit, *_ in targets],
                    contract_origin=origin,
                    spec_hash=digest([kind, targets, origin,
                                      specs.get(name) if not targets else None]))

    for (name, operand, names), count in calls:
        if name is not None:
            yield dict(count=count, **resolve(name))
            continue
        # Metadata describes alternatives, not additional call instructions.
        # Preserve the distinction between no known set and an empty set.
        candidates = None if names is None else [
            resolve(n) if n is not None else None for n in names]
        yield dict(callee=None, count=count, kind="indirect", targets=[], operand=operand,
                   candidates=candidates, spec_hash=digest(["indirect", operand, candidates]))


def misses(db, units, public, specs, checker, graph, stats):
    for unit, key in units.items():
        records = json.loads(db.execute("SELECT records FROM units WHERE id=?", (key,)).fetchone()[0])
        local = {r["name"]: [(unit, r["spec_hash"], r.get("contract_origin", "assumed"))]
                 for r in records if r["local"]}
        for row in records:
            proof = row.pop("proof")
            edges = list(dependencies(row.pop("calls"), local, public, specs))
            stats["functions"] += 1
            stats[row["status"]] += 1
            for edge in edges:
                stats[edge["kind"] + "_calls"] += edge["count"]
            if graph:
                contract = dict(entry=proof[2], exit=proof[3]) if proof else None
                print(json.dumps(dict(unit=unit, calls=edges, contract=contract, **row)), file=graph)
            if proof is None or checker is None:
                continue
            # Identity is independent of shard order, size and other functions.
            # Bind the exact Flow inputs too, even if the IR parser changes.
            callee_specs = [(e["callee"], e["spec_hash"]) for e in edges]
            receipt = digest([checker, unit, row["ir_hash"], callee_specs, proof])
            if db.execute("SELECT 1 FROM checked WHERE id=?", (receipt,)).fetchone():
                stats["hits"] += 1
            else:
                yield receipt, unit, row["name"], proof


def shards(items, size):
    chunk = []
    for item in items:
        chunk.append(item)
        if len(chunk) == size:
            yield chunk
            chunk = []
    if chunk:
        yield chunk


LIB = ROOT / ".lake/build/lib/lean"
HEADER = "import EnvSpec.Flow\nopen Klean.Flow\nset_option maxRecDepth 100000\n"


def flow_id():
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    checker = fingerprint([summary.__file__, ROOT / "solver/Solver/Flow.lean", LIB / "Solver/Flow.olean",
                           ROOT / "Klean/Flow.lean", LIB / "Klean/Flow.olean",
                           ROOT / "EnvSpec/Flow.lean", LIB / "EnvSpec/Flow.olean"])
    return digest([version, HEADER, checker])


SCAN_HEADER = "import EnvSpec.FlowScan\n" + HEADER


def checker_id():
    scan = fingerprint([ROOT / "EnvSpec/FlowScan.lean", LIB / "EnvSpec/FlowScan.olean"])
    return digest([flow_id(), SCAN_HEADER, scan])


def verify(chunk, memory):
    code = SCAN_HEADER + "".join(summary.render_scan(i, item[3]) for i, item in enumerate(chunk))
    # Each subprocess loads the Lean environment. Bound both its heap and
    # concurrency, feed stdin directly and leave no generated modules behind.
    run_lean(code, len(chunk), memory)


def run_lean(code, count, memory, libs=()):
    audited = AUDIT_IMPORT + code + AUDIT.format(count)
    subprocess.run(["lean", "-j1", f"-M{memory}", "--stdin"], input=audited, text=True,
                   stdout=sys.stderr, env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (LIB, *libs)))),
                   cwd=ROOT, check=True)


def run_locked(code, count, memory, guard=None, libs=()):
    """Run one Lean batch under the shared process lock, if one is given."""
    if guard is None:
        return run_lean(code, count, memory, libs)
    fcntl.flock(guard, fcntl.LOCK_EX)
    try:
        return run_lean(code, count, memory, libs)
    finally:
        fcntl.flock(guard, fcntl.LOCK_UN)


AUDIT_IMPORT = "import Klean.AxiomGate\n"
AUDIT = """
run_cmd do
  let env ← Lean.getEnv
  for i in [:{}] do
    let name := Lean.Name.mkSimple s!"cert_{{i}}"
    let some (.thmInfo _) := env.find? name
      | throwError "missing certificate {{name}}"
    unless Klean.constantOk env name do
      throwError "AxiomGate rejected {{name}}"
"""


def audited_checker_id():
    gate = fingerprint([ROOT / "solver/Solver/AxiomGate.lean", LIB / "Solver/AxiomGate.olean",
                        summary.flow.__file__])
    return digest([checker_id(), AUDIT_IMPORT, AUDIT, gate])


MEMORY_MIB = 6656


def check_shards(db, chunks, jobs, stats):
    """Drain on failure so exclusive retries never overlap another Lean run."""
    def collect(pending, drain=False):
        failed = []
        while pending:
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for task in done:
                chunk = pending.pop(task)
                try:
                    task.result()
                except subprocess.CalledProcessError:
                    failed.append(chunk)
                    continue
                with db:
                    db.executemany("INSERT OR IGNORE INTO checked VALUES (?)",
                                   ((item[0],) for item in chunk))
                stats["checked"] += len(chunk)
            if not drain and not failed:
                break
        return failed

    def run(chunks, slots, retry=False):
        pending = {}
        for chunk in chunks:
            pending[pool.submit(verify, chunk, MEMORY_MIB // slots)] = chunk
            stats["shards"] += 1
            if retry:
                stats["retry_shards"] += 1
            if len(pending) == slots:
                yield from collect(pending)
        yield from collect(pending, drain=True)

    def isolate():
        for chunk in run(chunks, jobs):
            # No receipts from a failed batch, even for declarations before
            # the error. Each retry must independently pass the entire audit.
            if len(chunk) == 1:
                yield chunk
            else:
                yield from run(([item] for item in chunk), jobs, retry=True)

    with ThreadPoolExecutor(jobs) as pool:
        failed = isolate()
        if jobs > 1:
            failed = run(failed, 1, retry=True)
        for single in failed:
            _, unit, name, _ = single[0]
            stats["failed_shards"] += 1
            print(f"unchecked cert_0: {unit} {name}", file=sys.stderr)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--work-dir", type=Path, required=True)
    ap.add_argument("--build-dir", type=Path)
    ap.add_argument("--cache", type=Path, required=True)
    ap.add_argument("--graph-jsonl", type=Path)
    ap.add_argument("--graph-only", action="store_true")
    ap.add_argument("--specs", type=Path)
    ap.add_argument("--pack", type=Path)
    ap.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    ap.add_argument("--shard-size", type=int, default=64)
    args = ap.parse_args(argv)
    if args.shard_size < 1:
        ap.error("--shard-size must be positive")
    if args.graph_only and not args.graph_jsonl:
        ap.error("--graph-only requires --graph-jsonl")
    specs = json.loads(args.specs.read_text()) if args.specs else {}
    if not isinstance(specs, dict):
        ap.error("--specs expects an object")
    try:
        rules = summary.load_pack(args.pack) if args.pack else {}
    except (OSError, ValueError) as err:
        ap.error(f"--pack: {err}")
    stats = Counter(units=0, unit_hits=0, functions=0, candidate=0, checked=0,
                    hits=0, shards=0, retry_shards=0, failed_shards=0)
    checker = None if args.graph_only else audited_checker_id()
    with closing(sqlite3.connect(args.cache)) as db:
        units, public = index(db, inputs(args.work_dir, args.build_dir), stats, rules)
        with args.graph_jsonl.open("w") if args.graph_jsonl else nullcontext() as graph:
            items = misses(db, units, public, specs, checker, graph, stats)
            check_shards(db, shards(items, args.shard_size), args.jobs, stats)
    print(json.dumps(stats, sort_keys=True))
    return int(stats["failed_shards"] > 0)


if __name__ == "__main__":
    sys.exit(main())
