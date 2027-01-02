#!/usr/bin/env python3
"""Replay whole-build Flow, SSA and sequential assembly contracts."""
import argparse
import fcntl
import sys
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from sys import executable
import re
import subprocess
import time
import tomllib
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[3]
BIN = ROOT / ".lake/build/bin"
sys.path.insert(0, str(ROOT / "solver/flow"))
import cache as flow_cache
import summary as flow_summary
import callees
import dispatch
import frames
import instructions
import linked_sites
import ssa


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def local_tiers(total, replayed):
    return dict(Extracted=total, LocallyCertified=replayed,
                ConditionallyMachineVerified=0, ClosedForProperty=0)


def partition(src, build, manifest):
    scopes = tomllib.loads(manifest.read_text())["scopes"]
    groups = {key: dict(units=0, functions=Counter(), assembly=Counter(), debt=Counter(),
                        clobbers=Counter(), locked=Counter()) for key in [*scopes, "other"]}
    units = {}
    for entry in json.loads((build / "compile_commands.json").read_text()):
        unit = entry["file"]
        if unit.endswith((".s", ".S")):
            continue
        hits = [k for k, rule in scopes.items() if Path(unit).is_relative_to(src / rule["prefix"])]
        if len(hits) > 1 or unit in units:
            raise ValueError(f"ambiguous compilation unit: {unit}")
        group = groups[hits[0] if hits else "other"]
        group["units"] += 1
        units[unit] = group
    for group in groups.values():
        group.update(later=Counter(), later_debt=Counter(), locked_kinds={},
                     issued=Counter(), locked_issued=Counter(), closed=Counter(),
                     locked_atomic=Counter())
    return groups, units


def ledger(work, extract, asm, units, lock, replay=None):
    sites = work / "sites.jsonl"
    linked, pending = replay if replay else (None, set())
    closed, transfers = Counter(), Counter()
    totals, groups, kinds = Counter(), Counter(), Counter()
    prefix, after, locked = Counter(), set(), Counter()
    receipts, later_debt = Counter(), Counter()
    cases, uses, issued = {}, Counter(), Counter()
    with sites.open() as raw, (work / "asm-index.jsonl").open() as index:
        for line, mapped in zip(raw, index, strict=True):
            site, row = json.loads(line), json.loads(mapped)
            fn = site["source"], site["function"]
            if any(row[k] != site[k] for k in ("source", "function", "block", "index")):
                raise ValueError("assembly identity mismatch")
            category = row["category"]
            if row["binary_binding"] != "MissingBinaryBinding":
                raise ValueError("unexpected binary binding")
            scope = units[site["source"]]
            scope["assembly"][category] += 1
            clobber = "memory" in site["clobbers"]
            if row["compiler_barrier"] != clobber or (category == "emptyMemoryClobber" and not clobber):
                raise ValueError("compiler barrier mismatch")
            if clobber:
                scope["clobbers"][category] += 1
            part = "after_first" if fn in after else "through_first"
            if binding := instructions.direct(site, row):
                name, case = binding
                if cases.setdefault(name, case) != case:
                    raise ValueError("distinct instructions share a receipt")
                uses[name] += 1
                issued[part] += 1
                scope["issued"][part] += 1
                if site["kind"].startswith("x86Lock"):
                    scope["locked_issued"][site["kind"]] += 1
                    if asm["instructions"][name].get("atomic") == name + "Atomic":
                        scope["locked_atomic"][site["kind"]] += 1
            if pending and (key := json.dumps(site, sort_keys=True)) in pending:
                if not binding:
                    # A linked E8 proof supplies the transfer step directly.
                    if not linked_sites.call_family(site, row):
                        raise ValueError("linked receipt without a machine proof")
                    transfers[part] += 1
                    scope["issued"][part] += 1
                pending.remove(key)
                closed[part] += 1
                scope["closed"][part] += 1
                if site["kind"].startswith("x86Lock"):
                    scope.setdefault("locked_closed", Counter())[site["kind"]] += 1
            if fn not in after:
                prefix[category] += 1
            else:
                owner = units[site["source"]]
                owner["later"][category] += 1
                if category == "PrivAsmTCB":
                    later_debt[row["debt"]] += 1
                    owner["later_debt"][row["debt"]] += 1
            if site["callbr"]:
                after.add(fn)
            totals[category] += 1
            kinds[site["kind"]] += 1
            if site["kind"].startswith("x86Lock"):
                scope["locked"][category] += 1
                locked[category] += 1
                counts = scope["locked_kinds"].setdefault(site["kind"], Counter())
                counts[category] += 1
            if category == "PrivAsmTCB":
                scope["debt"][row["debt"]] += 1
                groups[row["debt"]] += 1
            elif category != "emptyMemoryClobber":
                names = {n for edge in row.get("cfg", []) for n in edge["instructions"]}
                if row["instruction"]:
                    names.add(row["instruction"])
                if not names or any(asm["instructions"][n].get("theorem") != n or
                                    asm["instructions"][n].get("effect") != n + "Effect" for n in names):
                    raise ValueError("missing canonical instruction receipt")
                receipts.update(names)
    total = totals.total()

    def matches(counts, expected):
        return counts.total() == expected["sites"] and counts == Counter(
            {k: v for k, v in expected.items() if k != "sites"})

    if (total != extract["inline_asm_calls"] or total != asm["MissingBinaryBinding"]
            or not matches(totals, asm["counts"]) or not matches(prefix, asm["through_first_callbr"])
            or kinds != extract["asm_kinds"] or groups.total() != totals["PrivAsmTCB"]
            or groups != asm["residual_debt"] or len(receipts) != asm["certificates"]
            or receipts != {k: v["sites"] for k, v in asm["instructions"].items() if "theorem" in v}):
        raise ValueError("assembly denominators or receipts disagree")
    machine = instructions.replay(cases, uses, asm, lock, flow_cache)
    tiers = assembly_tiers(totals, issued.total())
    if (machine["sites"] != issued.total() or not Counter(machine["by_instruction"]) <= receipts
            or sum(machine["barriers"].values()) != totals["emptyMemoryClobber"]
            or any(asm["coverage"][k] != n for k, n in tiers.items())):
        raise ValueError("inconsistent instruction replay")
    if pending or (linked and (linked["sites"] != closed.total() or
                               linked["by_instruction"].get("call", 0) != transfers.total())):
        raise ValueError("inconsistent linked instruction inventory")
    issued.update(transfers)
    tiers = assembly_tiers(totals, issued.total(), closed.total())
    return dict(property=asm["coverage"]["property"], unit="inline assembly site", linked=linked,
                tiers=tiers, machine=machine,
                through_first_callbr_counts=prefix,
                after_first_callbr_counts=totals - prefix,
                sites=total, through_first_callbr=prefix.total(), after_first_callbr=total-prefix.total(),
                counts=asm["counts"], primary_debt=groups, MissingBinaryBinding=total-closed.total(),
                callbr_partition=callbr_partition(totals, totals - prefix, later_debt, issued, closed),
                locked_templates=locked.total(), locked_by_category=locked,
                certificates=len(receipts))


def machine_certificate(i, proof):
    """Replay the scanned invariant and audit the resulting machine theorem."""
    cfg, _, entry, post = proof
    checked = f"Local.cert_{i}"
    if flow_summary.has_guards(cfg):
        checked = f"(Bool.and_eq_true_iff.mp {checked}).1"
    return ("namespace Local\n" + flow_summary.render_scan(i, proof) + "end Local\n"
            f"theorem cert_{i} : Solver.EndToEnd.Flow.Verified Local.cfg_f{i} "
            f"{json.dumps(entry)} {json.dumps(post)} :=\n"
            f"  Solver.EndToEnd.Flow.verified (by decide +kernel) {checked}\n")


def machine_replay(work, build, pack, lock):
    """Reconstruct every candidate from the frozen IR, independently of cache hits."""
    rules = flow_summary.load_pack(pack)

    def records():
        for unit, path in flow_cache.inputs(work / "ir", build):
            for row in flow_summary.summarize(path.read_text(), rules):
                yield unit, row

    def candidates():
        with (work / "graph.jsonl").open() as stream:
            for line, (unit, row) in zip(stream, records(), strict=True):
                saved = json.loads(line)
                if unit != saved["unit"] or any(saved[k] != row[k] for k in
                                                ("name", "ir_hash", "status", "spec_hash", "local")):
                    raise ValueError("machine replay does not match the Flow graph")
                if row["status"] == "candidate":
                    yield unit, row["name"], row["proof"]

    verified = set()
    header = "import Solver.Flow.Balance\n" + flow_cache.SCAN_HEADER
    with lock.open("a") as guard:
        for batch in flow_cache.shards(candidates(), 64):
            code = header + "".join(machine_certificate(i, proof)
                                    for i, (_, _, proof) in enumerate(batch))
            fcntl.flock(guard, fcntl.LOCK_EX)
            try:
                flow_cache.run_lean(code, len(batch), flow_cache.MEMORY_MIB)
            finally:
                fcntl.flock(guard, fcntl.LOCK_UN)
            verified.update((unit, name) for unit, name, _ in batch)
    return verified


def coverage(work, extract, cold, warm, units, verified, framed):
    pending = verified.copy()
    remaining = framed.copy()
    ids, statuses = set(), Counter()
    with (work / "graph.jsonl").open() as rows:
        for line in rows:
            row = json.loads(line)
            key = quote(row["name"], safe="$") + "@" + row["unit"]
            if key in ids:
                raise ValueError("duplicate function: " + key)
            ids.add(key)
            if row["status"] == "candidate":
                if (row["unit"], row["name"]) not in pending:
                    raise ValueError("missing machine certificate: " + key)
                pending.remove((row["unit"], row["name"]))
                group = units[row["unit"]]
                group["verified"] = group.get("verified", 0) + 1
            identity = row["unit"], row["name"]
            if identity in remaining:
                if row["status"] != "inactive":
                    raise ValueError("overlapping Flow certificates: " + key)
                remaining.remove(identity)
                group = units[row["unit"]]
                group["framed"] = group.get("framed", 0) + 1
            statuses[row["status"]] += 1
            units[row["unit"]]["functions"][row["status"]] += 1
    if (ids != extract["function_hashes"].keys() or len(ids) != extract["functions_total"]
            or len(ids) != extract["functions_extracted"]):
        raise ValueError("incomplete or mismatched extraction")
    if cold["hits"] or warm["hits"] != cold["checked"] or warm["unit_hits"] != cold["units"]:
        raise ValueError("expected cold proofs and warm receipts for the same units")
    for run in (cold, warm):
        if (run["functions"] != len(ids) or run["units"] != extract["tus_parsed"]
                or run["failed_shards"] or run["candidate"] != statuses["candidate"]
                or any(run.get(k, 0) != v for k, v in statuses.items())
                or run["candidate"] != run["checked"] + run["hits"]):
            raise ValueError("incomplete Flow replay")
    if pending or remaining:
        raise ValueError("unexpected machine certificates")
    return dict(local_tiers(len(ids), statuses["candidate"] + len(framed)),
                ConditionallyMachineVerified=len(verified) + len(framed))


def callbr_partition(sites, later, debt, issued, closed):
    """Account for the omitted suffix with the same receipt rule as the full stream."""
    if not later <= sites or debt.total() != later["PrivAsmTCB"]:
        raise ValueError("inconsistent post-callbr assembly counts")

    return dict(through_first=assembly_tiers(sites - later, issued["through_first"], closed["through_first"]),
                after_first=assembly_tiers(later, issued["after_first"], closed["after_first"]),
                after_first_debt=debt)


def assembly_tiers(counts, conditional, closed=0):
    total = counts.total()
    local = total - counts["PrivAsmTCB"]
    if not 0 <= closed <= conditional <= local <= total:
        raise ValueError("inconsistent assembly tiers")
    return dict(local_tiers(total, local), ConditionallyMachineVerified=conditional, ClosedForProperty=closed)


def locked_tiers(counts, conditional, atomic):
    """Same sites, two different obligations. Sequential replay cannot prove atomicity.

    Atomicity receipts assume the x86-TSO word model, so they close nothing."""
    if not 0 <= atomic <= conditional:
        raise ValueError("atomicity receipt without a sequential one")
    concurrent = dict(local_tiers(counts.total(), atomic), ConditionallyMachineVerified=atomic)
    return dict(sequential=assembly_tiers(counts, conditional), concurrent=concurrent)


def check_locked(report, extract):
    assembly = report["assembly"]
    expected = {kind: n for kind, n in extract["asm_kinds"].items() if kind.startswith("x86Lock")}
    kinds, issued, atomic = {}, Counter(), Counter()
    for scope in report["scopes"].values():
        rows = scope["locked_kinds"]
        if sum(rows.values(), Counter()) != scope["locked_by_category"]:
            raise ValueError("locked instruction categories disagree")
        for kind, counts in rows.items():
            kinds.setdefault(kind, Counter()).update(counts)
        checked = scope.pop("locked_issued")
        if checked.keys() - rows.keys():
            raise ValueError("unexpected locked instruction receipt")
        issued.update(checked)
        proved = scope.pop("locked_atomic")
        if proved.keys() - rows.keys():
            raise ValueError("unexpected atomicity receipt")
        atomic.update(proved)
        scope["locked_kinds"] = {k: locked_tiers(v, checked[k], proved[k]) for k, v in rows.items()}
    totals = sum(kinds.values(), Counter())
    if ({k: v.total() for k, v in kinds.items()} != expected
            or totals != assembly["locked_by_category"] or totals.total() != assembly["locked_templates"]):
        raise ValueError("locked instruction denominators disagree")
    assembly["locked_kinds"] = {k: locked_tiers(v, issued[k], atomic[k]) for k, v in kinds.items()}
    assembly["locked_tiers"] = locked_tiers(totals, issued.total(), atomic.total())

    # Project linked receipts onto the sequential tier only. A physical
    # byte-step result does not close whole-program concurrency.
    closed = Counter()
    for scope in report["scopes"].values():
        linked = scope.pop("locked_closed", Counter())
        closed.update(linked)
        for kind, n in linked.items():
            tier = scope["locked_kinds"][kind]["sequential"]
            if n > tier["ConditionallyMachineVerified"]:
                raise ValueError("linked LOCK without a sequential receipt")
            tier["ClosedForProperty"] = n
    for kind, n in closed.items():
        assembly["locked_kinds"][kind]["sequential"]["ClosedForProperty"] = n
    assembly["locked_tiers"]["sequential"]["ClosedForProperty"] = closed.total()


def check_partitions(report):
    assembly = report["assembly"]
    for key, expected in assembly["callbr_partition"].items():
        combined = sum((Counter(g["callbr_partition"][key])
                        for g in report["scopes"].values()), Counter())
        if combined != Counter(expected):
            raise ValueError(f"inconsistent callbr partition for {key}")
    for entry in [assembly, *report["scopes"].values()]:
        split = entry["callbr_partition"]
        full = entry["tiers"] if entry is assembly else entry["assembly"]
        if any(split["through_first"][key] + split["after_first"][key] != count
               for key, count in full.items()):
            raise ValueError("callbr tiers do not reconstruct the full stream")


def scoped_tiers(groups, extract):
    results = {}
    for name, data in groups.items():
        funcs, sites = data["functions"], data["assembly"]
        # Memory clobbers can also occur on locked instructions and on
        # unresolved sites. Keep these overlapping counts out of the tiers.
        if data["debt"].total() != sites["PrivAsmTCB"]:
            raise ValueError(f"inconsistent assembly debt in {name}")
        results[name] = dict(units=data["units"], statuses=funcs,
                             dispatch=dispatch.tiers(funcs.total(), data.get("dispatch", Counter())),
                             primary_debt=data["debt"], MissingBinaryBinding=sites.total()-data["closed"].total(),
                             memory_clobbers_by_category=data["clobbers"],
                             locked_closed=data.get("locked_closed", Counter()),
                             locked_by_category=data["locked"],
                             locked_kinds=data["locked_kinds"],
                             locked_issued=data["locked_issued"],
                             locked_atomic=data["locked_atomic"],
                             framed=data.get("framed", 0),
                             functions=local_tiers(funcs.total(), funcs["candidate"] + data.get("framed", 0)),
                             assembly=assembly_tiers(sites, data["issued"].total(), data["closed"].total()))
        results[name]["functions"]["ConditionallyMachineVerified"] = data.get("verified", 0) + data.get("framed", 0)
        results[name]["callbr_partition"] = callbr_partition(
            sites, data["later"], data["later_debt"], data["issued"], data["closed"])
    if sum(g["units"] for g in results.values()) != extract["tus_parsed"]:
        raise ValueError("incomplete compilation unit partition")
    return results


def atomic_counts(extract):
    counts = {op: extract["op_counts"].get(op, 0) for op in ("atomicrmw", "cmpxchg", "fence")}
    if sum(counts.values()) != extract["atomic_ops"]:
        raise ValueError("LLVM atomic opcode counts disagree")
    return counts


# The extractor's atomic_ops metric covers three opcodes. Count the two
# atomic qualifiers separately in the same Clang textual modules.
ATOMIC = re.compile(rb'^[ \t]+(?:%[\w.$-]+ = )?(atomicrmw|cmpxchg|fence|load atomic|store atomic)\b', re.M)


def snapshot(work):
    hashes, counts = {}, Counter()
    for path in sorted((work / "ir").glob("*.ll")):
        data = path.read_bytes()
        hashes[path.name] = sha256(data).hexdigest()
        counts.update(m.decode() for m in ATOMIC.findall(data))
    return hashes, counts


def check_snapshot(work, original, extract):
    hashes, counts = original
    current, current_counts = snapshot(work)
    if len(hashes) != extract["tus_parsed"] or hashes.keys() != current.keys() or counts != current_counts:
        raise ValueError("LLVM input set changed during replay")
    for op in ("atomicrmw", "cmpxchg", "fence"):
        if counts[op] != extract["op_counts"].get(op, 0):
            raise ValueError(f"LLVM opcode count mismatch: {op}")
    if sum(counts[k] for k in ("atomicrmw", "cmpxchg", "fence")) != extract["atomic_ops"]:
        raise ValueError("LLVM atomic total mismatch")
    encoded = json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode()
    return dict(units=len(hashes), sha256=sha256(encoded).hexdigest(),
                atomic_loads=counts["load atomic"], atomic_stores=counts["store atomic"])


def replay_ssa(work, build, pack, lock, extract, units):
    """Keep the selector and SSA consumers on the same stream of products."""
    return dispatch.replay(work, build, pack, lock, extract, units, with_ssa=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build-dir", required=True, type=Path)
    ap.add_argument("--source-dir", required=True, type=Path)
    ap.add_argument("--work-dir", required=True, type=Path)
    ap.add_argument("--pack", type=Path, default=ROOT / "tests/extractor/preempt.toml")
    ap.add_argument("--lock", required=True, type=Path)
    args = ap.parse_args()
    src, build, work, pack = (p.resolve() for p in
                              (args.source_dir, args.build_dir, args.work_dir, args.pack))
    if any(work.is_relative_to(p) for p in (src, build, ROOT)):
        ap.error("use a new external scratch directory")
    work.mkdir(parents=True, exist_ok=False)
    started = time.monotonic()
    manifest = ROOT / "usecases/linux/packs/sweep.toml"
    inputs = [build / "compile_commands.json", build / ".config", pack, manifest]
    binary = build / "vmlinux"
    if binary.is_file():
        inputs.append(binary)
    before = {p: p.read_bytes() for p in inputs}
    groups, units = partition(src, build, manifest)
    revision = subprocess.check_output(["git", "-C", src, "rev-parse", "HEAD"], text=True).strip()
    common = ["--build-dir", build, "--work-dir", work / "ir", "--pack", pack]
    subprocess.run([BIN / "klean-extract", "llvm", *common, "--jobs", "1",
                    "--asm-jsonl", work / "sites.jsonl", "--json", work / "extract.json"],
                   cwd=ROOT, check=True)
    original = snapshot(work)
    solve = ["flock", args.lock.resolve(), BIN / "klean-solve"]
    runs = []
    for name in ("cold", "warm"):
        with (work / f"flow-{name}.log").open("w") as log:
            subprocess.run([*solve, "cache", *common, "--jobs", "2", "--cache", work / "flow.sqlite",
                            "--graph-jsonl", work / "graph.jsonl"], cwd=ROOT, stdout=log, check=True)
        if name == "cold":
            graph = (work / "graph.jsonl").read_bytes()
        elif graph != (work / "graph.jsonl").read_bytes():
            raise ValueError("Flow graph changed during replay")
        runs.append(json.loads((work / f"flow-{name}.log").read_text().splitlines()[-1]))
    subprocess.run([*solve, "asm", work / "sites.jsonl", "--json", work / "asm.json",
                    "--mapping", work / "asm-index.jsonl"], cwd=ROOT, check=True)
    verified = machine_replay(work, build, pack, args.lock)
    extract = json.loads((work / "extract.json").read_text())
    framed, frame_report = frames.replay(work, build, pack, extract, args.lock)
    dispatch_report, properties = replay_ssa(work, build, pack, args.lock, extract, units)
    call_trees = callees.replay(work, build, pack, args.lock.resolve(), extract)
    bounded_trees = callees.replay_bounds(work, build, pack, args.lock.resolve(), extract)
    linked = shadow = None
    if binary in inputs:
        output = subprocess.check_output([*solve, "linked", binary,
                                          "--work-dir", work / "linked"], cwd=ROOT, text=True)
        linked = json.loads(output)
        shadow = json.loads(subprocess.check_output(
            [*solve, "linked", "--shadow", binary, "--work-dir", work / "linked-shadow"],
            cwd=ROOT, text=True))
    if graph != (work / "graph.jsonl").read_bytes():
        raise ValueError("Flow graph changed during machine replay")
    asm = json.loads((work / "asm.json").read_text())
    if revision != subprocess.check_output(["git", "-C", src, "rev-parse", "HEAD"], text=True).strip():
        raise ValueError("source revision changed during replay")
    if any(p.read_bytes() != data for p, data in before.items()):
        raise ValueError("build or rules changed during replay")
    report = dict(revision=revision, inputs={str(p): sha256(data).hexdigest() for p, data in before.items()},
                  property="Flow:" + pack.name, unit="function",
                  graph_sha256=sha256(graph).hexdigest(), dispatch=dispatch_report, linked=linked,
                  linked_shadow=shadow,
                  read_only_callees=call_trees,
                  step_bound_callees=bounded_trees,
                  tiers=coverage(work, extract, *runs, units, verified, framed),
                  call_frames=frame_report,
                  flow_machine=dict(functions=len(verified), theorem="Solver.EndToEnd.Flow.verified",
                                    property="block resource balance and exclusions",
                                    residual=["binaryBinding", "softwareContract"]),
                  flow_cold=runs[0], flow_warm=runs[1],
                  atomic_ops=extract["atomic_ops"], atomic_opcodes=atomic_counts(extract),
                  assembly=ledger(work, extract, asm, units, args.lock.resolve(),
                                  linked_sites.replay(work, binary) if linked else None),
                  scopes=scoped_tiers(groups, extract),
                  elapsed_seconds=round(time.monotonic() - started, 2),
                  sites_sha256=asm["input_sha256"])
    for key in ("primary_debt", "locked_by_category", "memory_clobbers_by_category"):
        combined = sum((Counter(scope[key]) for scope in report["scopes"].values()), Counter())
        if key in report["assembly"] and combined != report["assembly"][key]:
            raise ValueError(f"subsystem totals disagree for {key}")
        report["assembly"][key] = combined
    for tier, total in report["tiers"].items():
        if sum(scope["functions"][tier] for scope in report["scopes"].values()) != total:
            raise ValueError(f"subsystem function totals disagree for {tier}")
    for tier, total in dispatch_report["tiers"].items():
        if sum(scope["dispatch"][tier] for scope in report["scopes"].values()) != total:
            raise ValueError(f"subsystem dispatch totals disagree for {tier}")
    for key, prop in properties.items():
        for scope, data in groups.items():
            row = report["scopes"][scope]
            row[key] = ssa.tiers(row["functions"]["Extracted"], data.get(key, Counter()))
        for tier, total in prop["tiers"].items():
            if sum(row[key][tier] for row in report["scopes"].values()) != total:
                raise ValueError(f"subsystem totals disagree for {key} {tier}")
        report[key] = prop
    report["ir"] = check_snapshot(work, original, extract)
    check_partitions(report)
    check_locked(report, extract)
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["tiers"]))


if __name__ == "__main__":
    main()
