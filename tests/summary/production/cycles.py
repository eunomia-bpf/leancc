"""Propose and kernel-check whole-body budgets, keeping the entire denominator."""
import argparse
from collections import Counter
from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "usecases/linux/scripts"), str(ROOT / "solver/flow")]
import forward
import reduced_product as rp
import ssa


def candidate(unit, fn, exclude, form, visits, offset=False):
    code = rp.declaration(fn).removesuffix("\n")
    if rp.extract.has_extram(code) or rp.extract.UNSUPPORTED in code or rp.extract.unresolved(code):
        return
    if offset:
        plan = ssa.offset_plan(fn)
        if not plan:
            return
        ops = [i for _, body in fn["blocks"] for i in body]
        if any(i["op"] == "call_asm" or i.get("indirect") for i in ops):
            plan["returning"] = True
        calls = plan.get("returning") or any(
            i["op"] == "call" and "checked" not in i and not forward.intrinsic(i) for i in ops)
        kind = "CallerBound" if calls else "StepBound"
    else:
        plans = forward.step_plans(fn, visits, True)
        if not plans:
            return
        (kind, plan), = plans.items()
        if not isinstance(plan, dict) or not plan.get("induction"):
            return
    if kind == "CallerBound":
        if exclude and exclude(fn):
            return
        if (levels := forward.local_cycles(fn)) is not None:
            plan["localCycles"] = levels
    if form:
        plan[form] = True
    return code, dict(unit=unit, name=fn["name"], plans={kind: plan},
                      ssa_sha256=sha256(code.encode()).hexdigest())


def score(item):
    plans = item[1]["plans"]
    plan, = plans.values()
    return ("StepBound" in plans, plan.get("ranking") == "lexicographic",
            "localCycles" in plan, "byteLoops" not in plan, bool(plan.get("induction")))


def propose(ir, output, visits):
    counts = {}
    with (output / "inventory.jsonl").open("w") as inventory, (output / "plans.jsonl").open("w") as out:
        for unit, path in rp.cache.inputs(ir, None):
            stats = counts.setdefault(unit.split("/")[0], Counter())
            stats["files"] += 1
            source, expanded = path.read_text(), None
            exclude = rp.extract.repeated_returns(source)
            for fn in rp.extract.iter_functions(source):
                stats["extracted"] += 1
                if not forward.cyclic(fn):
                    continue
                stats["cyclic"] += 1
                identity = sha1(rp.extract.canon_fn(fn).encode()).hexdigest()[:16]
                print(json.dumps(dict(unit=unit, name=fn["name"], ir_hash=identity)), file=inventory)
                best = candidate(unit, fn, exclude, None, visits)
                if not best:
                    if expanded is None:
                        expanded = {v["name"]: v for v in rp.extract.iter_functions(
                            source, expand_addresses=True)}
                    alt = expanded[fn["name"]]
                    if alt["blocks"] != fn["blocks"]:
                        best = candidate(unit, alt, exclude, "explicitAddresses", visits)
                if not best:
                    best = candidate(unit, fn, exclude, None, visits, offset=True)
                if lowered := rp.byte_loops(fn):
                    other = candidate(unit, lowered, exclude, "byteLoops", visits)
                    if other and (not best or score(other) > score(best)):
                        best = other
                if best:
                    print(json.dumps(best, ensure_ascii=False), file=out)
    print(counts, flush=True)
    (output / "counts.json").write_text(json.dumps(counts, indent=2) + "\n")


def emit(batch):
    code, n = [forward.HEADER], 0
    for i, (definition, row) in enumerate(batch):
        name = f"Input{i}.fn_{rp.extract.lean_symbol(row['name'])}"
        code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n")
        (kind, plan), = row["plans"].items()
        if "flow" in plan:
            code.append(ssa.offset_certificate(n, name, plan, caller=kind == "CallerBound"))
        else:
            code.append(forward.statement(n, name, kind, plan))
        n += 1
        if "localCycles" in plan:
            ns = "Solver.Certificate.LoopBound"
            code.append(f"theorem cert_{n} : {ns}.LocalCycles {name} := "
                        f"{ns}.localCycles_of_check (levels := {forward.pairs(plan['localCycles'])}) "
                        "(by decide +kernel)\n")
            n += 1
    return "".join(code), n


def retry(ir, row):
    # A large arithmetic table may exceed the replay heap. The alternative
    # must still establish the whole-body property on its own declaration.
    plan, = row["plans"].values()
    if "flow" in plan:
        return
    source = (ir / row["unit"]).read_text()
    fn = next(f for f in rp.extract.iter_functions(source) if f["name"] == row["name"])
    return candidate(row["unit"], fn, rp.extract.repeated_returns(source), None, 0, offset=True)


def replay(batch, out, ir):
    try:
        rp.cache.run_lean(*emit(batch), 4096)
    except subprocess.CalledProcessError:
        if len(batch) == 1:
            row = batch[0][1]
            if alternative := retry(ir, row):
                replay([alternative], out, ir)
            else:
                print("Open", row["unit"], row["name"], flush=True)
        else:
            mid = len(batch) // 2
            replay(batch[:mid], out, ir)
            replay(batch[mid:], out, ir)
        return
    for _, row in batch:
        print(json.dumps(row, ensure_ascii=False), file=out, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ir", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--loop-visits", type=int, choices=[0], default=0)
    parser.add_argument("--phase", choices=["propose", "check", "all"], default="all")
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True)
    if args.phase != "check":
        propose(args.ir, args.output, args.loop_visits)
    if args.phase != "propose":
        with (args.output / "plans.jsonl").open() as source, (args.output / "checked.jsonl").open("w") as out:
            for batch in rp.cache.shards(map(json.loads, source), 12):
                replay(batch, out, args.ir)
