"""Reconstruct the two comparison inventories with their original proposers."""
from collections import Counter
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "usecases/linux/scripts"), str(ROOT / "solver/flow")]
import cache
import forward
import reduced_product
import ssa
import callees
import scc_summary
from summary import extract

DIRECT = "637ce749f368c902fc1d78f629b049e6bee0479b"
LOOPS = "65fcca876e0cf19f140bc9ab7197896a3bfb33ef"


def snapshot(revision):
    # Only run in a fresh Python process. Keep the checked-out sources intact.
    for module in [extract, reduced_product, scc_summary, forward, ssa, callees]:
        path = Path(module.__file__).resolve().relative_to(ROOT)
        source = subprocess.check_output(["git", "show", f"{revision}:{path}"], cwd=ROOT)
        module.__dict__.clear()
        module.__dict__.update(__file__=str(ROOT / path), __name__=path.stem)
        exec(compile(source, str(path), "exec"), module.__dict__)


def internal(ir, output):
    snapshot(LOOPS)
    stats = Counter()
    seen = set()
    with (output / "plans.jsonl").open("w") as stream:
        for code, row in forward.candidates(ir, None, stats, 0, step_only=True):
            plan = row["plans"].get("StepBound")
            if not isinstance(plan, dict) or not plan.get("induction"):
                continue
            body = code.split("\nnamespace Original")[0]
            assert sha256(body.encode()).hexdigest() == row["ssa_sha256"]
            row["plans"] = {"StepBound": plan}
            seen.add((row["unit"], row["name"]))
            print(json.dumps([body, row]), file=stream)
    assert len(seen) == 262 and stats["cyclic"] == 5011


def direct(ir, build, output):
    snapshot(DIRECT)
    linked = {u.split("/kernel/linux/")[-1].split("/kernel/build-minimal/")[-1]
              .replace("/", "_") + ".ll" for u in callees.linked_units(build)}
    funcs = {}
    for unit, path in cache.inputs(ir / "linux", None):
        source = path.read_text()
        if callees.re.search(r"\breturns_twice\b", source):
            continue
        kinds = callees.linkage(source)
        for fn in extract.iter_functions(source):
            calls = callees.step_calls(fn)
            if calls is not None:
                out = StringIO()
                extract.emit_lean_fn(out, fn)
                definition, marker, _ = out.getvalue().partition("\ndef asmSites_")
                if not marker or "Instr.extram " in definition:
                    calls = None
            funcs[unit, fn["name"]] = dict(linkage=kinds[fn["name"]], calls=calls, plan_input=fn)
    targets = callees.closure(funcs, linked)
    plans, _ = callees.budgets(funcs, targets)
    roots = sorted(k for k in plans if targets[k])
    historical = []
    for key in roots:
        body = extract.canon_fn(funcs[key]["plan_input"])
        reach = sorted(callees.reachable(key, targets) - {key})
        historical.append(dict(unit="linux/" + key[0], name=key[1], limit=plans[key][1],
                               ir_hash=callees.sha1(body.encode()).hexdigest()[:16],
                               callees=[["linux/" + u, n] for u, n in reach]))
    assert len(roots) == 201
    (output / "201.json").write_text(json.dumps(historical) + "\n")


if __name__ == "__main__":
    kind, ir, build, output = sys.argv[1:]
    path = Path(output)
    path.mkdir(exist_ok=True)
    if kind == "internal":
        internal(Path(ir), path)
    elif kind == "direct":
        direct(Path(ir), Path(build), path)
    else:
        raise ValueError(kind)
