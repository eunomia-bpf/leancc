"""Negative soundness tests for `step_bounds` ranks the other negative
suites do not pin: the limit is pinned by the limit tests, but a rank
itself is also exact. Shifting a block's rank by one, or inventing a
rank for a block the plan does not rank, must make the Lean checker
reject the certificate, while the untampered plan is accepted. The
witness form (`= true` / `= false` by kernel-checked decide, as in
`test_negative.py`) keeps a process failure from passing as a rejection."""

import json
import sys
import unittest
from io import StringIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K
import cache
import reduced_product as rp


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def witness(definition, predicate):
    code = [f"import Solver.Flow.{m}\n" for m, _ in ssa.PROPERTIES.values()]
    code.append(rp.HEADER)
    code.append(f"namespace Input0\n{definition}\nend Input0\n")
    code.append(f"theorem cert_0 : {predicate} := by decide +kernel\n")
    cache.run_lean("".join(code), 1, cache.MEMORY_MIB)


def step_predicate(fn, plan):
    ranks = ", ".join(f"({json.dumps(k)}, {v})" for k, v in plan["ranks"].items())
    return (f"Solver.EndToEnd.StepBound.check "
            f"Input0.fn_{K.lean_symbol(fn['name'])} [{ranks}] {plan['limit']}")


def accept(fn, plan):
    witness(emit(fn), f"{step_predicate(fn, plan)} = true")


def reject(fn, plan):
    witness(emit(fn), f"{step_predicate(fn, plan)} = false")


class NegativeStepBoundRanks(unittest.TestCase):
    def test_rank_shift_by_one_is_rejected(self):
        # Two blocks, so shifting one rank by one breaks the longest-path
        # budget in both directions while the limit stays untouched.
        fn = parse("  %y = add i32 %x, 1\n  br label %next\nnext:\n"
                   "  %z = mul i32 %y, 2\n  ret i32 %z")
        good = ssa.plans(fn)["step_bounds"]
        accept(fn, good)
        for key, rank in good["ranks"].items():
            for shifted in (rank - 1, rank + 1):
                reject(fn, {**good, "ranks": {**good["ranks"], key: shifted}})

    def test_rank_for_unranked_block_is_rejected(self):
        # Inventing a rank for a block the plan does not rank breaks the
        # check: the rank list is the whole budget, not a hint. The
        # invented rank 1 is between the two honest ranks, so the
        # rejection cannot be attributed to an out-of-range value.
        fn = parse("  %y = add i32 %x, 1\n  br label %next\nnext:\n"
                   "  %z = mul i32 %y, 2\n  ret i32 %z")
        good = ssa.plans(fn)["step_bounds"]
        accept(fn, good)
        reject(fn, {**good, "ranks": {**good["ranks"], "next": 1}})

    def test_rank_omission_is_rejected(self):
        # Dropping the only rank leaves the check with no budget for the
        # entry block.
        fn = parse("  %y = add i32 %x, 1\n  br label %next\nnext:\n"
                   "  %z = mul i32 %y, 2\n  ret i32 %z")
        good = ssa.plans(fn)["step_bounds"]
        accept(fn, good)
        reject(fn, {**good, "ranks": {}})


if __name__ == "__main__":
    unittest.main()
