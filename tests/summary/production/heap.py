"""Replay the unmodified compact SSA on initialized private byte arrays."""
import json
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "solver/flow"))
import forward
import reduced_product as rp

UNIT = "linux/lib_string.c.ll"
X, Y = 1 << 64, 2 << 64
# Args, returned word, maximum block visits. The needle is the terminator.
CASES = {
    "strchrnul": ([X, 0], X+2, 5),
    "strchr": ([X, 0], X+2, 6),
    "strrchr": ([X, 0], X+2, 5),
    "strnchr": ([X, 5, 0], X+2, 10),
    "strnchrnul": ([X, 5, 0], X+2, 10),
    "memchr": ([X, 0, 5], X+2, 10),
    "memscan": ([X, 0, 5], X+2, 10),
    "strcpy": ([Y, X], Y, 5),
    "stpcpy": ([Y, X], Y+2, 5),
    "strcat": ([Y, X], Y, 6),
    "strcmp": ([X, 3 << 64], 0, 9),
    "strncmp": ([X, 3 << 64, 5], 0, 9),
}

PRELUDE = """
open Klean.Llvm.Effect Solver.Certificate.InductiveBound.Sentinel
def buf (xs : List UInt8) : Data :=
  { bytes := xs, init := List.replicate xs.length true, poison := List.replicate xs.length false }
def state (sentinel : UInt8) : Rt :=
  { mem := ⟨4, [(3, buf [65,66,0,68,69,70,71,72]), (1, buf [65,66,sentinel,68,69,70,71,72]), (2, buf [0,0,0,0,0,0,0,0])]⟩,
    privateBlocks := [1,2,3] }
def layout (b : UInt8) := terminated (state b).mem (state b).privateBlocks (ptrOf 1 0) 2
"""
GENERAL = """
theorem cert_0 (r : Rt) (x n : Nat) (ok : terminated r.mem r.privateBlocks x n = true) :
    runLocal fn_strchrnul (n+3) (entryState fn_strchrnul [x,0] r) "entry" =
      some (.word (endPtr x n)) :=
  complete (s := ⟨⟨"4","11","0","5","6","7","10"⟩,"1","3","8","9"⟩)
    rfl rfl rfl rfl (by decide) n ok

theorem cert_1 : layout 0 = true ∧ layout 88 = false ∧
    runLocal fn_strchrnul 5 (entryState fn_strchrnul [ptrOf 1 0,0] (state 0)) "entry" =
      some (.word (ptrOf 1 2)) ∧
    runLocal fn_strchrnul 5 (entryState fn_strchrnul [ptrOf 1 0,0] (state 88)) "entry" = none :=
  by decide +kernel
"""


def proof(name, args, result, fuel):
    if name == "strchrnul":
        return GENERAL, 2
    call = f"runLocalFrame fn_{name} {fuel} (entryState fn_{name} {args} (state b))"
    if name in ("strcpy", "stpcpy", "strcat"):
        goal = f"some (Scalar.word {result}, [65,66,0,0,0,0,0,0])"
        project = "(fun p => (p.2, p.1.rt.mem.bytesOf 2))"
    else:
        goal = f"some (Scalar.word {result})"
        project = "Prod.snd"
    return f"""
def observed (b : UInt8) := ({call}).map {project}
theorem cert_0 : layout 0 = true ∧ observed 0 = {goal} ∧
    layout 88 = false ∧ observed 88 ≠ {goal} := by decide +kernel
""", 1


def run(ir):
    source = (ir / UNIT).read_text()
    functions = {fn["name"]: fn for fn in rp.extract.iter_functions(source)}
    receipts = []
    for name, (args, result, fuel) in CASES.items():
        fn = functions[name]
        assert forward.cyclic(fn)
        body = rp.declaration(fn)
        assert not rp.extract.unresolved(body) and not rp.extract.has_extram(body)
        checks, count = proof(name, args, result, fuel)
        code = forward.HEADER + PRELUDE + body + checks
        print(name, flush=True)
        rp.cache.run_lean(code, count, 4096)
        receipts.append(dict(unit=UNIT, name=name, args=args, expected=result, blockBudget=fuel,
                             theoremCount=count, general=name == "strchrnul",
                             ssa_sha256=sha256(body.encode()).hexdigest(), lean=code,
                             mutation=dict(block=1, offset=2, before=0, after=88),
                             replay="passed", mutationRejected=True))
    # Preserve the two earlier exit-only claims at their original granularity.
    for unit in (UNIT, "linux/arch_x86_boot_compressed_string.c.ll"):
        functions = rp.extract.iter_functions((ir / unit).read_text())
        fn = next(v for v in functions if v["name"] == "strlen")
        scan = forward.sentinel_plan(fn)
        body = rp.declaration(fn)
        ns = "Solver.Certificate.InductiveBound.Sentinel"
        code = (forward.HEADER + body +
                f'theorem cert_0 : {ns}.Verified fn_strlen "{scan["head"]}" "{scan["exit"]}" := '
                f'{ns}.verified (w := {scan["rows"]}) rfl rfl rfl '
                '⟨by decide, by decide, by decide, by decide⟩ (by decide)\n')
        rp.cache.run_lean(code, 1, 4096)
        receipts.append(dict(unit=unit, name="strlen", general=True, exitOnly=True,
                             theoremCount=1, plan=scan, lean=code, replay="passed",
                             ssa_sha256=sha256(body.encode()).hexdigest()))
    (HERE / "heap.json").write_text(json.dumps(receipts, indent=2) + "\n")


if __name__ == "__main__":
    run(Path(sys.argv[1]))
