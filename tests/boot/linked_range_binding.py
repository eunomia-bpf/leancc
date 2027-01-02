"""Bind range-bound receipts to the symbol and extent that generated them.

Two sized functions with internal jumps go through the existing range-bound
path. The unchanged receipt must pass, while independently substituting a
different symbol index, or truncating a function at an internal jump while
retaining its symbol, must be rejected at the receipt claim.
"""
import json
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOLVE = ROOT / ".lake/build/bin/klean-solve"


def body_literal(row):
    raw = bytes.fromhex(row["bytes"])
    blocks, pos = [], 0
    for width in row["widths"]:
        blocks.append(", ".join(str(b) for b in raw[pos:pos + width]))
        pos += width
    assert pos == len(raw)
    return "[[" + "], [".join(blocks) + "]]"


def rejected(path):
    result = subprocess.run(["lake", "env", "lean", path], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert result.returncode, (path, result.stdout)
    assert "is false" in result.stdout, result.stdout


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        source, elf, out = work / "jumps.S", work / "jumps", work / "bounds"
        cases = {
            "chain": "jmp 1f; 1: jmp 2f; ret; 2: ret",
            "split": "test %edi,%edi; je 1f; jmp 2f; 1: inc %eax; 2: jmp chain",
        }
        source.write_text(".text\n.globl chain\n" + "".join(
            f".type {name},@function\n{name}: {body}\n.size {name},.-{name}\n"
            for name, body in cases.items()))
        subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,chain",
                        source, "-o", elf], check=True)
        result = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", out],
                                         cwd=ROOT, text=True)
        report = json.loads(result)["range_bound"]
        assert report["tiers"] == dict(Extracted=2, LocallyCertified=2,
                                       ConditionallyMachineVerified=2, ClosedForProperty=2)
        rows = [json.loads(line) for line in
                (out / "range-bounds.jsonl").read_text().splitlines()]
        by_name = {row["symbols"][0]: row for row in rows}
        proof = (out / "RangeBounds.lean").read_text()
        # The unchanged receipt passes.
        intact = subprocess.run(["lake", "env", "lean", out / "RangeBounds.lean"],
                                cwd=ROOT, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        assert intact.returncode == 0, intact.stdout

        chain, split = by_name["chain"], by_name["split"]
        assert chain["symbol"] != split["symbol"]
        # Substitute a different symbol index, retaining pc, body, ranks.
        anchor = f"⟨{chain['table']}, {chain['symbol']}, {int(chain['pc'], 16)},"
        assert proof.count(anchor) == 1, anchor
        wrong_symbol = work / "WrongSymbol.lean"
        wrong_symbol.write_text(proof.replace(
            anchor, f"⟨{chain['table']}, {split['symbol']}, {int(chain['pc'], 16)},", 1))
        rejected(wrong_symbol)

        # Omit the final RET. The first jump stays internal and the second
        # becomes an exit. Validate the shortened graph separately so only
        # its stale symbol extent can account for the rejection.
        assert len(chain["widths"]) == 4
        shortened = dict(chain, widths=chain["widths"][:-1],
                         bytes=chain["bytes"][:-2 * chain["widths"][-1]])
        prefix = body_literal(shortened)
        anchor = f"{body_literal(chain)}, {chain['ranks']}, {chain['steps']}"
        assert proof.count(anchor) == 1, anchor
        shortened_row = f"{prefix}, [2, 1, 1], 2"
        control = work / "Prefix.lean"
        control.write_text(f"""import Solver.Certificate.LinkedPointer
open Solver.EndToEnd.LinkedRange
def row : Row := ⟨{chain['table']}, {chain['symbol']}, {int(chain['pc'], 16)}, {shortened_row}⟩
example : Solver.EndToEnd.LinkedGraph.accept row.pc row.body = true ∧
    hasJump row.extent row.graph = true ∧ row.values.length = row.body.length ∧
    0 < row.steps ∧ row.steps ≤ row.body.length ∧
    row.rank (BitVec.ofNat 64 row.pc) = row.steps ∧
    checkRanks row.extent row.graph row.rank = true := by decide +kernel
""")
        subprocess.run(["lake", "env", "lean", control], cwd=ROOT, check=True)
        wrong_extent = work / "TruncatedExtent.lean"
        wrong_extent.write_text(proof.replace(anchor, shortened_row, 1))
        rejected(wrong_extent)


if __name__ == "__main__":
    main()
