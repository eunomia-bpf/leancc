#!/usr/bin/env python3
"""Run `klean-solve flow calls` on direct chains, linked calls and their counterexamples.
Run from the repository root after `lake build` and `lake build klean-solve`."""
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]

def run(*flags):
    with tempfile.TemporaryDirectory() as out:
        report = Path(out) / "calls.json"
        subprocess.run([ROOT / ".lake/build/bin/klean-solve", "flow", "calls",
                        "--work-dir", ROOT / "tests/calls/ir", "--json", report, *flags],
                       cwd=ROOT, check=True)
        data = json.loads(report.read_text())
    return data, {(row["unit"], row["name"]): row["status"] for row in data["functions"]}


def run_ir(text, *flags):
    """Run one raw translation unit through `--ir` and return its statuses."""
    with tempfile.TemporaryDirectory() as out:
        unit = Path(out) / "ret.ll"
        unit.write_text(text)
        report = Path(out) / "calls.json"
        subprocess.run([ROOT / ".lake/build/bin/klean-solve", "flow", "calls",
                        "--ir", unit, "--json", report, *flags],
                       cwd=ROOT, check=True)
        data = json.loads(report.read_text())
    return data, {row["name"]: row["status"] for row in data["functions"]}


def named(unit, **rows):
    return {(unit + ".ll", name): status.replace("_", "-") for name, status in rows.items()}


local = {
    **named("chains", mix="closed", clamp="closed", chain="closed", forward="closed",
            relay="closed", pick="closed", ratio="not_closed", uses_ratio="not_closed",
            flagged="not_closed", uses_flagged="not_closed", even="not_closed",
            odd="not_closed", pick_open="not_closed", replaceable="replaceable_definition",
            uses_replaceable="call_abi", external="external_call", dispatch="indirect_call",
            wrong_width="call_abi", indirect="indirect_call"),
    **named("provider", twice="closed", step="closed", via_step="closed", shared="closed",
            soft="replaceable_definition"),
    **named("user", uses_twice="external_call", outer="not_closed", uses_via="external_call",
            uses_soft="external_call"),
    **named("collide", step="closed", collides="external_call", uses_shared="external_call"),
    **named("twin", shared="closed"),
    **named("scalars", bounds="closed", bits="closed", same="closed", frozen="closed",
            zero_poison="not_closed", min_poison="not_closed", flag_open="not_closed",
            frozen_undef="unsupported_instruction", assumes="not_closed"),
    **named("lifetime", marked="closed", bad_marked="unsupported_instruction"),
    **named("bits", low_sum="closed", open_sum="not_closed", join="closed",
            overlap="not_closed", upper="closed", upper_signed="not_closed",
            halved="closed", widened="not_closed", bit="closed", bit_signed="not_closed",
            bit_wide="not_closed"),
}

data, status = run()
assert status == local, status
coverage = data["coverage"]
assert coverage["ClosedForProperty"] == coverage["ConditionallyMachineVerified"] == 22, coverage
assert data["closed_over_linked_definitions"] == 0, data

# Linking closes the unit-crossing chains, but only conditionally.
data, status = run("--link")
assert status == {**local,
                  **named("user", uses_twice="closed", outer="closed", uses_via="closed"),
                  **named("collide", collides="link_name_collision")}, status
coverage = data["coverage"]
assert coverage["ClosedForProperty"] == 22, coverage
assert coverage["ConditionallyMachineVerified"] == 25, coverage
assert {row["name"] for row in data["functions"] if row.get("linked")} == \
    {"uses_twice", "outer", "uses_via"}, data["functions"]
# Raw controls for #1616: a `ret` consumes exactly one typed operand.
# `ret i32 1, i32 2` must not parse as `ret i32 1`, so the surplus-operand
# function and its caller earn no closure; supported diagnostic metadata
# (`!dbg`) and pointer values with inner commas still parse as one operand.
IR = """
define i32 @ordinary() {
entry:
  ret i32 1
}

define i32 @surplus() {
entry:
  ret i32 1, i32 2
}

define i32 @uses_surplus() {
entry:
  %v = call i32 @surplus()
  ret i32 %v
}

define i32 @diagnosed() {
entry:
  ret i32 1, !dbg !1
}

define i32 @uses_diagnosed() {
entry:
  %v = call i32 @diagnosed()
  ret i32 %v
}

define ptr @ptr_ret() {
entry:
  ret ptr null
}

define ptr @uses_ptr() {
entry:
  %v = call ptr @ptr_ret()
  ret ptr %v
}
"""

data, status = run_ir(IR)
assert status == {"ordinary": "closed", "surplus": "control-flow",
                  "uses_surplus": "not-closed", "diagnosed": "closed",
                  "uses_diagnosed": "closed", "ptr_ret": "closed",
                  "uses_ptr": "closed"}, status
assert data["coverage"]["ClosedForProperty"] == 5, data["coverage"]

# A raw `.ll` entry rejects a return whose operand disagrees with the declared
# return type, in both directions, without losing valid controls.
returns = """target triple = "x86_64-unknown-linux-gnu"
define void @void_ok() {
entry:
  ret void
}
define i32 @int_ok() {
entry:
  ret i32 3
}
define i32 @void_in_int() {
entry:
  ret void
}
define void @value_in_void() {
entry:
  ret i32 3
}
define i32 @mixed_return(i1 %c) {
entry:
  br i1 %c, label %some, label %none
some:
  ret i32 1
none:
  ret void
}
define i32 @calls_bad() {
entry:
  %x = call i32 @void_in_int()
  ret i32 %x
}
"""
with tempfile.TemporaryDirectory() as tmp:
    src, report = Path(tmp) / "returns.ll", Path(tmp) / "calls.json"
    src.write_text(returns)
    subprocess.run([ROOT / ".lake/build/bin/klean-solve", "flow", "calls",
                    "--ir", src, "--json", report], cwd=ROOT, check=True)
    raw = json.loads(report.read_text())
raw_status = {row["name"]: row["status"] for row in raw["functions"]}
# The merged return-type guard runs first and reports the same three
# functions; their shape alone would also reject them.
assert raw_status == {"void_ok": "closed", "int_ok": "closed",
                      "void_in_int": "return-type", "value_in_void": "return-type",
                      "mixed_return": "return-type", "calls_bad": "not-closed"}, raw_status
assert raw["coverage"]["ClosedForProperty"] == 2, raw["coverage"]


# Raw controls for #1606: the explicit `ret` operand type is part of the
# definition. Only the matching function may contribute to LinkedReturn
# coverage; a caller relying on the mismatched definition must remain open.
IR = """
define i32 @match() {
entry:
  ret i32 1
}

define i32 @mismatch() {
entry:
  ret i8 1
}

define i32 @uses_match() {
entry:
  %v = call i32 @match()
  ret i32 %v
}

define i32 @uses_mismatch() {
entry:
  %v = call i32 @mismatch()
  ret i32 %v
}
"""

data, status = run_ir(IR)
assert status == {"match": "closed", "mismatch": "return-type",
                  "uses_match": "closed", "uses_mismatch": "not-closed"}, status
assert data["coverage"]["ClosedForProperty"] == 2, data["coverage"]

print("call closure ok")
