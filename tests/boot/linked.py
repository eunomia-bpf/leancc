"""Exercise linked replay on assembled ranges, including aliases and rejected stores."""
import json
import os
import re
import struct
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOLVE = ROOT / ".lake/build/bin/klean-solve"


def check_range_bounds(work):
    source, elf, out = work / "jumps.S", work / "jumps", work / "bounds"
    cases = {
        "backward": ".Lnear: jmp 2f; 1: ret; 2: xor %eax,%eax; jmp 1b",
        "split": "test %edi,%edi; je 1f; jmp 2f; 1: inc %eax; 2: jmp backward",
        "skip_cycle": "jmp 2f; 1: jmp 1b; 2: ret",
        "self_loop": "1: jmp 1b",
        "cycle": "1: test %eax,%eax; je 2f; jmp 1b; 2: ret",
        "unaligned": "jmp 1f+1; 1: movl $1,%eax; ret",
        "outward": ("je .Lnear; jne far_target; jb backward+1; ja datum; "
                    "js zero_fill; jp tiny; ret"),
    }
    source.write_text(".text\n.globl backward\n" + "".join(
        f".type {name},@function\n{name}: {body}\n.size {name},.-{name}\n"
        for name, body in cases.items()) + """
.set outward_alias,outward
.set backward_alias,backward
.space 160,0x90
.type far_target,@function
far_target: movl %eax,(%rsi); ret
.size far_target,.-far_target
.type tiny,@function
tiny: movl $1,%eax
.size tiny,1
.data
.type datum,@function
datum: .byte 0xc3
.size datum,1
.bss
.type zero_fill,@function
zero_fill: .zero 1
.size zero_fill,1
""")
    subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,backward", source, "-o", elf],
                   check=True)
    result = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", out],
                                     cwd=ROOT, text=True)
    summary = json.loads(result)
    graph, = map(json.loads, (out / "conditional-write-exclusion.jsonl").read_text().splitlines())
    assert graph["symbols"] == ["outward", "outward_alias"] and not graph["residual"]
    exits = summary["conditional_targets"]
    assert exits["tiers"] == dict(Extracted=6, LocallyCertified=2,
                                  ConditionallyMachineVerified=2, ClosedForProperty=2), exits
    assert exits["negative"] == exits["positive"] == 1 and exits["targets"] == 2
    assert exits["missed"] == {"no_entry": 1, "no_complete_instruction": 3}
    back, forward = map(json.loads, (out / "conditional-targets.jsonl").read_text().splitlines())
    assert back["symbols"] == forward["symbols"] == ["outward", "outward_alias"]
    assert back["target_symbols"] == ["backward", "backward_alias"]
    assert forward["target_symbols"] == ["far_target"] and forward["first"] == "8906"
    assert len(back["branch"]) == 4 and len(forward["branch"]) == 12
    # Substitute another valid entry and its matching bytes, leaving the Jcc intact.
    proof = (out / "ConditionalTargets.lean").read_text()
    def destination(row):
        table, slot = row["target_symbol"]
        return (f"⟨{table}, {slot}, {int(row['target'], 16)}, {row['target_extent']}⟩, "
                f"{list(bytes.fromhex(row['first']))}")

    bad = work / "WrongTarget.lean"
    bad.write_text(proof.replace(destination(back), destination(forward)))
    rejected = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert rejected.returncode and "is false" in rejected.stdout, rejected.stdout
    report = summary["range_bound"]
    assert report["tiers"] == dict(Extracted=11, LocallyCertified=3,
                                   ConditionallyMachineVerified=3, ClosedForProperty=3)
    rows = [json.loads(line) for line in (out / "range-bounds.jsonl").read_text().splitlines()]
    assert {row["symbols"][0]: row["ranks"] for row in rows} == {
        "backward": [4, 1, 3, 2], "split": [4, 3, 2, 2, 1], "skip_cycle": [2, 0, 1]}
    assert all(row["steps"] == row["ranks"][0] for row in rows)
    # Forge a rank that fails to decrease on the first jump.
    bad = work / "BadRank.lean"
    proof = (out / "RangeBounds.lean").read_text()
    bad.write_text(proof.replace("[4, 1, 3, 2], 4", "[4, 1, 4, 2], 4"))
    rejected = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert rejected.returncode and "is false" in rejected.stdout, rejected.stdout


def check_halt_windows(work):
    source, elf, out = work / "idle.S", work / "idle", work / "halt"
    source.write_text(""".text
.globl _start
_start: sti; hlt; cli; hlt; sti; nop; ret
""")
    subprocess.run(["clang", "-nostdlib", "-no-pie", source, "-o", elf], check=True)
    report = json.loads(subprocess.check_output(
        [SOLVE, "linked", "--shadow", elf, "--work-dir", out], cwd=ROOT, text=True))
    assert report["halt_wake"]["tiers"]["ClosedForProperty"] == 1, report
    assert report["closed_by_opcode"] == {"sti": 1} and report["open_windows"] == {"successor": 1}
    row, = map(json.loads, (out / "halt-wake.jsonl").read_text().splitlines())
    assert row["bytes"] == "fbf4"
    # The byte check rejects CLI, and a mapping which ends before HLT.
    pc = int(row["pc"], 16)
    proof = (out / "ShadowReplay.lean").read_text()
    base = re.search(r"noncomputable def text(\d+)", proof).group(1)
    checks = work / "HaltRejects.lean"
    checks.write_text(proof + f"""
example : haltCheck binary text{base} {pc} = true := by decide +kernel
example : haltCheck binary text{base} {pc + 2} = false := by decide +kernel
example : haltCheck binary {{ text{base} with len := {pc + 1} - {base} }} {pc} = false := by
  decide +kernel
""")
    subprocess.run(["lake", "env", "lean", "-s131072", checks], cwd=ROOT, check=True,
                   stdout=subprocess.DEVNULL,
                   env=dict(os.environ, KLEAN_ELF=str(elf), KLEAN_SPANS=str(out / "spans.txt")))


def check_continuations(work):
    source, elf, out = work / "resume.S", work / "resume", work / "continued"
    cases = {
        "callee": "ret",
        "writer": "nop; call callee; nop; movl %eax,(%rdi); ret",
        "tail": "call callee; push %rax; pop %rdx; jmp callee",
        "clean": "call callee; pop %rax; ret",
        "split": "call callee; je callee; movb %al,(%rdi); ret",
        "indirect": "call *%rax; movl %eax,(%rdi); ret",
        "short_body": "call callee; movl %eax,(%rdi)",
    }
    source.write_text(".text\n.globl writer\n" + "".join(
        f".type {name},@function\n{name}: {body}\n.size {name},.-{name}\n"
        for name, body in cases.items()) + "ret\n.set writer_alias,writer\n")
    subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,writer", source, "-o", elf],
                   check=True)
    result = subprocess.check_output([SOLVE, "linked", elf, "--continuation-writes",
                                      "--work-dir", out], cwd=ROOT, text=True)
    report = json.loads(result)["continuation_writes"]
    full = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", work / "all"],
                                   cwd=ROOT, text=True)
    assert json.loads(full)["continuation_writes"] == report
    assert report["tiers"] == dict(Extracted=5, LocallyCertified=2,
                                   ConditionallyMachineVerified=2, ClosedForProperty=2), report
    assert report["missed"] == {"no_straight_exit": 2, "no_checked_store_plan": 1}
    writer, tail = map(json.loads, (out / "continuation-writes.jsonl").read_text().splitlines())
    assert writer["symbols"] == ["writer", "writer_alias"] and writer["stores"] == [4]
    assert tail["stores"] == [8] and tail["steps"] == 3
    pc = int(writer["pc"], 16)
    call = list(bytes.fromhex(writer["call"]))
    assert int(writer["site"], 16) + len(call) == pc
    proof = (out / "ContinuationWrites.lean").read_text()
    # A different displacement still decodes as CALL. A shifted continuation
    # still contains the complete store and RET. Neither claim matches this loaded call site.
    for old, new in [(str(call), str(call[:-1] + [call[-1] ^ 1])),
                     (f"{pc}, [[144], ", f"{pc + 1}, [")]:
        assert proof.count(old) == 1
        bad = work / "StaleContinuation.lean"
        bad.write_text(proof.replace(old, new))
        rejected = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert rejected.returncode and "is false" in rejected.stdout, rejected.stdout


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        check_continuations(work)
        check_range_bounds(work)
        check_halt_windows(work)
        elf = work / "image"
        source = work / "ranges.S"
        transfers = []
        expected = []
        for suffix, width, reg in (("b", 1, "%al"), ("w", 2, "%ax"), ("l", 4, "%eax")):
            for operand, port in (("%dx", "dx"), ("$255", 255)):
                transfers.extend([f"in{suffix} {operand}, {reg}", f"out{suffix} {reg}, {operand}"])
                expected.extend([("input", width, port), ("output", width, port)])
        expected.append(("input", 1, "dx"))
        cases = {
            "ports": "; ".join(transfers),
            "poll": "1: inb (%dx), %al; testb $0x20, %al; je 1b",
            "read": "endbr64; movq 8(%rdi), %rax; addq $1, %rax; ret",
            "transfer": "leaq 8(%rdi), %rsi; jmp read",
            "select_value": ("movzbl 8(%rdi,%r12,2), %eax; shrl $2, %eax; "
                             "cmpq $0, (%rsi); cmovne %edx, %eax; sete %cl; ret"),
            "split_path": ("endbr64; testq %rdi, %rdi; je 1f; movslq (%rdi), %rax; "
                           "ret; 1: xor %eax,%eax; ret"),
            "back_edge": "endbr64; 1: dec %ecx; jne 1b; ret",
            "branch_store": "endbr64; test %ecx,%ecx; je 1f; movl $1, (%rsi); 1: ret",
            "mid_instruction": "je 1f+1; 1: movl $1,%eax; ret",
            "outside": "jne read; ret",
            "mixed_middle": "jne read; je 1f+1; 1: movl $1,%eax; ret",
            "fall_store": "je read; movl %eax,(%rsi); ret",
            "fall_past_end": "jne read",
            "byte_store": "sete (%rdi); ret",
            "arithmetic": ("cmpb $0, (%rdi); addq %rax, (%rdi); adcl $1, 2(%rdi); "
                           "subw %cx, (%rdi); sbbb $1, (%rdi); testb %al, (%rdi); "
                           "setnz 1(%rdi); ret"),
            "logic": ("incq (%rsi); decl (%rsi); negw (%rsi); notb (%rsi); "
                      "andb $3, (%rsi); orl %eax, (%rsi); xorq %rdx, (%rsi); jmp read"),
            "locked": "movl %eax, (%rdi); lock incl (%rdi); ret",
            "shift_store": "shrl $1, (%rsi); ret",
            "write": "movq %rax, 8(%rdi); ret",
            "multi": ("movb $1, (%rsi); movw %ax, 2(%rsi,%rdi,2); "
                      "movl %eax, (%rsi); jmp read"),
            "stack": "pushq %rsp; movb $1, (%rsp); pushw %ax; popw %dx; popq %rsp; ret",
            "stack_mem": "pushq (%rsp); popq %r9; movl %r9d, (%rdi); jmp read",
            "pop_mem": "pushq %rax; popq (%rsp); ret",
            "truncated": "movq %rdx, (%rdi)",
            "trailing": "movq %rdx, (%rdi); ret; ret",
            "early": "ret; ret",
            "nested": "call read; ret",
            "flags": "cli; incq %gs:8(%rip); sti; popq %rax; sti; jmp read",
            "special": "cli; hlt; sti; rep movsb; cli; syscall",
            "short_frame": "endbr64; push %rbx; push %r12; subq $24,%rsp; nop",
            "long_frame": "push %rbp; subq $256,%rsp",
            "release": "push %rbx; addq $24,%rsp",
            "replace_sp": "push %rbx; movq %rax,%rsp",
            "negative": "push %rbx; subq $-8,%rsp",
            "unfinished": "xorl %eax, %eax",
        }
        source.write_text(".text\n.globl read\n" + "".join(
            f".type {name},@function\n{name}: {body}\n.size {name},.-{name}\n"
            for name, body in cases.items()) + ".globl alias_read\n.set alias_read,read\n"
            ".set long_transfer,transfer\n.size long_transfer,select_value-transfer+1\n"
            ".data\n.balign 8\n.quad read, alias_read, write, split_path, back_edge, branch_store, 0\n")
        subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,read", source, "-o", elf],
                       check=True)
        # Put every load segment at a different physical address.
        image = bytearray(elf.read_bytes())
        off, = struct.unpack_from("<Q", image, 32)
        stride, count = struct.unpack_from("<HH", image, 54)
        delta = 1 << 32
        for i in range(count):
            pos = off + stride * i
            if struct.unpack_from("<I", image, pos)[0] == 1:
                va, = struct.unpack_from("<Q", image, pos + 16)
                struct.pack_into("<Q", image, pos + 24, va + delta)
        elf.write_bytes(image)
        # A larger extent at the same address must not reuse the shorter symbol's slot.
        range_count = len(cases) + 1
        allocated = work / "allocated"
        result = subprocess.check_output([SOLVE, "linked", elf, "--saves", "--work-dir", allocated],
                                         cwd=ROOT, text=True)
        assert json.loads(result)["allocated"]["tiers"] == dict(
            Extracted=range_count, LocallyCertified=2, ConditionallyMachineVerified=2,
            ClosedForProperty=2)
        frames = [json.loads(line) for line in (allocated / "allocated.jsonl").read_text().splitlines()]
        assert [(r["symbols"], r["registers"], r["reserved"], r["written"]) for r in frames] == [
            (["short_frame"], ["rbx", "r12"], 24, 16), (["long_frame"], ["rbp"], 256, 8)]
        # Keep the actual ELF bytes in each claim. A stale amount and a
        # different RSP operation must both fail the instruction lift.
        proof = (allocated / "Allocated.lean").read_text()

        def reject_frame(old, new):
            assert proof.count(old) == 1
            bad = allocated / "WrongReservation.lean"
            bad.write_text(proof.replace(old, new))
            rejected = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            assert rejected.returncode and "is false" in rejected.stdout, rejected.stdout

        reject_frame("], 256, 7", "], 128, 7")
        short = frames[0]
        end = short["offset"] + sum(short["widths"])
        original = image[end-4:end]
        changed = bytearray(original)
        changed[2] ^= 0x28  # SUB /5 to ADD /0, same operand, width and immediate.
        elf.write_bytes(image[:end-4] + changed + image[end:])
        reject_frame(str(list(original)), str(list(changed)))
        elf.write_bytes(image)
        out = work / "result"
        result = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", out],
                                         cwd=ROOT, text=True)
        report = json.loads(result)
        # All four external edges land at an entry. Only one source is write-free
        # with valid internal boundaries on every path.
        assert report["conditional_targets"]["tiers"]["ClosedForProperty"] == 4
        assert report["conditional_write_exclusion"]["tiers"] == dict(
            Extracted=4, LocallyCertified=1, ConditionallyMachineVerified=1, ClosedForProperty=1)
        graph, = map(json.loads, (out / "conditional-write-exclusion.jsonl").read_text().splitlines())
        assert graph["symbols"] == ["outside"] and graph["widths"] in ([2, 1], [6, 1]), graph
        assert image[graph["offset"]:graph["offset"] + graph["size"]].hex() == graph["bytes"]
        totals = report["tiers"]
        assert totals["Extracted"] == range_count and totals["ClosedForProperty"] == 7
        linked = [json.loads(line) for line in (out / "linked.jsonl").read_text().splitlines()]
        prefixes = [row for row in linked if "extent" in row]
        transfer = next(row for row in linked if row["symbols"] == ["transfer"])
        assert [(row["symbols"], row["bytes"], row["extent"]) for row in prefixes] == [
            (["long_transfer"], transfer["bytes"], transfer["size"] + 1),
            (["early"], "c3", 2)]
        assert report["translated"]["tiers"]["Extracted"] == range_count
        assert report["translated"]["tiers"]["ClosedForProperty"] == 3
        physical = [json.loads(line) for line in (out / "translated.jsonl").read_text().splitlines()]
        assert len(physical) == 3
        prefixes = report["translated"]["prefixes"]
        assert prefixes["tiers"] == dict(Extracted=range_count, LocallyCertified=3,
                                        ConditionallyMachineVerified=3, ClosedForProperty=3)
        assert prefixes["largest"] == 6
        assert {tuple(r["symbols"]): r["prefix_steps"] for r in physical} == {
            ("alias_read", "read"): 4, ("transfer",): 2, ("select_value",): 6}
        assert all(r["prefix_steps"] == len(r["widths"]) for r in physical)
        for row in physical:
            assert int(row["physical"], 16) == int(row["pc"], 16) + delta
            assert image[row["offset"]:row["offset"] + row["size"]].hex() == row["bytes"]
        # A proposed physical address is part of the checked theorem.
        bad = work / "WrongAddress.lean"
        proof = (out / "TranslatedReplay.lean").read_text()
        pa = int(physical[0]["physical"], 16)
        bad.write_text(proof.replace(f" {pa} ", f" {pa + 1} ", 1))
        rejected_pa = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT,
                                     env=dict(os.environ, LEAN_PATH=str(out)),
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert rejected_pa.returncode and "false" in rejected_pa.stdout, rejected_pa.stdout
        writes = report["writes"]
        assert writes["tiers"] == dict(Extracted=range_count, LocallyCertified=9,
                                       ConditionallyMachineVerified=9, ClosedForProperty=9)
        assert writes["store_widths"] == {"1": 7, "2": 4, "4": 7, "8": 7}
        assert writes["step_count"]["tiers"] == writes["tiers"]
        stores = [json.loads(line) for line in (out / "writes.jsonl").read_text().splitlines()]
        assert {r["symbols"][0]: r["stores"] for r in stores} == {
            "write": [8], "multi": [1, 2, 4], "byte_store": [1], "locked": [4, 4],
            "arithmetic": [8, 4, 2, 1, 1], "logic": [8, 4, 2, 1, 1, 4, 8],
            "stack": [8, 1, 2], "stack_mem": [8, 4], "trailing": [8]}
        # Only the prefix through the first return is covered, under the real symbol size.
        tail, = (r for r in stores if "extent" in r)
        assert tail["symbols"] == ["trailing"] and tail["extent"] == tail["size"] + 1
        # A same-size change to the store displacement invalidates the original proof.
        off = next(r["offset"] for r in stores if r["symbols"] == ["write"])
        modified = image.copy()
        modified[off + 3] ^= 1
        elf.write_bytes(modified)
        stale = subprocess.run(["lake", "env", "lean", out / "Writes.lean"], cwd=ROOT,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert stale.returncode and "decide" in stale.stdout, stale.stdout
        elf.write_bytes(image)
        # Keep the executable unchanged and alter one claimed field of a
        # generated receipt. A stale store width or symbol slot must fail the
        # receipt proposition, while the original receipt still passes.
        proof = (out / "Writes.lean").read_text()
        marked = next(r for r in stores if r["symbols"] == ["write"])
        other = next(r for r in stores if r["symbols"] == ["multi"])
        assert marked["symbol"] != other["symbol"] and marked["stores"] == [8]

        def row_claim(row, *, stores=None, symbol=None, extent=None):
            raw = bytes.fromhex(row["bytes"])
            body, pos = [], 0
            for width in row["widths"]:
                body.append(list(raw[pos:pos + width]))
                pos += width
            assert pos == len(raw)
            claim = dict(table=row["table"], symbol=row["symbol"],
                         pc=int(row["pc"], 16), body=body, stores=row["stores"],
                         extent=row.get("extent", row["size"]))
            if stores is not None:
                claim["stores"] = stores
            if symbol is not None:
                claim["symbol"] = symbol
            if extent is not None:
                claim["extent"] = extent
            return (f"\u27e8{claim['table']}, {claim['symbol']}, {claim['pc']}, "
                    f"{claim['body']}, {claim['stores']}, {claim['extent']}\u27e9")

        def stale_claim(name, row, claim, proposition):
            path = work / f"{name}.lean"
            source = proof.replace(row_claim(row), claim)
            assert source != proof and claim in source
            path.write_text(source)
            result = subprocess.run(["lake", "env", "lean", path], cwd=ROOT,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    text=True)
            assert result.returncode and "decide" in result.stdout, result.stdout
            assert proposition in result.stdout and "is false" in result.stdout, result.stdout

        stale_claim("StaleWidth", marked, row_claim(marked, stores=[4]), "stores := [4]")
        stale_claim("StaleSymbol", marked, row_claim(marked, symbol=other["symbol"]),
                    f"symbol := {other['symbol']}")
        stale_claim("StaleExtent", tail, row_claim(tail, extent=tail["size"]),
                    f"extent := {tail['size']}")
        stack = next(r for r in stores if r["symbols"] == ["stack"])
        stale_claim("ReorderedPush", stack, row_claim(stack, stores=[2, 1, 8]),
                    "stores := [2, 1, 8]")
        intact = subprocess.run(["lake", "env", "lean", out / "Writes.lean"], cwd=ROOT,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert intact.returncode == 0, intact.stdout
        pointers = report["pointers"]
        assert pointers["landing"] == dict(Extracted=6, LocallyCertified=5,
                                           ConditionallyMachineVerified=5, ClosedForProperty=5)
        assert pointers["missed"] == {"no_landing": 1}
        assert pointers["write_exclusion"]["ClosedForProperty"] == 4
        assert pointers["complete_targets"] == 3 and pointers["targets"] == 4
        assert pointers["exits"] == {"return": 2, "conditional_graph": 2}
        slots = [json.loads(line) for line in (out / "pointers.jsonl").read_text().splitlines()]
        assert {r["symbols"][0] for r in slots if r.get("exit") == "conditional_graph"} == {
            "split_path", "back_edge"}
        assert [r["symbols"] for r in slots if "widths" not in r] == [["branch_store"]]
        bound = pointers["step_bound"]
        assert bound["tiers"] == dict(Extracted=6, LocallyCertified=3,
                                      ConditionallyMachineVerified=3, ClosedForProperty=3)
        assert bound["largest"] == 7 and bound["targets"] == 2
        assert [r.get("steps") for r in slots] == [4, 4, 7, None, None]
        assert [r["bound_index"] for r in slots if "bound_theorem" in r] == [0, 1, 2]
        # A stable back edge cannot be given a bound by changing the report.
        forged = work / "WrongBound.lean"
        proof = (out / "Pointers.lean").read_text()
        forged.write_text(proof.replace("some 7, none, none]", "some 7, some 4, none]"))
        rejected_bound = subprocess.run(["lake", "env", "lean", forged], cwd=ROOT,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert rejected_bound.returncode and "decide" in rejected_bound.stdout, rejected_bound.stdout
        # Fair exit is counted for the forward graphs only, never for a back edge.
        assert pointers["fair_exit"]["tiers"] == bound["tiers"]
        assert [r["exit_index"] for r in slots if "exit_theorem" in r] == [0, 1, 2]
        flags = "[true, true, true, false, false]"
        assert flags in proof
        forged = work / "WrongExit.lean"
        forged.write_text(proof.replace(flags, "[true, true, true, true, false]"))
        rejected_exit = subprocess.run(["lake", "env", "lean", forged], cwd=ROOT,
                                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert rejected_exit.returncode and "is false" in rejected_exit.stdout, rejected_exit.stdout
        rows = [json.loads(line) for line in (out / "linked.jsonl").read_text().splitlines()]
        assert {tuple(row["symbols"]): row["exit"] for row in rows} == {
            ("alias_read", "read"): "return", ("transfer",): "direct_jump",
            ("select_value",): "return", ("split_path",): "conditional_graph",
            ("early",): "return", ("long_transfer",): "direct_jump",
            ("back_edge",): "conditional_graph"}
        mixed = report["interleaved"]
        # A prefix has no symbol-bound receipt.
        assert mixed["tiers"] == dict(totals, LocallyCertified=5, ConditionallyMachineVerified=5,
                                      ClosedForProperty=5) and mixed["exits"]["conditional_graph"] == 2
        # Only straight-line receipts carry a selected-step count.
        selected = {row["symbols"][0]: row["selected_steps"]
                    for row in rows if "selected_steps" in row}
        assert set(selected) == {"alias_read", "early", "transfer", "long_transfer", "select_value"}
        assert selected["alias_read"] == 4 and selected["transfer"] == 2
        assert report["selected_step_bound"]["tiers"]["ClosedForProperty"] == 5
        assert all(f"theorem {row['selected_theorem']} : LinkedBlock.SelectedBounded"
                   in (out / "LinkedReplay.lean").read_text()
                   for row in rows if "selected_theorem" in row)
        shared = [json.loads(line) for line in (out / "interleaved.jsonl").read_text().splitlines()]
        assert [r["pc"] for r in shared] == [r["pc"] for r in rows if "extent" not in r]
        for row in shared:
            assert image[row["offset"]:row["offset"] + row["size"]].hex() == row["bytes"]
            assert "steps" not in row
        # Changing the proposed loop displacement must break the ELF byte proof.
        loop = next(r for r in shared if "back_edge" in r["symbols"])
        proof = (out / "InterleavedReplay.lean").read_text()
        branch = list(bytes.fromhex(loop["bytes"])[-3:-1])
        assert branch[0] == 0x75 and branch[1] > 127
        bad = work / "WrongBranch.lean"
        bad.write_text(proof.replace(str(branch), str([branch[0], 0]), 1))
        rejected_branch = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT,
                                         env=dict(os.environ, LEAN_PATH=str(out)),
                                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert rejected_branch.returncode and "false" in rejected_branch.stdout, rejected_branch.stdout
        report = json.loads(result)["ports"]
        assert report["layout_checked"] and set(report["tiers"].values()) == {len(expected)}
        ports = [json.loads(line) for line in (out / "ports.jsonl").read_text().splitlines()]
        assert [(r["direction"], r["width"], r["port"]) for r in ports] == expected
        serial = report["serial"]
        assert set(serial["tiers"].values()) == {1}
        batch, = serial["batches"]
        assert batch["inputs"] == [ports[0]["pc"], ports[-1]["pc"]]
        assert batch["outputs"] == [ports[1]["pc"]]
        focused = subprocess.check_output(
            [SOLVE, "linked", "--ports", elf, "--work-dir", work / "io"], cwd=ROOT, text=True)
        assert json.loads(focused)["ports"] == report
        assert list(batch["tests"].values()) == [32]
        # An incorrect readiness mask must fail against the original load map.
        pc = int(next(iter(batch["tests"])), 16)
        source = (out / "SerialReplay.lean").read_text()
        bad = work / "WrongMask.lean"
        bad.write_text(source.replace(f"⟨{pc}, 32⟩", f"⟨{pc}, 64⟩"))
        stale = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT,
                               env=dict(os.environ, LEAN_PATH=str(out)),
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert stale.returncode and "false" in stale.stdout, stale.stdout
        shadow = work / "shadow"
        checked = json.loads(subprocess.check_output(
            [SOLVE, "linked", "--shadow", elf, "--work-dir", shadow], cwd=ROOT, text=True))
        assert checked["tiers"]["Extracted"] == 6 and checked["tiers"]["ClosedForProperty"] == 3
        assert checked["closed_by_opcode"] == {"sti": 2, "cli": 1}
        assert checked["open_windows"] == {"successor": 3}
        spans = [json.loads(line) for line in (shadow / "shadow.jsonl").read_text().splitlines()]
        assert [row["op"] for row in spans] == ["cli", "sti", "sti"]
        assert spans[0]["bytes"] == "fa6548ff0508000000" and spans[1]["bytes"] == "fb58"
        bound = json.loads(result)["step_bound"]
        assert bound["tiers"]["Extracted"] == range_count
        assert bound["tiers"]["ClosedForProperty"] == 6 and bound["largest"] == 7
        steps = {row["symbols"][0]: row["steps"] for row in rows if "steps" in row}
        assert set(steps) == {"alias_read", "early", "transfer", "long_transfer", "select_value", "split_path"}
        assert steps["alias_read"] == 4 and steps["transfer"] == 2
        # Reverse the direction of the memory move, retaining the same length.
        load = bytes.fromhex("488b4708")
        assert image.count(load) == 1
        # Replace one port instruction with a same-size NOP pair.
        pattern = bytes.fromhex("eceee4ffe6ff")
        assert image.count(pattern) == 1
        mutated = image.replace(pattern, bytes.fromhex("eceee4ff9090"))
        # Reversing the branch preserves port coverage but invalidates polling.
        mutated = mutated.replace(bytes.fromhex("a82074fb"), bytes.fromhex("a82075fb"))
        elf.write_bytes(mutated.replace(load, bytes.fromhex("48894708")))
        changed = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", work / "changed"],
                                          cwd=ROOT, text=True)
        changed_writes = json.loads(changed)["writes"]["tiers"]["ClosedForProperty"]
        assert changed_writes == writes["tiers"]["ClosedForProperty"] + 1
        assert json.loads(changed)["tiers"]["ClosedForProperty"] == 6
        assert json.loads(changed)["interleaved"]["tiers"]["ClosedForProperty"] == 4
        assert json.loads(changed)["translated"]["tiers"]["ClosedForProperty"] == 2
        assert json.loads(changed)["translated"]["prefixes"]["tiers"]["ClosedForProperty"] == 2
        assert json.loads(changed)["ports"]["tiers"]["ClosedForProperty"] == len(expected) - 1
        assert json.loads(changed)["ports"]["serial"]["tiers"]["ClosedForProperty"] == 0
        after = json.loads(changed)["pointers"]
        assert after["landing"] == pointers["landing"]
        assert after["write_exclusion"]["ClosedForProperty"] == 2
        assert after["exits"] == {"conditional_graph": 2}
        assert after["step_bound"]["tiers"]["ClosedForProperty"] == 1
        assert after["step_bound"]["targets"] == 1

        # The original receipt must reject changes in code, slot or symbol extent.
        def rejected():
            stale = subprocess.run(["lake", "env", "lean", out / "Pointers.lean"],
                                   cwd=ROOT, stdout=subprocess.PIPE, text=True)
            assert stale.returncode and "decide" in stale.stdout, stale.stdout

        rejected()
        # A different conditional edge leaves the landing and slot intact.
        loop = bytes.fromhex(next(r["bytes"] for r in slots if "back_edge" in r["symbols"]))
        assert image.count(loop) == 1 and loop[-3] == 0x75
        elf.write_bytes(image.replace(loop, loop[:-2] + bytes([0, loop[-1]])))
        rejected()
        pc = int(next(r["pc"] for r in rows if "read" in r["symbols"]), 16).to_bytes(8, "little")
        sections = subprocess.check_output(["objdump", "-h", elf], text=True)
        off = next(int(line.split()[5], 16) for line in sections.splitlines()
                   if line.split()[1:2] == [".data"])
        assert image[off:off+16] == pc * 2
        elf.write_bytes(image[:off] + bytes(8) + image[off+8:])
        rejected()

        pointer = slots[0]
        shoff, = struct.unpack_from("<Q", image, 40)
        stride, = struct.unpack_from("<H", image, 58)
        table, = struct.unpack_from("<Q", image, shoff + pointer["table"] * stride + 24)
        size = table + pointer["symbol"] * 24 + 16
        elf.write_bytes(image[:size] + bytes(8) + image[size+8:])
        rejected()


if __name__ == "__main__":
    main()
