"""Replay real ELF inputs, holding the proposed route fixed across mutations."""
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import closed_replay as replay


class ClosedReplayTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        keys = ("BUSYBOX", "MUSL_LIBC", "VMLINUX")
        if not all(os.environ.get(key) for key in keys):
            raise unittest.SkipTest("set BUSYBOX, MUSL_LIBC and VMLINUX for linked replay")
        cls.paths = [Path(os.environ[key]).resolve() for key in keys]
        cls.images, cls.rows, cls.names = replay.inputs(cls.paths)
        with tempfile.TemporaryDirectory() as tmp:
            cls.witness = replay.discover(cls.paths, Path(tmp))

    def test_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = replay.replay(self.paths, Path(tmp), self.witness)
        self.assertEqual(report["lean_exit"], 0)
        self.assertEqual(report["tiers"]["ClosedForProperty"], 1)
        self.assertEqual(report["steps"], 1053)
        print(json.dumps(report, sort_keys=True), flush=True)

    def reject(self, index, pc, original, replacement, handoff=False, found=None, edit=None):
        before, after = bytes.fromhex(original), bytes.fromhex(replacement)
        self.assertEqual(len(before), len(after))
        offset, = [off + pc - va for off, va, _, size, _, _ in self.images[index][1]
                   if va <= pc and pc + len(before) <= va + size]
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            paths = self.paths.copy()
            copy = directory / paths[index].name
            shutil.copyfile(paths[index], copy)
            paths[index] = copy
            with copy.open("r+b") as elf:
                elf.seek(offset)
                self.assertEqual(elf.read(len(before)), before)
                elf.seek(offset)
                elf.write(after)
            source = replay.proof(paths, self.images, self.rows, self.names, self.witness[0],
                                  found)
            if edit:
                source = edit(source)
            result = replay.lean(source, directory, "Tampered.lean")
        # replay.lean redirects stderr to stdout. A resource failure proves nothing.
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("excessive memory consumption", result.stdout.lower())
        if handoff:
            # The route still runs; only the named-target proposition is false.
            self.assertIn("proposition\n  handoff.Bound boot route\nis false", result.stdout)
            self.assertNotIn("route.check", result.stdout)
        else:
            self.assertIn("error: (kernel) application type mismatch", result.stdout)
            self.assertIn("decide ((route.check boot).isSome = true)", result.stdout)
        print(f"{pc:#x} Lean exit {result.returncode}, route rejected", flush=True)

    def test_write_null(self):
        # Replace MOV with a same-length XOR %eax,%eax (empty REX prefix).
        self.reject(2, self.names[2]["write_null"] + 4, "48 89 d0", "40 31 c0")

    def test_restore(self):
        # POP %rax -> POP %rdx loses the saved return value.
        self.reject(2, self.names[2]["syscall_return_via_sysret"] + 0x12, "58", "5a")

    def test_status(self):
        # SETNE -> SETE in the post-write status calculation.
        self.reject(0, self.names[0]["echo_main"] + 0x9f, "40 0f 95 c5", "40 0f 94 c5")

    def test_exit(self):
        # Change the syscall number in _Exit from exit_group to exit.
        self.reject(1, self.names[1]["_Exit"] + 3, "b8 e7 00 00 00", "b8 3c 00 00 00")

    # The final call is CALL rel32 at offset 13 of __x64_sys_exit_group.
    def final_call(self):
        pc = self.names[2]["__x64_sys_exit_group"] + 13
        rel = self.names[2]["do_group_exit"] - (pc + 5)
        return pc, (b"\xe8" + rel.to_bytes(4, "little", signed=True)).hex(" "), rel

    def test_removed_call(self):
        # A jmp to the same target keeps the successor, so only the opcode differs.
        pc, call, _ = self.final_call()
        self.reject(2, pc, call, "e9" + call[2:])

    def test_retargeted_call(self):
        pc, call, rel = self.final_call()
        other = (b"\xe8" + (rel + 4).to_bytes(4, "little", signed=True)).hex(" ")
        self.reject(2, pc, call, other)

    def test_masked_slot(self):
        # Change the file slot, then restore its value in RAM with an overlay
        # and drop the slot from the file-backed region.
        table, service = (self.names[2][n] for n in ("null_fops", "write_null"))
        va, pa = self.images[2][1][0][1:3]
        slot = table + replay.SLOT
        phys = slot - va + pa

        def mask(source):
            source, words = re.subn(r"  words := \[", f"  words := [({phys}, {service}), ", source)
            source, frozen = re.subn(
                r"  frozen := fun x => (.*)",
                rf"  frozen := fun x => !({phys} ≤ x.toNat && x.toNat < {phys + 8}) && (\1)", source)
            self.assertEqual((words, frozen), (1, 1))
            return source

        self.reject(2, slot, service.to_bytes(8, "little").hex(" "),
                    (service + 4).to_bytes(8, "little").hex(" "), handoff=True, edit=mask)

    def test_moved_slot_mapping(self):
        # Move only the virtual address of the slot's program header. The
        # pointer, the symbols and the physical image are unchanged.
        raw = self.paths[2].read_bytes()
        found = replay.handoff(self.paths[2])
        header = (int.from_bytes(raw[32:40], "little")
                  + found["load"] * int.from_bytes(raw[54:56], "little"))
        vaddr = int.from_bytes(raw[header+16:header+24], "little")
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            copy = directory / self.paths[2].name
            shutil.copyfile(self.paths[2], copy)
            with copy.open("r+b") as elf:
                elf.seek(header + 16)
                elf.write((vaddr + 0x1000).to_bytes(8, "little"))
            paths = self.paths[:2] + [copy]
            source = replay.proof(paths, self.images, self.rows, self.names, self.witness[0],
                                  found)
            result = replay.lean(source, directory, "Moved.lean")
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("proposition\n  handoff.Bound boot route\nis false", result.stdout)
        self.assertNotIn("route.check", result.stdout)

    def test_symbol_evidence(self):
        # A symbol table index that names another entry.
        found = replay.handoff(self.paths[2])
        found["callee"]["index"] += 1
        pc, call, _ = self.final_call()
        self.reject(2, pc, call, call, handoff=True, found=found)


if __name__ == "__main__":
    unittest.main()
