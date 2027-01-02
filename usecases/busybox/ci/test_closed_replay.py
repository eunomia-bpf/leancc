"""Replay real ELF inputs, holding the proposed route fixed across mutations."""
import json
import os
from pathlib import Path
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
        self.assertEqual(report["steps"], 1052)
        print(json.dumps(report, sort_keys=True), flush=True)

    def reject(self, index, pc, original, replacement):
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
            source = replay.proof(paths, self.images, self.rows, self.names, self.witness[0])
            result = replay.lean(source, directory, "Tampered.lean")
        # replay.lean redirects stderr to stdout. A resource failure proves nothing.
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("excessive memory consumption", result.stdout.lower())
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
