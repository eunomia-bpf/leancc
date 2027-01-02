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
            cls.output = replay.discover(cls.paths, Path(tmp), comm=True)
        cls.reports = []

    @classmethod
    def tearDownClass(cls):
        if len(cls.reports) == 2:
            print(json.dumps({"tiers": replay.totals(cls.reports)}, sort_keys=True), flush=True)

    def test_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = replay.replay(self.paths, Path(tmp), self.witness)
        self.assertEqual(report["lean_exit"], 0)
        self.assertEqual(report["tiers"]["ClosedForProperty"], 1)
        self.assertEqual(report["steps"], 1052)
        print(json.dumps(report, sort_keys=True), flush=True)
        self.reports.append(report)

    def test_closed_output(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = replay.replay(self.paths, Path(tmp), self.output, comm=True)
        self.assertEqual(report["lean_exit"], 0)
        self.assertEqual(report["tiers"]["ClosedForProperty"], 1)
        self.assertEqual(report["steps"], 1494)
        self.assertEqual(report["output"]["current_comm"], [10] + [0]*15)
        self.assertEqual(report["exit"]["pc"], "0xffffffff81052b48")
        print(json.dumps(report, sort_keys=True), flush=True)
        self.reports.append(report)

    def reject(self, index, pc, original, replacement, comm=False):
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
            proposal, _ = self.output if comm else self.witness
            source = replay.proof(paths, self.images, self.rows, self.names, proposal, comm)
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

    def test_comm_payload(self):
        # Store 11 instead of the newline in the allocated buffer.
        self.reject(0, self.names[0]["echo_main"] + 0x64, "41 c6 07 0a", "41 c6 07 0b", True)

    def test_comm_source(self):
        # CMOVBE %rdx,%rsi selects address 1 instead of retaining the user pointer.
        self.reject(2, self.names[2]["_copy_from_user"] + 0x15,
                    "48 0f 47 f0", "48 0f 46 f2", True)

    def test_comm_target(self):
        k = self.names[2]
        self.reject(2, k["proc_pid_set_comm_operations"] + 32,
                    k["comm_write"].to_bytes(8, "little").hex(),
                    k["write_null"].to_bytes(8, "little").hex(), True)

    def test_comm_delivery(self):
        # Store DL instead of CL into the first byte of current->comm.
        self.reject(2, self.names[2]["memcpy_orig"] + 0x10c, "88 0f", "88 17", True)

    def test_comm_restore(self):
        self.reject(2, self.names[2]["syscall_return_via_sysret"] + 0x12, "58", "5a", True)

    def test_comm_exit_code(self):
        # Redirect the store four bytes past the exit code, leaving its sentinel intact.
        self.reject(2, self.names[2]["do_exit"] + 0x141,
                    "44 89 b3 f4 03 00 00", "44 89 b3 f8 03 00 00", True)
