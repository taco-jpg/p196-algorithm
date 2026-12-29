#!/usr/bin/env python3
"""Owned discovery-source fixtures; no live process, Git, network or test-runner child."""
import argparse
import copy
import hashlib
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

parser = argparse.ArgumentParser()
parser.add_argument("--runner", required=True)
args, remaining = parser.parse_known_args()
RUNNER_PIN = {"bytes":41928,"sha256":"6eb3138ce7d7ed0321629b9e0e0266096979c1a6b97178ac930f405d857a656d","git_blob":"ad6ac8b18a2b9f1895132103a0f3cc8c391e476f"}
runner = Path(args.runner)
if runner.is_symlink() or runner.stat().st_nlink != 1 or runner.stat().st_size > 1048576:
    raise ValueError("Exact regular selected source fixture input")
raw = runner.read_bytes()
actual = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
          "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
if actual != RUNNER_PIN:
    raise ValueError("Selected runner source identity")
spec = importlib.util.spec_from_file_location("owned_discovery_controller", args.runner)
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)
sys.argv = [sys.argv[0], *remaining]


class DiscoveryControllerSourceTests(unittest.TestCase):
    def selection(self, count=1):
        files = [{"path": "tools/test_owned_%03d.py" % i, "mode": "100644",
                  "identity": C.pin(("# owned %d\n" % i).encode())} for i in range(count)]
        return {"commit": "1" * 40, "tree": "2" * 40,
                "tools_tree": C.tree_hash([(r["path"][6:], r["mode"], r["identity"]["git_blob"])
                                           for r in files]), "files": files,
                **{key: C.pin(b"owned review") for key in
                   ("source_review", "actual_review", "Root_adoption",
                    "import_closure_review", "Main32_Main33_selection")}}

    def result(self, count):
        runtime = {"path": "/owned/python", "version": [3, 12, 0]}
        printed = {"status": "passed" if count == 968 else "failed", "python": runtime["path"],
                   "version": runtime["version"], "cwd": "/owned/source",
                   "dont_write_bytecode": 1, "optimize": 0,
                   "ids": ["owned.C.test_%04d" % i for i in range(count)],
                   "collected_count": count, "unique_count": count,
                   "failed_imports": [], "declared_skips": [], "loader_errors": [],
                   "tests_executed_by_probe": 0}
        row = {"process_reaped": True, "group_absent": True, "timed_out": False,
               "leftover_descendants": False, "interruption_signal": None, "error": None,
               "returncode": 0 if count == 968 else 1, "capture_passed": count == 968,
               "streams": {"stdout": {"complete": True, "identity": C.pin(C.encoded(printed))},
                           "stderr": {"complete": True, "identity": C.pin(b"")}}}
        return row, printed, runtime

    def test_01_exact_968_is_collection_only(self):
        row, printed, runtime = self.result(968)
        value = C.validate_measurement(row, printed, runtime, Path("/owned/source"), "discovery")
        self.assertEqual(value["status"], "passed")
        self.assertTrue(value["measurement_complete"])
        self.assertFalse(value["Final11_admission"])
        self.assertEqual(value["tests_executed_by_program"], 0)

    def test_02_other_count_retains_failure_and_complete_ids(self):
        row, printed, runtime = self.result(996)
        value = C.validate_measurement(row, printed, runtime, Path("/owned/source"), "discovery")
        self.assertEqual(value["status"], "failed")
        self.assertEqual(value["outcome_kind"], "complete_count_mismatch")
        self.assertTrue(value["measurement_complete"])
        self.assertFalse(row["capture_passed"])
        self.assertEqual(row["returncode"], 1)
        self.assertEqual(value["ordered_ids"], C.pin(C.encoded(printed["ids"])))
        row["returncode"] = 0
        with self.assertRaises(ValueError):
            C.validate_measurement(row, printed, runtime, Path("/owned/source"), "discovery")

    def test_03_incomplete_stream_exit_and_cleanup_reject(self):
        for key, value in (("process_reaped", False), ("group_absent", False),
                           ("timed_out", True), ("leftover_descendants", True),
                           ("interruption_signal", 15), ("error", "owned failure")):
            row, printed, runtime = self.result(996)
            row[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                C.validate_measurement(row, printed, runtime, Path("/owned/source"), "discovery")
        row, printed, runtime = self.result(996)
        row["streams"]["stdout"]["complete"] = False
        with self.assertRaises(ValueError):
            C.validate_measurement(row, printed, runtime, Path("/owned/source"), "discovery")

    def test_04_duplicates_skips_imports_and_extra_output_reject(self):
        mutations = [
            lambda d: d["ids"].__setitem__(1, d["ids"][0]),
            lambda d: d.__setitem__("failed_imports", ["owned.Bad"]),
            lambda d: d.__setitem__("declared_skips", ["owned.Skip"]),
            lambda d: d.__setitem__("loader_errors", ["owned error"]),
            lambda d: d.__setitem__("collected_count", True),
            lambda d: d.__setitem__("tests_executed_by_probe", 1),
            lambda d: d.__setitem__("extra", "not an original field"),
        ]
        for mutate in mutations:
            row, printed, runtime = self.result(996)
            mutate(printed)
            with self.assertRaises(ValueError):
                C.validate_measurement(row, printed, runtime, Path("/owned/source"), "discovery")
        for raw in (b'{"ids":[]} trailing', b'{"ids":[],"ids":[]}'):
            with self.assertRaises(ValueError):
                C.parsed(raw)

    def test_05_exact_interpreter_and_original_flags_required(self):
        row, printed, runtime = self.result(968)
        alias = {key: printed[key] for key in ("python", "version", "cwd", "dont_write_bytecode", "optimize")}
        self.assertEqual(C.validate_measurement(row, alias, runtime, Path("/owned/source"),
                                                "interpreter")["status"], "passed")
        for key, value in (("python", "/other/python"), ("cwd", "/other"),
                           ("version", [3, 11, 0]), ("optimize", 1), ("dont_write_bytecode", False)):
            wrong = dict(alias)
            wrong[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                C.validate_measurement(row, wrong, runtime, Path("/owned/source"), "interpreter")

    def test_06_complete_tree_128_129_and_null_review_boundaries(self):
        self.assertEqual(len(C.snapshot_spec(self.selection(128))["files"]), 128)
        with self.assertRaises(ValueError):
            C.snapshot_spec(self.selection(129))
        for key, value in (("Main32_Main33_selection", None), ("tools_tree", "0" * 40)):
            selected = self.selection()
            selected[key] = value
            with self.assertRaises(ValueError):
                C.snapshot_spec(selected)

    def test_07_path_mode_identity_and_file_size_reject(self):
        for path in ("tools/../escape.py", "tools//bad.py", "elsewhere/test_a.py", "tools/./a.py"):
            selected = self.selection()
            selected["files"][0]["path"] = path
            with self.subTest(path=path), self.assertRaises(ValueError):
                C.snapshot_spec(selected)
        for change in ({"mode": "120000"}, {"identity": {"bytes": C.MIB + 1,
                      "sha256": "0" * 64, "git_blob": "0" * 40}}):
            selected = self.selection()
            selected["files"][0].update(change)
            with self.assertRaises(ValueError):
                C.snapshot_spec(selected)

    def test_08_raw_root_is_whole_typed_sorted_and_complete(self):
        raw = b"100644 README.md\0" + bytes.fromhex("1" * 40) + b"40000 tools\0" + bytes.fromhex("2" * 40)
        expected = hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        self.assertEqual(C.raw_root_entries(raw, expected)["tools"], {"mode": "40000", "git": "2" * 40})
        with self.assertRaises(ValueError):
            C.raw_root_entries(raw, "0" * 40)
        for bad in (raw[:-1], raw + b"100644 README.md\0" + bytes.fromhex("1" * 40)):
            identity = hashlib.sha1(b"tree " + str(len(bad)).encode() + b"\0" + bad).hexdigest()
            with self.assertRaises(ValueError):
                C.raw_root_entries(bad, identity)

    def test_09_real_files_require_modes_no_extra_and_no_symlink(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / ".git").mkdir()
            (root / "tools").mkdir()
            selected = self.selection()
            path = root / selected["files"][0]["path"]
            path.write_bytes(b"# owned 0\n")
            path.chmod(0o644)
            self.assertEqual(len(C.source_snapshot(root, selected)), 1)
            extra = root / "tools/extra.py"
            extra.write_bytes(b"# extra\n")
            with self.assertRaises(ValueError):
                C.source_snapshot(root, selected)
            extra.unlink()
            path.chmod(0o755)
            with self.assertRaises(ValueError):
                C.source_snapshot(root, selected)
            path.unlink()
            path.symlink_to(root / "missing")
            with self.assertRaises(ValueError):
                C.source_snapshot(root, selected)

    def test_10_full_identity_mutation_and_missing_file_reject(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / ".git").mkdir()
            (root / "tools").mkdir()
            selected = self.selection()
            path = root / selected["files"][0]["path"]
            with self.assertRaises(ValueError):
                C.source_snapshot(root, selected)
            path.write_bytes(b"# changed\n")
            path.chmod(0o644)
            with self.assertRaises(ValueError):
                C.source_snapshot(root, selected)


if __name__ == "__main__":
    unittest.main()
