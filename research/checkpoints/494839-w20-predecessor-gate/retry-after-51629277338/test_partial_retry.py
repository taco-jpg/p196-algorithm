#!/usr/bin/env python3
"""Bounded Python fixtures for partial byte reuse; no Lean or checker invocation."""
import argparse, copy, hashlib, json, os, runpy, tempfile, unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
U = SimpleNamespace(**runpy.run_path(str(ROOT / "generic_cache.py")))
A = runpy.run_path(str(ROOT / "partial_retry.py"))
PINS = json.loads((ROOT / "PINS.json").read_text())
DIRECTORY = Path("/tmp/p196_frontier_partial_51629277338/validated")
BUNDLE = A["authenticate"](DIRECTORY, PINS, U)
HEAD = "a" * 40
INPUT = "b" * 64

class Reader:
    def __init__(self, repo):
        self.repo = repo
    def head(self):
        return HEAD
    def read(self, commit, path):
        if commit == HEAD:
            return (self.repo / path).read_bytes()
        if commit == PINS["retention"]["commit"]:
            name = Path(path).name
            assert name in ("PARTS.json", "restore_partial.py")
            return (ROOT / "fixtures" / name).read_bytes()
        raise AssertionError("Unbound fixture commit")

class PartialIntakeTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="p196_partial_fixture_")
        self.root = Path(self.temp.name)
        self.repo, self.runner = self.root / "repo", self.root / "runner"
        self.repo.mkdir(); self.runner.mkdir()
        self.reader = Reader(self.repo)
        self.cfg = copy.deepcopy(BUNDLE["original"])
        self.cfg["partial_retry"] = copy.deepcopy(PINS)
        self.cfg["current_import_closure_sha256"] = dict(BUNDLE["closure"])
        for module in BUNDLE["closure"]:
            path = "lean/" + module.replace(".", "/") + ".lean"
            raw = BUNDLE["files"]["sources/" + path]
            if module in PINS["repairs"]:
                raw = (ROOT / "fixtures" / (module.rsplit(".", 1)[1] + ".lean")).read_bytes()
                self.cfg["source_files"][path] = copy.deepcopy(PINS["repairs"][module]["new"])
                self.cfg["current_import_closure_sha256"][module] = U.digest(raw)
            self.write(self.repo, path, raw)
        self.write(self.repo, "lean/lean-toolchain", BUNDLE["files"]["evidence/lean-toolchain"])
        for name in ("verify.py", "lean_source.py"):
            self.write(self.repo, "tools/" + name, (ROOT / "fixtures" / name).read_bytes())
        self.write(self.repo, A["LEDGER"], BUNDLE["ledger_raw"])
        self.generic = {
            "status": "passed", "source_commit": HEAD, "inputs_sha256": INPUT,
            "installation": {"ledger_after_sha256": U.digest(BUNDLE["ledger_raw"])}}
        self.write_generic()

    def tearDown(self):
        self.temp.cleanup()

    def write(self, root, relative, raw):
        p = root / relative
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(raw)

    def write_generic(self):
        self.write(self.runner, "w20-generic-cache-intake.json", U.json_bytes(self.generic))

    def bind(self):
        return A["bind_current"](self.repo, self.reader, self.cfg, self.runner, INPUT, BUNDLE, U)

    def rejected(self):
        with self.assertRaises((U.IntakeError, OSError)):
            self.bind()

    def test_actual_archive_and_pins(self):
        self.assertEqual(len(BUNDLE["members"]), 591)
        self.assertEqual(len(BUNDLE["objects"]), 84)
        self.assertEqual(len(BUNDLE["prior"]), 40)
        self.assertEqual(U.digest(U.json_bytes(PINS)), A["PINS_SHA"])

    def test_actual_outputs_restore_and_ledger_unchanged(self):
        plan = self.bind()
        before = (self.repo / A["LEDGER"]).stat().st_mtime_ns
        actions = A["install_outputs"](self.repo, BUNDLE, plan, U)
        self.assertEqual(len(actions), 588)
        self.assertEqual((self.repo / A["LEDGER"]).read_bytes(), BUNDLE["ledger_raw"])
        self.assertEqual((self.repo / A["LEDGER"]).stat().st_mtime_ns, before)
        for name in actions:
            self.assertEqual((self.repo / "lean" / name).read_bytes(), BUNDLE["members"][name])
        for module in PINS["fresh_unreplayed"]:
            self.assertNotIn(module, U.ledger_data((self.repo / A["LEDGER"]).read_bytes()))
        receipt = A["receipt_data"](self.repo, self.reader, self.cfg, INPUT, BUNDLE, plan, actions, U)
        self.assertEqual(receipt["status"], A["STATUS"])
        self.assertFalse(receipt["acceptance_inferred"])
        self.assertEqual(receipt["ledger_before_sha256"], receipt["ledger_after_sha256"])
        self.assertEqual(len(receipt["attempt_object_resources"]), 84)
        for module in PINS["fresh_unreplayed"]:
            item = receipt["attempt_object_resources"][module]
            self.assertNotIn("accepted_key", item)
            self.assertGreater(item["same_object_attempt_seconds"], 0)
        for module in PINS["missing_modules"]:
            self.assertNotIn(module, receipt["objects"])

    def test_changed_unrepaired_source_rejected(self):
        module = PINS["fresh_unreplayed"][0]
        p = self.repo / "lean" / (module.replace(".", "/") + ".lean")
        p.write_bytes(p.read_bytes() + b"\n")
        self.rejected()

    def test_original_failed_source_rejected(self):
        module = next(iter(PINS["repairs"]))
        path = "lean/" + module.replace(".", "/") + ".lean"
        self.write(self.repo, path, BUNDLE["files"]["sources/" + path])
        self.rejected()

    def test_incorrect_closure_rejected(self):
        self.cfg["current_import_closure_sha256"][PINS["fresh_unreplayed"][0]] = "0" * 64
        self.rejected()

    def test_registry_scope_change_rejected(self):
        self.cfg["registry_files"]["unrelated.json"] = {}
        self.rejected()

    def test_toolchain_change_rejected(self):
        self.write(self.repo, "lean/lean-toolchain", b"leanprover/lean4:other\n")
        self.rejected()

    def test_verifier_change_rejected(self):
        self.write(self.repo, "tools/verify.py", b"changed\n")
        self.rejected()

    def test_current_ledger_change_rejected(self):
        self.write(self.repo, A["LEDGER"], BUNDLE["ledger_raw"] + b"\n")
        self.rejected()

    def test_generic_source_mismatch_rejected(self):
        self.generic["source_commit"] = "0" * 40
        self.write_generic()
        self.rejected()

    def test_generic_ledger_mismatch_rejected(self):
        self.generic["installation"]["ledger_after_sha256"] = "0" * 64
        self.write_generic()
        self.rejected()

    def test_missing_module_output_rejected(self):
        module = PINS["missing_modules"][0]
        name = next(p for p in A["module_paths"](module) if p.endswith(".olean"))
        self.write(self.repo, "lean/" + name, b"unbound")
        self.rejected()

    def test_symlink_output_rejected(self):
        module = PINS["fresh_unreplayed"][0]
        name = next(p for p in A["module_paths"](module) if p.endswith(".olean"))
        p = self.repo / "lean" / name
        p.parent.mkdir(parents=True, exist_ok=True)
        outside = self.root / "outside"
        outside.write_bytes(b"do not touch")
        p.symlink_to(outside)
        self.rejected()
        self.assertEqual(outside.read_bytes(), b"do not touch")

    def test_concurrent_ledger_change_rejected(self):
        plan = self.bind()
        self.write(self.repo, A["LEDGER"], BUNDLE["ledger_raw"] + b"\n")
        with self.assertRaises(U.IntakeError):
            A["install_outputs"](self.repo, BUNDLE, plan, U)
        self.assertFalse((self.repo / "lean/.lake/build").exists())

    def test_concurrent_output_change_rejected(self):
        plan = self.bind()
        name = next(iter(plan["outputs"]))
        self.write(self.repo, "lean/" + name, b"concurrent")
        with self.assertRaises(U.IntakeError):
            A["install_outputs"](self.repo, BUNDLE, plan, U)
        self.assertEqual((self.repo / "lean" / name).read_bytes(), b"concurrent")

    def test_retention_descriptor_mismatch_rejected(self):
        original = self.reader.read
        self.reader.read = lambda commit, path: (
            b"{}" if commit == PINS["retention"]["commit"] and path.endswith("PARTS.json")
            else original(commit, path))
        self.rejected()

    def test_outer_member_set_mismatch_rejected(self):
        globals_ = A["authenticate"].__globals__
        original = globals_["regular_tree"]
        with patch.dict(globals_, {"regular_tree": lambda directory, u: original(directory, u) | {"extra"}}):
            with self.assertRaises(U.IntakeError):
                A["authenticate"](DIRECTORY, PINS, U)

    def test_raw_metadata_mismatch_rejected(self):
        old = U.read_regular
        def altered(root, path, missing=False):
            raw = old(root, path, missing=missing)
            return raw + b"\n" if path == "artifact-source.json" else raw
        changed = SimpleNamespace(**{**vars(U), "read_regular": altered})
        with self.assertRaises(U.IntakeError):
            A["authenticate"](DIRECTORY, PINS, changed)

    def test_raw_archive_mismatch_rejected(self):
        old = U.read_regular
        def altered(root, path, missing=False):
            raw = old(root, path, missing=missing)
            return raw[:-1] + bytes([raw[-1] ^ 1]) if path == "lake.tar.zst" else raw
        changed = SimpleNamespace(**{**vars(U), "read_regular": altered})
        with self.assertRaises(U.IntakeError):
            A["authenticate"](DIRECTORY, PINS, changed)

    def test_unsafe_parent_rejected(self):
        link = self.root / "redirect"
        link.symlink_to(self.repo, target_is_directory=True)
        with self.assertRaises(OSError):
            U.read_regular(self.root, "redirect/lean/lean-toolchain")

if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(PartialIntakeTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    record = {"schema": "p196-partial-retry-python-fixtures-v1",
              "status": "passed" if result.wasSuccessful() else "failed",
              "tests": result.testsRun, "failures": len(result.failures), "errors": len(result.errors),
              "helper_sha256": U.digest((ROOT / "partial_retry.py").read_bytes()),
              "config_sha256": U.digest((ROOT / "PINS.json").read_bytes()),
              "original_archive_sha256": PINS["archive"]["sha256"],
              "original_source_commit": PINS["source_commit"],
              "compiler_or_checker_executed": False,
              "actual_cache_or_ledger_modified": False}
    (ROOT / "fixture-receipt.json").write_bytes(U.json_bytes(record))
    raise SystemExit(0 if result.wasSuccessful() else 1)
