#!/usr/bin/env python3
"""Bounded Python-only fixtures for selective Generic intake.

The historical bundle is the real immutable accepted bundle. Temporary
checkouts and an explicitly synthetic unrelated ledger marker exercise
preservation and rejection; they grant no Lean verification credit.
No compiler, checker, solver, live cache, or repository ref is executed or changed.
"""
from __future__ import annotations

import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import time
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("selective_generic_cache", HERE / "generic_cache.py")
intake = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake)
FINAL_REGISTRY = "{\n  \"W20Terminal53CarryBoundary\": {\n    \"id\": \"W20Terminal53CarryBoundary\",\n    \"title\": \"Whole-word moving-edge carry obstructions for actual third1 and16\",\n    \"modules\": [\n      \"P196.W20ScalarT240.MovingNineTail\",\n      \"P196.W20ScalarT240.Terminal53BranchOneFinite\",\n      \"P196.W20ScalarT240.Terminal53BranchOne\",\n      \"P196.W20ScalarT240.Terminal53CarrySixteen\"\n    ],\n    \"roots\": [\n      \"P196.W20ScalarT240.Terminal53BranchOne\",\n      \"P196.W20ScalarT240.Terminal53CarrySixteen\"\n    ],\n    \"endpoints\": [\n      \"W20ScalarT240.MovingNineTail.moving_nine_tail_impossible\",\n      \"W20ScalarT240.MovingNineTail.moving_nine_tail_dual_impossible\",\n      \"W20ScalarT240.Terminal53BranchOne.one_source_of_edge\",\n      \"W20ScalarT240.Terminal53BranchOne.caps_phase53_one_high_nonzero\",\n      \"W20ScalarT240.Terminal53BranchOne.caps_phase53_third_ne_one_of_zero_inlet\",\n      \"W20ScalarT240.Terminal53CarrySixteen.caps_phase53_sixteen_high_ne_one\",\n      \"W20ScalarT240.Terminal53CarrySixteen.caps_phase53_third_ne_sixteen_of_one_inlet\"\n    ],\n    \"scope\": \"A complementary low/high source carry pair after a displayed9 cannot agree with the same shifted target high carry on an actual moving clock-one edge: propagation reaches two source endpoint carries that must equal the SAME scalarCarry t. Original caps imply actual third53=1 has H53(3)!=0 and actual third53=16 has H53(3)!=1, independently at offsets0,80,160. Conditional exclusions retain ordinary target zero/one-port implications explicitly. No pending peer import, extra width hypothesis, scalar-period assumption, frozen mask, cap witness or P196 decision.\"\n  }\n}\n".encode()
FINAL_REGISTRY_SOURCE = "290654db9ab6a13dedd0c756e68ce3bdd62ffb7c"
SYNTHETIC_MARKER = "Fixture.Unrelated.NotAProof"
SYNTHETIC_VALUE = "a" * 64


def put(root, relative, raw):
    path = root / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)


def git(root, *args):
    return subprocess.run(["git", *args], cwd=root, check=True, capture_output=True).stdout


class Fixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.outer = Path.cwd().resolve()
        cls.bundle = intake.authenticate_bundle(intake.GitReader(cls.outer))

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="generic-selective-fixture-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name) / "checkout"
        self.root.mkdir()
        self.outside = Path(self.temp.name) / "outside"
        self.outside.mkdir()
        self.sentinel = self.outside / "sentinel"
        self.sentinel.write_bytes(b"outside content must remain unchanged\n")
        source_paths = []
        for relative, raw in self.bundle["sources"].items():
            if relative == intake.PINS["standalone_registry_path"]:
                continue
            put(self.root, relative, raw)
            source_paths.append(relative)
        for relative, raw in self.bundle["config_bytes"].items():
            if raw is not None:
                put(self.root, relative, raw)
                source_paths.append(relative)
        final_path = "lean/registry.d/" + intake.PINS["final_project"] + ".json"
        put(self.root, final_path, FINAL_REGISTRY)
        source_paths.append(final_path)
        git(self.root, "init", "--quiet")
        git(self.root, "add", "--", *source_paths)
        git(self.root, "-c", "user.name=Generic Fixture", "-c",
            "user.email=fixture@example.invalid", "commit", "--quiet", "-m",
            "Synthetic source-only fixture; no proof acceptance")
        self.reader = intake.GitReader(self.root)
        self.environment = patch.dict(os.environ, {"GITHUB_SHA": self.reader.head()})
        self.environment.start()
        self.addCleanup(self.environment.stop)
        final = intake.json_data(FINAL_REGISTRY)
        self.cfg = {
            "generic": intake.PINS,
            "projects": final,
            "registry_files": {final_path: {"bytes": len(FINAL_REGISTRY),
                                           "sha256": intake.digest(FINAL_REGISTRY)}},
            "source_files": {intake.SOURCE_PATH: {
                "bytes": len(self.bundle["sources"][intake.SOURCE_PATH]),
                "sha256": intake.PINS["source_sha256"],
                "git_blob": intake.PINS["source_blob"]}}}
        # Actual accepted dependency outputs; no invented proof objects or keys.
        for module in intake.PINS["dependency_modules"]:
            stem = ".lake/build/lib/lean/" + module.replace(".", "/")
            for suffix in (".olean", ".ilean", ".trace"):
                put(self.root, "lean/" + stem + suffix,
                    self.bundle["members"][stem + suffix])
        ledger = dict(self.bundle["ledger"])
        ledger.pop(intake.MODULE)
        ledger[SYNTHETIC_MARKER] = SYNTHETIC_VALUE
        put(self.root, intake.LEDGER_PATH, intake.json_bytes(ledger))

    def bind(self):
        return intake.bind_current_sources(self.root, self.reader, self.cfg, self.bundle)

    def no_target(self):
        for name in intake.TARGET_MEMBERS:
            self.assertFalse((self.root / "lean" / name).exists())

    def test_real_historical_authentication_and_selective_preservation(self):
        self.assertEqual(len(self.bundle["members"]), 50)
        before = (self.root / intake.LEDGER_PATH).read_bytes()
        self.bind()
        plan = intake.installation_plan(self.root, self.bundle)
        result = intake.install_selected(self.root, self.bundle, plan)
        self.assertEqual(len(result["outputs"]), 7)
        self.assertEqual(set(result["outputs"].values()), {"created"})
        after = intake.ledger_data((self.root / intake.LEDGER_PATH).read_bytes())
        old = intake.ledger_data(before)
        self.assertEqual({k: v for k, v in after.items() if k != intake.MODULE}, old)
        self.assertEqual(after[intake.MODULE], self.bundle["ledger"][intake.MODULE])
        self.assertEqual(after[SYNTHETIC_MARKER], SYNTHETIC_VALUE)
        self.assertFalse((self.root / intake.PINS["standalone_registry_path"]).exists())
        for name in intake.TARGET_MEMBERS:
            self.assertEqual((self.root / "lean" / name).read_bytes(),
                             self.bundle["members"][name])

    def test_idempotent_install_preserves_exact_ledger_bytes(self):
        self.bind()
        intake.install_selected(self.root, self.bundle,
                                intake.installation_plan(self.root, self.bundle))
        before = (self.root / intake.LEDGER_PATH).read_bytes()
        result = intake.install_selected(self.root, self.bundle,
                                        intake.installation_plan(self.root, self.bundle))
        self.assertEqual(result["ledger_action"], "unchanged")
        self.assertEqual(set(result["outputs"].values()), {"unchanged"})
        self.assertEqual((self.root / intake.LEDGER_PATH).read_bytes(), before)

    def test_modified_current_source_rejected_without_cache_write(self):
        target = self.root / intake.SOURCE_PATH
        target.write_bytes(target.read_bytes() + b"\n-- fixture modification\n")
        before = (self.root / intake.LEDGER_PATH).read_bytes()
        with self.assertRaises(intake.IntakeError):
            self.bind()
        self.no_target()
        self.assertEqual((self.root / intake.LEDGER_PATH).read_bytes(), before)

    def test_changed_dependency_object_and_ledger_rejected(self):
        self.bind()
        module = intake.PINS["dependency_modules"][0]
        path = self.root / ("lean/.lake/build/lib/lean/" + module.replace(".", "/") + ".olean")
        path.write_bytes(path.read_bytes() + b"tampered")
        before = (self.root / intake.LEDGER_PATH).read_bytes()
        with self.assertRaises(intake.IntakeError):
            intake.installation_plan(self.root, self.bundle)
        self.no_target()
        self.assertEqual((self.root / intake.LEDGER_PATH).read_bytes(), before)
        relative = ".lake/build/lib/lean/" + module.replace(".", "/") + ".olean"
        path.write_bytes(self.bundle["members"][relative])
        changed = intake.ledger_data(before)
        changed[module] = "0" * 64
        put(self.root, intake.LEDGER_PATH, intake.json_bytes(changed))
        with self.assertRaises(intake.IntakeError):
            intake.installation_plan(self.root, self.bundle)
        self.no_target()

    def test_missing_dependency_trace_rejected(self):
        module = intake.PINS["dependency_modules"][1]
        path = self.root / ("lean/.lake/build/lib/lean/" + module.replace(".", "/") + ".trace")
        path.unlink()
        with self.assertRaises(FileNotFoundError):
            intake.installation_plan(self.root, self.bundle)
        self.no_target()

    def test_temporary_registry_and_missing_endpoint_rejected(self):
        old = intake.PINS["standalone_registry_path"]
        put(self.root, old, self.bundle["sources"][old])
        with self.assertRaises(intake.IntakeError):
            self.bind()
        (self.root / old).unlink()
        final_path = "lean/registry.d/" + intake.PINS["final_project"] + ".json"
        changed = intake.json_data(FINAL_REGISTRY)
        changed[intake.PINS["final_project"]]["endpoints"].remove(intake.PINS["endpoints"][0])
        raw = intake.json_bytes(changed)
        put(self.root, final_path, raw)
        git(self.root, "add", "--", final_path)
        git(self.root, "-c", "user.name=Generic Fixture", "-c",
            "user.email=fixture@example.invalid", "commit", "--quiet", "-m", "Fixture missing endpoint")
        self.reader = intake.GitReader(self.root)
        os.environ["GITHUB_SHA"] = self.reader.head()
        self.cfg["projects"] = changed
        self.cfg["registry_files"][final_path] = {"bytes": len(raw), "sha256": intake.digest(raw)}
        with self.assertRaises(intake.IntakeError):
            self.bind()
        self.no_target()

    def test_conflicting_target_object_or_key_rejected(self):
        name = intake.TARGET_MEMBERS[0]
        put(self.root, "lean/" + name, b"conflicting target")
        before = (self.root / intake.LEDGER_PATH).read_bytes()
        with self.assertRaises(intake.IntakeError):
            intake.installation_plan(self.root, self.bundle)
        self.assertEqual((self.root / intake.LEDGER_PATH).read_bytes(), before)
        (self.root / "lean" / name).unlink()
        changed = intake.ledger_data(before)
        changed[intake.MODULE] = "0" * 64
        put(self.root, intake.LEDGER_PATH, intake.json_bytes(changed))
        with self.assertRaises(intake.IntakeError):
            intake.installation_plan(self.root, self.bundle)
        self.no_target()

    def test_leaf_symlink_and_ledger_symlink_rejected(self):
        sentinel = self.sentinel.read_bytes()
        name = intake.TARGET_MEMBERS[0]
        path = self.root / "lean" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.symlink_to(self.sentinel)
        with self.assertRaises(OSError):
            intake.installation_plan(self.root, self.bundle)
        path.unlink()
        ledger = self.root / intake.LEDGER_PATH
        ledger.unlink()
        ledger.symlink_to(self.sentinel)
        with self.assertRaises(OSError):
            intake.installation_plan(self.root, self.bundle)
        self.assertEqual(self.sentinel.read_bytes(), sentinel)

    def test_parent_symlink_confined_and_hardlink_not_overwritten(self):
        parent = self.root / "lean/.lake/build/ir"
        parent.parent.mkdir(parents=True, exist_ok=True)
        parent.symlink_to(self.outside, target_is_directory=True)
        sentinel = self.sentinel.read_bytes()
        with self.assertRaises(OSError):
            intake.installation_plan(self.root, self.bundle)
        self.assertEqual(self.sentinel.read_bytes(), sentinel)
        parent.unlink()
        # Replacing an allowed old hardlink must not modify the shared inode.
        inside = self.root / "hardlink-target"
        os.link(self.sentinel, inside)
        intake.atomic_write(self.root, "hardlink-target", b"replacement\n", sentinel)
        self.assertEqual(self.sentinel.read_bytes(), sentinel)
        self.assertEqual(inside.read_bytes(), b"replacement\n")

    def test_changed_ledger_after_plan_not_overwritten(self):
        self.bind()
        plan = intake.installation_plan(self.root, self.bundle)
        changed = dict(plan["ledger"])
        changed["Fixture.Concurrent.NotAProof"] = "b" * 64
        changed_raw = intake.json_bytes(changed)
        put(self.root, intake.LEDGER_PATH, changed_raw)
        with self.assertRaises(intake.IntakeError):
            intake.install_selected(self.root, self.bundle, plan)
        self.no_target()
        self.assertEqual((self.root / intake.LEDGER_PATH).read_bytes(), changed_raw)

    def test_pinned_archive_and_resource_tamper_rejected(self):
        real = intake.GitReader(self.outer)
        class AlteredReader:
            def __init__(self, selected):
                self.selected = selected
            def read(self, ref, path, optional=False):
                raw = real.read(ref, path, optional=optional)
                if (ref, path) == self.selected:
                    return raw + b"tamper"
                return raw
        selected = [
            (intake.PINS["retention_commit"], intake.PINS["retained_root"] + "/" + intake.PINS["zip"]["name"]),
            (intake.PINS["receipt_commit"], intake.PINS["receipt_root"] + "/resource.json")]
        for pair in selected:
            with self.subTest(pair=pair), self.assertRaises(intake.IntakeError):
                intake.authenticate_bundle(AlteredReader(pair))
        self.no_target()

    def test_inner_tar_symlink_rejected_without_extraction(self):
        manifest = self.bundle["manifest"]["archive"]["members"]
        buffer = io.BytesIO()
        selected = intake.TARGET_MEMBERS[0]
        with tarfile.open(fileobj=buffer, mode="w:gz") as archive:
            for name, raw in self.bundle["members"].items():
                entry = tarfile.TarInfo(name)
                if name == selected:
                    entry.type = tarfile.SYMTYPE
                    entry.linkname = str(self.sentinel)
                    archive.addfile(entry)
                else:
                    entry.size = len(raw)
                    archive.addfile(entry, io.BytesIO(raw))
        sentinel = self.sentinel.read_bytes()
        with self.assertRaises(intake.IntakeError):
            intake.read_tar(buffer.getvalue(), manifest)
        self.assertEqual(self.sentinel.read_bytes(), sentinel)
        self.no_target()

    def test_prior_resource_stays_bound_to_exact_accepted_object(self):
        accepted = self.bundle["accepted"]
        resource = self.bundle["resource"]
        self.assertEqual(resource["source_commit"], intake.PINS["source_commit"])
        self.assertEqual(resource["module_totals_seconds"][intake.MODULE],
                         intake.PINS["compile_replay_seconds"])
        self.assertEqual(accepted["object"][".olean"], self.bundle["objects"][intake.MODULE][".olean"])
        self.assertEqual(accepted["object"][".trace"], self.bundle["objects"][intake.MODULE][".trace"])
        self.assertEqual(intake.digest(self.bundle["raw_resource"]),
                         intake.PINS["receipts"]["resource.json"]["sha256"])


def main():
    started = time.monotonic()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Fixture)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    record = {
        "schema": "p196-selective-generic-python-fixtures-v1",
        "status": "passed" if result.wasSuccessful() else "failed",
        "helper_sha256": intake.digest((HERE / "generic_cache.py").read_bytes()),
        "test_source_sha256": intake.digest(Path(__file__).read_bytes()),
        "source_commit": git(Path.cwd(), "rev-parse", "HEAD").decode().strip(),
        "historical_source_commit": intake.PINS["source_commit"],
        "retention_commit": intake.PINS["retention_commit"],
        "final_registry_source": FINAL_REGISTRY_SOURCE,
        "tests_run": result.testsRun, "failures": len(result.failures),
        "errors": len(result.errors), "skipped": len(result.skipped),
        "elapsed_seconds": time.monotonic() - started,
        "compiler_or_checker_executed": False,
        "live_cache_or_ledger_modified": False,
        "scope": "Python-only actual-bundle authentication and disposable selective-intake fixtures; no Lean acceptance"}
    runner = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    checkout = Path.cwd().resolve(strict=True)
    intake.require(runner != checkout and checkout not in runner.parents,
                   "Fixture receipt must be outside checkout")
    destination = runner / "w20-generic-cache-fixtures.json"
    intake.atomic_write(runner, destination.name, intake.json_bytes(record),
                        intake.read_regular(runner, destination.name, missing=True))
    print(json.dumps(record, sort_keys=True))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
