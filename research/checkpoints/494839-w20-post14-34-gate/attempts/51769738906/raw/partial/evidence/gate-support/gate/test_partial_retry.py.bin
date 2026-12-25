#!/usr/bin/env python3
"""Six-object retained-byte fixtures before cache installation; no archive or Lean."""
import copy
import hashlib
import json
import os
import resource
import runpy
import tempfile
import time
import traceback
import unittest
from pathlib import Path

EXPECTED_HELPER_SHA256 = "0e0d2d0caf322a02287a31405aae8d56440b8d1711bd40eb1831d076a943c20d"
EXPECTED_MAP_SHA256 = "99d0b938d39be5e93010f56c7f370ff8276309bed787132d9ed7b24f98d2d262"
MEMORY_LIMIT = 2147483648
WALL_LIMIT = 120
TEST_COUNT = 16

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def write_isolated(root, name, raw):
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)

class SixRetainedObjects(unittest.TestCase):
    original_retained_bytes_authenticated = False
    cfg_raw = b""

    @classmethod
    def setUpClass(cls):
        cls.directory = Path(__file__).resolve().parent
        cls.cfg_raw = (Path(os.environ["GATE_ROOT"]) / "INPUTS.json").read_bytes()
        cls.helper_raw = (cls.directory / "partial_retry.py").read_bytes()
        if sha(cls.helper_raw) != EXPECTED_HELPER_SHA256:
            raise AssertionError("Frozen selective helper identity differs")
        if sha(cls.cfg_raw) != os.environ["INPUTS_SHA256"]:
            raise AssertionError("Current fixture INPUTS identity differs")
        cls.h = runpy.run_path(str(cls.directory / "partial_retry.py"))
        cls.cfg, cls.root, cls.gate, cls.foundation, cls.safe, cls.runner = cls.h["runtime"]()
        cls.pins = cls.cfg["partial_retry"]
        cls.safe["check_pin"](
            Path(__file__).read_bytes(),
            cls.cfg["support_files"]["gate/test_partial_retry.py"],
            "Current selective fixture source")
        cls.map, cls.revisions = cls.h["repair_map"](cls.cfg, cls.gate, cls.safe)
        if cls.cfg["repair_map"]["sha256"] != EXPECTED_MAP_SHA256:
            raise AssertionError("Frozen reviewed repair map differs")
        cls.raw = cls.h["read_materialized"](cls.cfg, cls.safe, cls.runner)
        cls.bundle = cls.h["authenticate"](
            cls.raw, cls.pins, cls.cfg, cls.revisions, cls.foundation, cls.safe, cls.runner)
        cls.original_retained_bytes_authenticated = True
        cls.marker = cls.safe["json_data"](cls.safe["read_regular"](
            cls.runner, cls.h["STAGING"] + "/MATERIALIZED.json"))
        cls.isolated = tempfile.TemporaryDirectory(prefix="w20-selective6-fixtures-",
                                                    dir=cls.runner)
        cls.addClassCleanup(cls.isolated.cleanup)
        cls.base = Path(cls.isolated.name)

    def auth(self, raw=None, pins=None, cfg=None, revisions=None):
        return self.h["authenticate"](
            self.raw if raw is None else raw,
            self.pins if pins is None else pins,
            self.cfg if cfg is None else cfg,
            self.revisions if revisions is None else revisions,
            self.foundation, self.safe, self.runner)

    def raw_copy(self):
        return dict(files=dict(self.raw["files"]), members=dict(self.raw["members"]),
                    records=dict(self.raw["records"]), manifest=self.raw["manifest"])

    def reject_auth(self, *, raw=None, pins=None, cfg=None, revisions=None, message=None):
        if message is None:
            with self.assertRaises(RuntimeError):
                self.auth(raw, pins, cfg, revisions)
        else:
            with self.assertRaisesRegex(RuntimeError, message):
                self.auth(raw, pins, cfg, revisions)

    def test_actual_six_objects_and_all_42_outputs(self):
        self.assertEqual(set(self.bundle["objects"]), self.h["REUSED"])
        self.assertEqual(len(self.bundle["objects"]), 6)
        expected = set().union(*(self.h["outputs"](m) for m in self.h["REUSED"]))
        self.assertEqual(len(expected), 42)
        self.assertEqual(set(self.raw["members"]), expected | {self.h["LEDGER"]})
        self.assertEqual(set(self.pins["output_files"]), expected)
        for module, obj in self.bundle["objects"].items():
            with self.subTest(module=module):
                original = self.pins["authenticated_original_objects"][module]
                self.assertEqual(obj["actual_object_key"], original["actual_object_key"])
                self.assertEqual(obj["source_sha256"], self.bundle["closure"][module])
                self.assertFalse(self.bundle["costs"][module]["accepted"])
                self.assertFalse(self.bundle["costs"][module]["official_replay_performed"])
        for name in expected:
            self.safe["check_pin"](self.raw["members"][name], self.pins["output_files"][name],
                                   "Actual retained selected output " + name)

    def test_original157_and_composed_ledger_remain_exact(self):
        union = self.bundle["union"]
        self.assertEqual(len(union["objects"]), 157)
        self.assertEqual(len(union["resources"]), 157)
        self.assertEqual(len(union["outputs"]), 1099)
        self.assertEqual(union["objects"], self.bundle["bound"]["authenticated_foundation_objects"])
        self.assertEqual(union["resources"], self.bundle["bound"]["prior_object_resources"])
        self.assertEqual(union["ledger_raw"], self.bundle["ledger_raw"])
        ledger = self.safe["ledger_data"](self.bundle["ledger_raw"])
        self.assertEqual(len(ledger), 6605)
        self.assertTrue(self.bundle["selected"].isdisjoint(ledger))
        self.assertTrue(set(union["objects"]).isdisjoint(self.bundle["selected"]))
        self.assertEqual(len(self.bundle["selected"]), 34)
        self.assertEqual(len(self.bundle["selected"] - self.h["REUSED"]), 28)
        self.assertEqual(len(self.bundle["closure"]), 191)
        self.assertTrue(set(union["outputs"]).isdisjoint(self.pins["output_files"]))
        inventory = self.safe["json_data"](self.raw["records"]["OBJECT_INVENTORY.json"])
        self.assertEqual(len(inventory), 163)
        self.assertEqual({m: inventory[m] for m in union["objects"]}, union["objects"])

    def test_repair_map_rejects_changed_current_source_or_scope(self):
        module = next(iter(self.h["FAILED"]))
        path = "lean/" + module.replace(".", "/") + ".lean"
        cfg = copy.deepcopy(self.cfg)
        cfg["source_files"][path]["sha256"] = "0" * 64
        with self.assertRaisesRegex(RuntimeError, "selected current source"):
            self.h["repair_map"](cfg, self.gate, self.safe)
        cfg = copy.deepcopy(self.cfg)
        del cfg["source_files"][path]
        with self.assertRaisesRegex(RuntimeError, "repair/reuse scope"):
            self.h["repair_map"](cfg, self.gate, self.safe)
        self.assertEqual(set(self.revisions), self.h["FAILED"])
        self.assertTrue(set(self.revisions).isdisjoint(self.h["REUSED"]))

    def test_materialized_marker_rejects_stale_or_installing_claims(self):
        changes = (
            ("source_commit", "0" * 40), ("inputs_sha256", "0" * 64),
            ("helper_sha256", "0" * 64), ("retention_commit", "0" * 40),
            ("selected_output_count", 41), ("materialized_file_count", 315),
            ("original_zip_read", True), ("original_inner_archive_read", True),
            ("cache_installed", True))
        for index, (field, value) in enumerate(changes):
            with self.subTest(field=field):
                marker = copy.deepcopy(self.marker)
                marker[field] = value
                directory = self.base / ("marker-" + str(index))
                directory.mkdir()
                write_isolated(directory, self.h["STAGING"] + "/MATERIALIZED.json",
                               self.safe["json_bytes"](marker))
                with self.assertRaisesRegex(RuntimeError, "materialized-byte binding"):
                    self.h["read_materialized"](self.cfg, self.safe, directory)

    def test_original_identity_and_retained_route_rejected_when_changed(self):
        changes = (("run_id", 1), ("job_id", 1), ("run_attempt", 2),
                   ("source_commit", "0" * 40), ("artifact_id", 1),
                   ("no_original_archive_read", False),
                   ("restore_route", "unbound-archive"))
        for field, value in changes:
            with self.subTest(field=field):
                pins = copy.deepcopy(self.pins)
                pins[field] = value
                self.reject_auth(pins=pins)
        pins = copy.deepcopy(self.pins)
        pins["reuse_modules"] = pins["reuse_modules"][:-1]
        self.reject_auth(pins=pins, message="six-object route")

    def test_missing_raw_record_or_selected_member_rejected(self):
        for group in ("files", "records", "members"):
            with self.subTest(group=group):
                raw = self.raw_copy()
                del raw[group][sorted(raw[group])[0]]
                self.reject_auth(raw=raw, message="retained-byte inventory")
        raw = self.raw_copy()
        raw["members"][".lake/unbound-output"] = b"unexpected"
        self.reject_auth(raw=raw, message="retained-byte inventory")

    def test_corrupt_retained_source_stream_record_and_output_rejected(self):
        source = next(n for n in self.raw["files"] if n.startswith("sources/"))
        stream = next(n for n in self.raw["files"] if n.endswith(".stderr.log"))
        output = next(n for n in self.raw["members"] if n.endswith(".c"))
        for group, name in (("files", source), ("files", stream),
                            ("records", "AUTHENTICATION.json"), ("members", output)):
            with self.subTest(group=group, name=name):
                raw = self.raw_copy()
                raw[group][name] += b"\nfixture-corruption"
                self.reject_auth(raw=raw)

    def test_actual_object_key_or_source_identity_change_rejected(self):
        module = sorted(self.h["REUSED"])[0]
        for field in ("actual_object_key", "source_sha256", "olean_sha256", "trace_sha256"):
            with self.subTest(field=field):
                pins = copy.deepcopy(self.pins)
                pins["objects"][module][field] = "0" * 64
                self.reject_auth(pins=pins, message="Selective object scope")
        raw = self.raw_copy()
        name = next(n for n in raw["members"] if n.endswith(".olean"))
        raw["members"][name] += b"\nfixture-object-change"
        self.reject_auth(raw=raw, message="actual retained object identities")

    def test_all_six_actual_native_costs_are_bound_and_changes_rejected(self):
        for module in sorted(self.h["REUSED"]):
            with self.subTest(module=module):
                row = self.bundle["costs"][module]
                actual = self.bundle["resource"]["module_totals_seconds"][module]
                self.assertEqual(row["compile_replay_seconds"], actual)
                self.assertEqual(row["known_same_object_compile_replay_seconds"], actual)
                self.assertEqual(row["original_source_commit"], self.h["ORIGINAL"])
                self.assertFalse(row["prior_costs_replaced"])
                self.assertFalse(row["failed_source_costs_applied"])
                pins = copy.deepcopy(self.pins)
                pins["prior_object_resources"][module]["compile_replay_seconds"] += 1
                self.reject_auth(pins=pins, message="original six-object records")

    def test_interrupted_timeout_history_is_preserved_and_not_reset(self):
        receipt = self.bundle["receipt"]
        failed_module = next(iter(self.h["FAILED"]))
        failed = self.bundle["failed_source_history"][failed_module]
        self.assertEqual(receipt["status"], "prebuilding")
        self.assertEqual(receipt["errors"], [])
        self.assertEqual(receipt["active_target"]["module"], failed_module)
        self.assertEqual(receipt["active_target"]["status"], "running")
        self.assertFalse(receipt["active_target"]["capture"]["full_capture"])
        self.assertIsNone(receipt["active_target"]["capture"]["returncode"])
        self.assertFalse(receipt["canonical_started"])
        self.assertIsNone(receipt["canonical_returncode"])
        self.assertEqual(failed["observed_compile_seconds"], 1200.234251417)
        self.assertFalse(failed["failed_module_object_adopted"])
        self.assertFalse(failed["budget_reset"])
        self.assertEqual(len(self.bundle["resource"]["invocations"]), 7)
        self.assertTrue(all(x["kind"] == "compile" for x in self.bundle["resource"]["invocations"]))
        self.assertNotIn("evidence/w20-downstream-verification.json", self.raw["files"])
        for field, value in (("observed_compile_seconds", 0), ("budget_reset", True),
                             ("failed_module_object_adopted", True)):
            with self.subTest(field=field):
                pins = copy.deepcopy(self.pins)
                pins["failed_source_cost_history"][failed_module][field] = value
                self.reject_auth(pins=pins, message="failed-source history")

    def test_output_scope_cannot_add_ledger_or_drop_selected_output(self):
        pins = copy.deepcopy(self.pins)
        pins["output_files"][self.h["LEDGER"]] = pins["ledger"]
        self.reject_auth(pins=pins, message="Selective output or foundation metadata scope")
        pins = copy.deepcopy(self.pins)
        del pins["output_files"][sorted(pins["output_files"])[0]]
        self.reject_auth(pins=pins, message="Selective output or foundation metadata scope")

    def test_foundation_source_or_union_pin_change_rejected(self):
        cfg = copy.deepcopy(self.cfg)
        module = sorted(cfg["expected_existing157_sha256"])[0]
        cfg["expected_existing157_sha256"][module] = "0" * 64
        self.reject_auth(cfg=cfg, message="source/input/foundation binding")
        cfg = copy.deepcopy(self.cfg)
        cfg["foundation157"]["union_files"]["OBJECT_INVENTORY.json"]["sha256"] = "0" * 64
        self.reject_auth(cfg=cfg, message="Byte identity differs")
        self.assertEqual(self.bundle["receipt"]["prior_foundation_object_resources"],
                         self.bundle["resource"]["prior_foundation_object_resources"])
        self.assertEqual(self.bundle["receipt"]["prior_unreplayed_object_resources"], {})

    def test_ledger_rewrite_or_selected_key_insertion_rejected(self):
        for insert in (False, True):
            with self.subTest(selected_key_inserted=insert):
                raw = self.raw_copy()
                pins = copy.deepcopy(self.pins)
                if insert:
                    ledger = dict(self.safe["ledger_data"](raw["members"][self.h["LEDGER"]]))
                    module = sorted(self.h["REUSED"])[0]
                    ledger[module] = self.bundle["objects"][module]["actual_object_key"]
                    changed = self.safe["json_bytes"](ledger)
                else:
                    changed = raw["members"][self.h["LEDGER"]] + b"\n"
                raw["members"][self.h["LEDGER"]] = changed
                pins["ledger"].update(bytes=len(changed), sha256=sha(changed),
                                      git_blob=self.safe["git_blob"](changed))
                self.reject_auth(raw=raw, pins=pins, message="Untouched original composed ledger")

    def test_historical_canonical_command_is_not_current_temp_template(self):
        actual = {name: self.bundle[name] for name in ("old", "receipt", "resource")}
        self.h["bind_original_command"](**actual)
        for name in actual:
            for index in range(6):
                with self.subTest(record=name, argument=index):
                    changed = copy.deepcopy(actual)
                    changed[name]["canonical_command"][index] += "-wrong"
                    with self.assertRaises(RuntimeError):
                        self.h["bind_original_command"](**changed)
        changed = copy.deepcopy(actual)
        for name in ("receipt", "resource"):
            changed[name]["canonical_command"][-1] = str(self.base / "w20-downstream-verification.json")
        with self.assertRaisesRegex(RuntimeError, "historical canonical command"):
            self.h["bind_original_command"](**changed)

    def test_invalid_success_cost_values_are_rejected(self):
        for value in (True, -1, 1201, float("nan"), float("inf"), "1", None):
            with self.subTest(value=value):
                with self.assertRaises(RuntimeError):
                    self.h["cost"](value)
        for value in (0, 1.5, 1200):
            self.assertEqual(self.h["cost"](value), value)

    def test_confined_paths_reject_traversal_and_symlinks(self):
        for name in ("", "/tmp/escape", "../escape", "a/../b", "a//b", "./member"):
            with self.subTest(path=name):
                with self.assertRaises(RuntimeError):
                    self.safe["checked_parts"](name)
        directory = self.base / "confined"
        directory.mkdir()
        outside = self.base / "sentinel"
        outside.write_bytes(b"unchanged")
        (directory / "link").symlink_to(outside)
        with self.assertRaises((RuntimeError, OSError)):
            self.safe["read_regular"](directory, "link")
        outside_dir = self.base / "outside-directory"
        outside_dir.mkdir()
        (outside_dir / "member").write_bytes(b"unchanged")
        (directory / "redirect").symlink_to(outside_dir, target_is_directory=True)
        with self.assertRaises((RuntimeError, OSError)):
            self.safe["read_regular"](directory, "redirect/member")
        self.assertEqual(outside.read_bytes(), b"unchanged")
        self.assertEqual((outside_dir / "member").read_bytes(), b"unchanged")

def main():
    started = time.monotonic()
    runner = Path(os.environ["RUNNER_TEMP"])
    log_path = runner / "w20-partial-retry-fixtures.log"
    receipt_path = runner / "w20-partial-retry-fixtures.json"
    result = None
    bootstrap_errors = 0
    effective_limit = None
    with log_path.open("w", encoding="utf-8") as log:
        try:
            old_soft, old_hard = resource.getrlimit(resource.RLIMIT_AS)
            if old_hard != resource.RLIM_INFINITY and old_hard < MEMORY_LIMIT:
                raise RuntimeError("Fixture address-space ceiling is below the fixed contract")
            resource.setrlimit(resource.RLIMIT_AS, (MEMORY_LIMIT, MEMORY_LIMIT))
            effective_limit = resource.getrlimit(resource.RLIMIT_AS)[0]
            suite = unittest.defaultTestLoader.loadTestsFromTestCase(SixRetainedObjects)
            if suite.countTestCases() != TEST_COUNT:
                raise RuntimeError("Frozen fixture method count differs")
            result = unittest.TextTestRunner(stream=log, verbosity=2).run(suite)
        except BaseException:
            bootstrap_errors = 1
            traceback.print_exc(file=log)
    elapsed = time.monotonic() - started
    tests_run = result.testsRun if result is not None else 0
    failures = len(result.failures) if result is not None else 0
    errors = (len(result.errors) if result is not None else 0) + bootstrap_errors
    skipped = len(result.skipped) if result is not None else 0
    passed = (result is not None and result.wasSuccessful() and tests_run == TEST_COUNT
              and errors == 0 and skipped == 0 and elapsed <= WALL_LIMIT
              and SixRetainedObjects.original_retained_bytes_authenticated)
    returncode = 0 if passed else 1
    directory = Path(__file__).resolve().parent
    receipt = dict(
        schema="p196-post14-34-six-unreplayed-python-fixtures-v1",
        status="passed" if passed else "failed", passed=passed,
        tests_run=tests_run, failures=failures, errors=errors, skipped=skipped,
        returncode=returncode, elapsed_seconds=elapsed,
        source_commit=os.environ.get("GITHUB_SHA"),
        inputs_sha256=sha(SixRetainedObjects.cfg_raw) if SixRetainedObjects.cfg_raw else None,
        helper_sha256=sha((directory / "partial_retry.py").read_bytes()),
        test_source_sha256=sha(Path(__file__).read_bytes()),
        log_sha256=sha(log_path.read_bytes()),
        original_retained_bytes_authenticated=SixRetainedObjects.original_retained_bytes_authenticated,
        original_zip_read=False, original_inner_archive_read=False,
        process_virtual_memory_limit_bytes=effective_limit,
        command_wall_limit_seconds=WALL_LIMIT,
        timeout_seconds=WALL_LIMIT, memory_limit_bytes=effective_limit,
        compiler_or_checker_executed=False, live_cache_or_ledger_modified=False,
        cache_installation_performed=False, isolated_negative_fixtures=True)
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(log_path.read_text(encoding="utf-8"), end="")
    raise SystemExit(returncode)

if __name__ == "__main__":
    main()
