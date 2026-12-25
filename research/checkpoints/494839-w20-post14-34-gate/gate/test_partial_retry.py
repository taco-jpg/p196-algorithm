#!/usr/bin/env python3
"""Nineteen-object retained-byte fixtures before cache installation; no archive or Lean."""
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

EXPECTED_HELPER_SHA256 = "4ca385987c2d5d04147686c4e315727f245b3146ca8f9a0628c9d1d4e4210d77"
EXPECTED_MAP_SHA256 = "a5992d3cded480b749fc04a46163935b35e33d36f5ed6822b464f63457c83136"
MEMORY_LIMIT = 2147483648
WALL_LIMIT = 120
TEST_COUNT = 16

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def write_isolated(root, name, raw):
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)

class NineteenRetainedObjects(unittest.TestCase):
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
        cls.isolated = tempfile.TemporaryDirectory(prefix="w20-selective19-fixtures-",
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
        return dict(self.raw, files=dict(self.raw["files"]),
                    members=dict(self.raw["members"]), records=dict(self.raw["records"]))

    def reject_auth(self, *, raw=None, pins=None, cfg=None, revisions=None, message=None):
        if message is None:
            with self.assertRaises(RuntimeError):
                self.auth(raw, pins, cfg, revisions)
        else:
            with self.assertRaisesRegex(RuntimeError, message):
                self.auth(raw, pins, cfg, revisions)

    def test_actual_nineteen_objects_and_all_133_outputs(self):
        self.assertEqual(set(self.bundle["objects"]), self.h["REUSED"])
        self.assertEqual(len(self.bundle["objects"]), 19)
        self.assertEqual(len(self.h["PRIOR_REUSED"]), 6)
        self.assertEqual(len(self.h["NEW_REUSED"]), 13)
        self.assertTrue(self.h["PRIOR_REUSED"].isdisjoint(self.h["NEW_REUSED"]))
        prior = set().union(*(self.h["outputs"](m) for m in self.h["PRIOR_REUSED"]))
        current = set().union(*(self.h["outputs"](m) for m in self.h["NEW_REUSED"]))
        expected = prior | current
        self.assertEqual((len(prior), len(current), len(expected)), (42, 91, 133))
        self.assertTrue(prior.isdisjoint(current))
        self.assertEqual(set(self.raw["members"]), expected | {self.h["LEDGER"]})
        self.assertEqual(set(self.pins["output_files"]), expected)
        plan = self.h["retained_plan"](self.pins)
        self.assertEqual({n for n, p in plan.items() if p.get("origin", "current") == "prior"},
                         {"members/" + n for n in prior})
        self.assertTrue(all(plan["members/" + n].get("origin", "current") == "current"
                            for n in current))
        self.assertEqual(self.raw["manifest"]["original_source_commit"], self.h["ORIGINAL"])
        self.assertEqual(self.raw["prior_manifest"]["original_source_commit"],
                         self.h["PRIOR_ORIGINAL"])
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
        self.assertEqual(len(self.bundle["selected"] - self.h["REUSED"]), 15)
        self.assertEqual(len(self.bundle["closure"]), 191)
        self.assertTrue(set(union["outputs"]).isdisjoint(self.pins["output_files"]))
        inventory = self.safe["json_data"](self.raw["records"]["OBJECT_INVENTORY.json"])
        prior = self.safe["json_data"](self.raw["records"]["prior163/OBJECT_INVENTORY.json"])
        self.assertEqual((len(prior), len(inventory)), (163, 176))
        self.assertEqual({m: inventory[m] for m in union["objects"]}, union["objects"])
        self.assertEqual({m: inventory[m] for m in prior}, prior)

    def test_repair_map_rejects_changed_current_source_or_scope(self):
        for module in sorted(self.h["FAILED"]):
            with self.subTest(module=module):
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
        self.assertEqual(len(self.revisions), 5)
        self.assertTrue(set(self.revisions).isdisjoint(self.h["REUSED"]))

    def test_materialized_marker_rejects_stale_or_installing_claims(self):
        changes = (
            ("source_commit", "0" * 40), ("inputs_sha256", "0" * 64),
            ("helper_sha256", "0" * 64), ("retention_commit", "0" * 40),
            ("prior_retention_commit", "0" * 40), ("selected_output_count", 132),
            ("prior_selected_output_count", 41), ("new_selected_output_count", 90),
            ("materialized_file_count", self.marker["materialized_file_count"] - 1),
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
        for field in ("retention_manifest", "prior_retention_manifest"):
            with self.subTest(field=field):
                marker = copy.deepcopy(self.marker)
                marker[field]["sha256"] = "0" * 64
                directory = self.base / ("marker-" + field)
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
        for cohort in (self.h["PRIOR_REUSED"], self.h["NEW_REUSED"]):
            module = sorted(cohort)[0]
            with self.subTest(missing_reused_module=module):
                pins = copy.deepcopy(self.pins)
                pins["reuse_modules"].remove(module)
                self.reject_auth(pins=pins, message="nineteen-object route")

    def test_missing_raw_record_or_selected_member_rejected(self):
        for group in ("files", "records", "members"):
            with self.subTest(group=group):
                raw = self.raw_copy()
                del raw[group][sorted(raw[group])[0]]
                self.reject_auth(raw=raw, message="retained-byte inventory")
        for name in ("NEW_OBJECTS.json", "prior163/NEW_OBJECTS.json"):
            with self.subTest(record=name):
                raw = self.raw_copy()
                del raw["records"][name]
                self.reject_auth(raw=raw, message="retained-byte inventory")
        for cohort in (self.h["PRIOR_REUSED"], self.h["NEW_REUSED"]):
            module = sorted(cohort)[0]
            name = next(n for n in self.h["outputs"](module) if n.endswith(".olean"))
            with self.subTest(output=name):
                raw = self.raw_copy()
                del raw["members"][name]
                self.reject_auth(raw=raw, message="retained-byte inventory")
        raw = self.raw_copy()
        raw["members"][".lake/unbound-output"] = b"unexpected"
        self.reject_auth(raw=raw, message="retained-byte inventory")

    def test_corrupt_retained_source_stream_record_and_output_rejected(self):
        source = next(n for n in self.raw["files"] if n.startswith("sources/"))
        stream = next(n for n in self.raw["files"] if n.endswith(".stderr.log"))
        prior_output = next(n for n in self.h["outputs"](sorted(self.h["PRIOR_REUSED"])[0])
                            if n.endswith(".c"))
        new_output = next(n for n in self.h["outputs"](sorted(self.h["NEW_REUSED"])[0])
                          if n.endswith(".c"))
        checks = (("files", source), ("files", stream),
                  ("files", "evidence/w20-partial-retry-prior-resource.json"),
                  ("records", "AUTHENTICATION.json"),
                  ("records", "prior163/NEW_OBJECTS.json"),
                  ("members", prior_output), ("members", new_output))
        for group, name in checks:
            with self.subTest(group=group, name=name):
                raw = self.raw_copy()
                raw[group][name] += b"\nfixture-corruption"
                self.reject_auth(raw=raw)

    def test_actual_object_key_or_source_identity_change_rejected(self):
        for cohort in (self.h["PRIOR_REUSED"], self.h["NEW_REUSED"]):
            module = sorted(cohort)[0]
            for field in ("actual_object_key", "source_sha256", "olean_sha256", "trace_sha256"):
                with self.subTest(module=module, field=field):
                    pins = copy.deepcopy(self.pins)
                    pins["objects"][module][field] = "0" * 64
                    self.reject_auth(pins=pins, message="Selective object scope")
            raw = self.raw_copy()
            name = next(n for n in self.h["outputs"](module) if n.endswith(".olean"))
            raw["members"][name] += b"\nfixture-object-change"
            self.reject_auth(raw=raw, message="actual retained object identities")

    def test_all_nineteen_actual_native_costs_bind_their_two_origins(self):
        for module in sorted(self.h["REUSED"]):
            with self.subTest(module=module):
                row = self.bundle["costs"][module]
                prior = module in self.h["PRIOR_REUSED"]
                origin = self.bundle["earlier_resource"] if prior else self.bundle["resource"]
                actual = origin["module_totals_seconds"][module]
                name = ("evidence/w20-partial-retry-prior-resource.json" if prior
                        else "evidence/w20-resource-monitor.json")
                resource_pin = {k: self.pins["raw_pins"][name][k]
                                for k in ("bytes", "sha256", "git_blob")}
                self.assertEqual(row["compile_replay_seconds"], actual)
                self.assertEqual(row["known_same_object_compile_replay_seconds"], actual)
                self.assertEqual(self.bundle["resource"]["known_prior_plus_current_module_seconds"][module],
                                 actual)
                self.assertEqual(row["raw_resource"], resource_pin)
                self.assertEqual(row["original_source_commit"],
                                 self.h["PRIOR_ORIGINAL"] if prior else self.h["ORIGINAL"])
                self.assertEqual(row["original_run_id"], 51757534685 if prior else 51769738906)
                self.assertEqual(row["original_job_id"], 160004742143 if prior else 160043974554)
                self.assertEqual(row["original_invocation"],
                                 next(x for x in origin["invocations"] if x["module"] == module))
                self.assertFalse(row["prior_costs_replaced"])
                self.assertFalse(row["failed_source_costs_applied"])
                pins = copy.deepcopy(self.pins)
                pins["prior_object_resources"][module]["compile_replay_seconds"] += 1
                self.reject_auth(pins=pins, message="nineteen-object records")

    def test_completed_current_failures_and_prior_timeout_remain_separate(self):
        receipt = self.bundle["receipt"]
        history = self.bundle["failed_source_history"]
        failures = history["current_failures"]
        prior = self.bundle["prior_failed_source_history"]
        earlier = self.bundle["earlier_prebuild"]
        self.assertEqual(receipt["status"], "PREBUILD_FAILED_CANONICAL_NOT_RUN")
        self.assertEqual(receipt["phase"], "complete")
        self.assertEqual(receipt["errors"], [])
        self.assertIsNone(receipt["active_target"])
        self.assertFalse(receipt["canonical_started"])
        self.assertIsNone(receipt["canonical_returncode"])
        self.assertEqual(len(receipt["rows"]), 28)
        self.assertEqual(set(failures), self.h["FAILED"])
        self.assertEqual(len(self.bundle["resource"]["invocations"]), 18)
        self.assertTrue(all(x["kind"] == "compile" for x in self.bundle["resource"]["invocations"]))
        for module, failed in failures.items():
            with self.subTest(failed_module=module):
                self.assertEqual(failed["source"], self.revisions[module]["original"])
                self.assertEqual(failed["status"], "COMPILER_FAILED_NOT_ACCEPTED")
                self.assertEqual(failed["observed_compile_seconds"],
                                 self.bundle["resource"]["module_totals_seconds"][module])
                self.assertTrue(failed["stream_completeness_claimed"])
                self.assertFalse(failed["failed_module_object_adopted"])
                self.assertFalse(failed["canonical_started"])
                self.assertFalse(failed["budget_reset"])
        self.assertEqual(earlier["status"], "prebuilding")
        self.assertEqual(earlier["errors"], [])
        self.assertEqual(earlier["active_target"], prior["raw_active_target"])
        self.assertEqual(earlier["active_target"]["status"], "running")
        self.assertFalse(earlier["active_target"]["capture"]["full_capture"])
        self.assertIsNone(earlier["active_target"]["capture"]["returncode"])
        self.assertFalse(earlier["canonical_started"])
        self.assertEqual(prior["status"], "TIMED_OUT_INTERRUPTED_NO_ACCEPTANCE")
        self.assertEqual(prior["observed_compile_seconds"], 1200.234251417)
        self.assertFalse(prior["failed_module_object_adopted"])
        self.assertFalse(prior["budget_reset"])
        self.assertTrue(history["prior_failed_history_preserved_exactly"])
        self.assertFalse(history["failed_costs_applied_to_successful_objects"])
        self.assertFalse(history["budget_reset"])
        self.assertNotIn("evidence/w20-downstream-verification.json", self.raw["files"])
        for field in ("budget_reset", "failed_costs_applied_to_successful_objects"):
            with self.subTest(history_field=field):
                pins = copy.deepcopy(self.pins)
                pins["failed_source_cost_history"][field] = True
                self.reject_auth(pins=pins, message="two-attempt failed-source history")
        for module in sorted(self.h["FAILED"]):
            with self.subTest(changed_failed_cost=module):
                pins = copy.deepcopy(self.pins)
                pins["failed_source_cost_history"]["current_failures"][module]["observed_compile_seconds"] = 0
                self.reject_auth(pins=pins, message="two-attempt failed-source history")
        for field, value in (("observed_compile_seconds", 0), ("budget_reset", True),
                             ("failed_module_object_adopted", True)):
            with self.subTest(prior_history_field=field):
                pins = copy.deepcopy(self.pins)
                pins["prior_failed_source_cost_history"][field] = value
                self.reject_auth(pins=pins, message="Earlier interrupted timeout")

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
        prior_costs = self.safe["json_data"](self.raw["records"]["prior163/NEW_OBJECT_RESOURCES.json"])
        self.assertEqual(set(prior_costs), self.h["PRIOR_REUSED"])
        self.assertEqual(self.bundle["receipt"]["prior_unreplayed_object_resources"], prior_costs)
        self.assertEqual(self.bundle["resource"]["prior_unreplayed_object_resources"], prior_costs)

    def test_ledger_rewrite_or_selected_key_insertion_rejected(self):
        choices = (None, sorted(self.h["PRIOR_REUSED"])[0], sorted(self.h["NEW_REUSED"])[0])
        for module in choices:
            with self.subTest(selected_key_inserted=module):
                raw = self.raw_copy()
                pins = copy.deepcopy(self.pins)
                if module is not None:
                    ledger = dict(self.safe["ledger_data"](raw["members"][self.h["LEDGER"]]))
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
            suite = unittest.defaultTestLoader.loadTestsFromTestCase(NineteenRetainedObjects)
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
              and NineteenRetainedObjects.original_retained_bytes_authenticated)
    returncode = 0 if passed else 1
    directory = Path(__file__).resolve().parent
    receipt = dict(
        schema="p196-post14-34-nineteen-unreplayed-python-fixtures-v1",
        status="passed" if passed else "failed", passed=passed,
        tests_run=tests_run, failures=failures, errors=errors, skipped=skipped,
        returncode=returncode, elapsed_seconds=elapsed,
        source_commit=os.environ.get("GITHUB_SHA"),
        inputs_sha256=sha(NineteenRetainedObjects.cfg_raw) if NineteenRetainedObjects.cfg_raw else None,
        helper_sha256=sha((directory / "partial_retry.py").read_bytes()),
        test_source_sha256=sha(Path(__file__).read_bytes()),
        log_sha256=sha(log_path.read_bytes()),
        original_retained_bytes_authenticated=NineteenRetainedObjects.original_retained_bytes_authenticated,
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
