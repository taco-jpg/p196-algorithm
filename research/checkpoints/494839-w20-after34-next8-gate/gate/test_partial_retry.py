#!/usr/bin/env python3
"""Sixteen bounded fixtures for the five-object retained-Git producer.

The initial authentication reads only the already materialized metadata and
35 selected copies; no diagnostic or old-foundation output copies are read. Semantic negative cases inject isolated decoded JSON
copies while preserving the original raw-byte pin checks. Installation tests
intercept production read/write APIs with an in-memory synthetic cache. No
archive, native process, original object-key calculation, real cache write or
live ledger write occurs.
"""
from __future__ import annotations
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import resource
import runpy
import signal
import sys
import tempfile
import time
import unittest

HELPER_SHA256 = "db1b6f6ebd9565d4413ffce41f3d3d8304b11d4c1bfaac614a121be1c9c0f614"
EXPECTED_MAP_SHA256 = "dbc26ab45007519dd6c8c11fe902d55048d29af2e47358c0a982b8e2cfd80234"
EXPECTED_TESTS = 16
MEMORY_LIMIT = 2147483648
WALL_LIMIT = 120
SCHEMA = "p196-after34-next8-five-unreplayed-python-fixtures-v1"
REPORT = "w20-partial-retry-fixtures.json"
LOG = "w20-partial-retry-fixtures.log"
MODULE = "P196.W20ScalarT240.Terminal14SecondLowerBound"
MODULES = frozenset(["P196.W20ScalarT240.Terminal14SecondLowerBound","P196.W20ScalarT240.Terminal16BadFourCells","P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut","P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut","P196.W20ScalarT240.Terminal31Phase36FifteenProfile"])
FAILED = "P196.W20ScalarT240.Terminal16ElevenFiveThreeCut"
FAILED_MODULES = frozenset(["P196.W20ScalarT240.Terminal16ElevenFiveThreeCut","P196.W20ScalarT240.Terminal16ElevenFiveTwelveTailCut","P196.W20ScalarT240.Terminal16ElevenFourteenOneCut"])
LEDGER = ".lake/kernel-replay-ok.json"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode("utf-8")


def pin(raw):
    return dict(bytes=len(raw), sha256=digest(raw),
                git_blob=hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest())


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def checked_temp_root():
    raw = Path(os.environ["RUNNER_TEMP"])
    repo = Path.cwd().resolve()
    require(raw.is_absolute() and raw.is_dir() and not raw.is_symlink()
            and raw.resolve() == raw and raw != repo and repo not in raw.parents,
            "RUNNER_TEMP is not a confined external real directory")
    return raw


class SelectiveFiveFixtures(unittest.TestCase):
    original_retained_bytes_authenticated = False
    live_changes_detected = False
    synthetic_install_cases = 0

    @classmethod
    def setUpClass(cls):
        cls.root = Path(os.environ["GATE_ROOT"])
        cls.temp = checked_temp_root()
        inputs_raw = (cls.root / "INPUTS.json").read_bytes()
        require(digest(inputs_raw) == os.environ["INPUTS_SHA256"],
                "Fixture current INPUTS bytes differ")
        cls.cfg = json.loads(inputs_raw)
        helper_raw = (cls.root / "gate/partial_retry.py").read_bytes()
        require(digest(helper_raw) == HELPER_SHA256
                and cls.cfg["support_files"]["gate/partial_retry.py"]["sha256"] == HELPER_SHA256,
                "Exact reviewed selective producer differs")
        require(digest(Path(__file__).read_bytes())
                == cls.cfg["support_files"]["gate/test_partial_retry.py"]["sha256"],
                "Fixture source is not the configured source")
        contract = cls.cfg["partial_retry_fixture_contract"]
        require(contract["schema"] == SCHEMA and contract["tests"] == EXPECTED_TESTS
                and contract["process_virtual_memory_limit_bytes"] == MEMORY_LIMIT
                and contract["command_wall_limit_seconds"] == WALL_LIMIT,
                "Fixture schema/count or unchanged limits differ")
        require(cls.cfg["repair_map"]["sha256"] == EXPECTED_MAP_SHA256
                and len(EXPECTED_MAP_SHA256) == 64,
                "Final authenticated repair map is pending or differs")
        cls.f = runpy.run_path(str(cls.root / "gate/partial_retry.py"))
        cfg, root, gate, base, safe, temp = cls.f["runtime"]()
        require(cfg == cls.cfg and root == cls.root and temp == cls.temp,
                "Producer runtime disagrees with the fixture configuration")
        cls.gate, cls.base, cls.safe = gate, base, safe
        cls.pins = cls.cfg["partial_retry"]
        cls.repair, cls.revisions = cls.f["repair_map"](cls.cfg, gate, safe)
        cls.raw = cls.f["read_materialized"](cls.cfg, safe, temp)
        cls.bundle = cls.f["authenticate"](cls.raw, cls.pins, cls.cfg, cls.revisions, base, safe, temp)
        cls.original_retained_bytes_authenticated = True
        cls.before_raw = cls.original_fingerprint()
        cls.before_live = cls.live_snapshot()

    @classmethod
    def original_fingerprint(cls):
        return digest(json_bytes(dict(
            files={name: digest(raw) for name, raw in cls.raw["files"].items()},
            manifest=cls.raw["manifest"], cfg=cls.cfg, pins=cls.pins,
            repair=cls.repair, revisions=cls.revisions)))

    @classmethod
    def live_snapshot(cls):
        names = {"lean/" + name for m in MODULES | FAILED_MODULES for name in cls.f["outputs"](m)} | {"lean/" + LEDGER}
        out = {}
        for name in names:
            raw = cls.safe["read_regular"](Path.cwd(), name, missing=True)
            out[name] = None if raw is None else dict(bytes=len(raw), sha256=digest(raw))
        return out

    @classmethod
    def tearDownClass(cls):
        cls.live_changes_detected = cls.live_snapshot() != cls.before_live
        require(cls.original_fingerprint() == cls.before_raw,
                "A fixture mutated the original in-memory inputs")
        require(not cls.live_changes_detected, "Live selected outputs or ledger changed")

    def validate(self, raw=None, pins=None, cfg=None, revisions=None, semantic=None):
        actual = self.raw if raw is None else raw
        safe = dict(self.safe)
        if semantic is not None:
            name, mutate = semantic
            original_decoder = safe["json_data"]
            target_bytes = actual["files"][name]

            def injected_decoder(raw_bytes):
                decoded = original_decoder(raw_bytes)
                if raw_bytes is target_bytes:
                    decoded = copy.deepcopy(decoded)
                    mutate(decoded)
                return decoded

            safe["json_data"] = injected_decoder
        return self.f["authenticate"](
            actual, self.pins if pins is None else pins,
            self.cfg if cfg is None else cfg,
            self.revisions if revisions is None else revisions,
            self.base, safe, self.temp)

    def semantic_rejected(self, name, mutate):
        with self.assertRaises(RuntimeError):
            self.validate(semantic=(name, mutate))

    def test_01_actual_five_objects_original_costs_and_failure_histories(self):
        b = self.validate()
        self.assertEqual(set(b["objects"]), MODULES)
        self.assertEqual(set(b["costs"]), MODULES)
        self.assertEqual(len(b["payload"]), 35)
        self.assertEqual(len(b["foundation_objects"]), 191)
        self.assertEqual(len(b["foundation_outputs"]), 1337)
        self.assertEqual(len(b["ledger"]), 6639)
        expected = {
          "P196.W20ScalarT240.Terminal14SecondLowerBound": 2.380317488000003,
          "P196.W20ScalarT240.Terminal16BadFourCells": 11.183795778000047,
          "P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut": 30.20799748799999,
          "P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut": 11.625918410999986,
          "P196.W20ScalarT240.Terminal31Phase36FifteenProfile": 14.172818401000029
}
        failed_costs = {
          "P196.W20ScalarT240.Terminal16ElevenFiveThreeCut": 141.78403843599995,
          "P196.W20ScalarT240.Terminal16ElevenFiveTwelveTailCut": 7.440385356999968,
          "P196.W20ScalarT240.Terminal16ElevenFourteenOneCut": 16.61471113999994
}
        self.assertEqual({m: b["costs"][m]["compile_replay_seconds"] for m in MODULES}, expected)
        self.assertEqual({m: b["failed_source_history"][m]["observed_compile_seconds"]
                          for m in FAILED_MODULES}, failed_costs)
        self.assertEqual(b["earlier_failed_source_history"]["original_run_id"], 51837402426)
        self.assertFalse(b["earlier_failed_source_history"]["new_objects_authenticated"])
        self.assertEqual(b["earlier_source_repair_map"]["original_completed_success_count"], 0)
        self.assertEqual({m: b["objects"][m]["actual_object_key"] for m in MODULES}, self.f["OBJECT_KEYS"])
        self.assertEqual(b["combined_failed_source_history"]["current_failures"], b["failed_source_history"])
        self.assertEqual(set(b["output_files"]), {"lean/" + p for m in MODULES for p in self.f["outputs"](m)})
        self.assertTrue(b["original_retained_bytes_authenticated"])
        for module in MODULES | FAILED_MODULES:
            self.assertNotIn(module, b["ledger"])

    def test_02_pending_or_relocated_custody_fails_closed(self):
        changes = (("ready", False), ("retention_commit", "pending"),
                   ("retention_root", "../other"), ("retention_manifest_file_count", 542),
                   ("retention_manifest_file_count", 544))
        for field, value in changes:
            with self.subTest(field=field, value=value):
                p = copy.deepcopy(self.pins)
                p[field] = value
                with self.assertRaises(RuntimeError):
                    self.f["validate_inputs"](p)

    def test_03_exact52_file_plan_and_unsafe_paths_rejected(self):
        for variant in ("missing", "extra", "absolute", "traversal", "changed_pin"):
            with self.subTest(variant=variant):
                p = copy.deepcopy(self.pins)
                key = next(n for n in p["files"] if n.startswith("outputs/"))
                if variant == "missing":
                    del p["files"][key]
                elif variant == "extra":
                    p["files"]["outputs/forbidden"] = copy.deepcopy(p["files"][key])
                elif variant == "absolute":
                    p["files"][key]["path"] = "/outside"
                elif variant == "traversal":
                    p["files"][key]["path"] = "../outside"
                else:
                    p["files"][key]["sha256"] = "0" * 64
                with self.assertRaises(RuntimeError):
                    self.f["validate_inputs"](p)

    def test_04_object_keys_and_unchanged_sources_cannot_be_substituted(self):
        for module in sorted(MODULES):
            for field in ("actual_object_key", "source_sha256", "source_git_blob"):
                with self.subTest(module=module, field=field):
                    def mutate(d, m=module, key=field):
                        d[m][key] = "0" * (40 if key == "source_git_blob" else 64)
                    self.semantic_rejected("records/NEW_OBJECTS.json", mutate)

    def test_05_same_object_costs_are_never_reset_or_accepted(self):
        for module in sorted(MODULES):
            for field, value in (("compile_replay_seconds", 0),
                                 ("known_same_object_compile_replay_seconds", 0),
                                 ("failed_source_costs_applied", True),
                                 ("prior_costs_replaced", True),
                                 ("official_replay_performed", True),
                                 ("accepted", True)):
                with self.subTest(module=module, field=field):
                    self.semantic_rejected("records/NEW_OBJECT_RESOURCES.json",
                                           lambda d, m=module, k=field, v=value: d[m].__setitem__(k, v))

    def test_06_completed_failures_and_earlier_zero_success_remain_separate(self):
        for module in sorted(FAILED_MODULES):
            for field, value in (("observed_compile_seconds", 0), ("budget_reset", True),
                                 ("failed_module_object_adopted", True),
                                 ("stream_completeness_claimed", False)):
                with self.subTest(record="current", module=module, field=field):
                    self.semantic_rejected("records/CURRENT_FAILED_SOURCE_HISTORY.json",
                        lambda d, m=module, k=field, v=value: d[m].__setitem__(k, v))
        for field, value in (("source_commit", "0" * 40), ("new_objects_authenticated", True),
                             ("partial_zip_acquired", True)):
            with self.subTest(record="earlier", field=field):
                self.semantic_rejected("records/EARLIER_SELECTED_SOURCE_FAILURE.json",
                                       lambda d, k=field, v=value: d.__setitem__(k, v))
        self.semantic_rejected("records/FAILED_SOURCE_HISTORY.json",
                               lambda d: d.__setitem__("failed_costs_applied_to_successful_objects", True))
        self.semantic_rejected("records/EARLIER_SOURCE_REPAIR_MAP.json",
                               lambda d: d.__setitem__("original_completed_success_count", 1))

    def test_07_canonical_and_original_completed_failure_states_are_immutable(self):
        for field, value in (("canonical_started", True), ("status", "passed"),
                             ("prebuild_ledger_modified", True),
                             ("errors", [{"type": "invented", "message": "fixture"}]),
                             ("active_target", {"status": "running"})):
            with self.subTest(field=field):
                self.semantic_rejected("raw/w20-prebuild-verification.json",
                                       lambda d, k=field, v=value: d.__setitem__(k, v))
        self.semantic_rejected("records/AUTHENTICATION.json",
                               lambda d: d.__setitem__("source_commit", "0" * 40))
        self.semantic_rejected("records/AUTHENTICATION.json",
                               lambda d: d.__setitem__("interrupted_target", {"status": "running"}))

    def test_08_saved_ledger_has_no_new_selected_key(self):
        raw = copy.deepcopy(self.raw)
        ledger = self.safe["ledger_data"](raw["files"]["ledger/actual-ledger.json"])
        ledger[MODULE] = self.f["OBJECT_KEYS"][MODULE]
        raw["files"]["ledger/actual-ledger.json"] = json_bytes(ledger)
        with self.assertRaises(RuntimeError):
            self.validate(raw=raw)
        self.semantic_rejected("records/AUTHENTICATION.json",
                               lambda d: d.__setitem__("new_selected_ledger_keys", [MODULE]))

    def test_09_all191_prior_resource_histories_remain_exact(self):
        def mutate(d):
            prior = next(m for m in d if m not in MODULES)
            d[prior]["forbidden_fixture_change"] = True
        self.semantic_rejected("records/OBJECT_RESOURCES.json", mutate)

    def test_10_seven_documented_absences_are_not_invented_ledger_entries(self):
        def mutate(d):
            row = next(iter(d["receipt_authenticated_unselected_keys"].values()))
            row["ledger_entry_inserted"] = True
        self.semantic_rejected("raw/w20-foundation191-intake.json", mutate)
        self.semantic_rejected("raw/w20-foundation191-intake.json",
                               lambda d: d.__setitem__("receipt_authenticated_unselected_keys", {}))

    def test_11_missing_selected_copy_is_rejected(self):
        raw = copy.deepcopy(self.raw)
        key = next(k for k in raw["files"] if k.startswith("outputs/"))
        del raw["files"][key]
        with self.assertRaises(RuntimeError):
            self.validate(raw=raw)

    def test_12_corrupted_selected_copy_is_rejected(self):
        raw = copy.deepcopy(self.raw)
        key = next(k for k in raw["files"] if k.startswith("outputs/"))
        raw["files"][key] += b"fixture-corruption"
        with self.assertRaises(RuntimeError):
            self.validate(raw=raw)

    def test_13_repair_cannot_cover_reused_or_unmodified_sources(self):
        for revisions in ({}, {MODULE: copy.deepcopy(self.revisions[FAILED])}):
            with self.subTest(revisions=list(revisions)):
                with self.assertRaises(RuntimeError):
                    self.validate(revisions=revisions)
        for module in sorted(MODULES):
            cfg = copy.deepcopy(self.cfg)
            path = "lean/" + module.replace(".", "/") + ".lean"
            cfg["source_files"][path]["sha256"] = "0" * 64
            with self.subTest(module=module):
                with self.assertRaises(RuntimeError):
                    self.validate(cfg=cfg)

    def test_14_original_command_and_resource_limits_are_retained(self):
        self.semantic_rejected("raw/w20-resource-monitor.json",
                               lambda d: d.__setitem__("memory_limit_bytes", 2**40))
        self.semantic_rejected("raw/w20-resource-monitor.json",
                               lambda d: d.__setitem__("invocation_limit_seconds", 2400))
        self.semantic_rejected("raw/w20-resource-monitor.json",
                               lambda d: d.__setitem__("canonical_command", ["true"]))
        self.semantic_rejected("raw/INPUTS.json",
                               lambda d: d.__setitem__("canonical_command", ["true"]))
        path = str(self.root / "gate/partial_retry.py")
        expected = b"synthetic current committed source\n"
        calls = []

        def fake_git(stdout, stderr=b"", returncode=0):
            def run(*args, check=True):
                self.assertEqual(args, (
                    "-c", "core.packedGitWindowSize=1048576",
                    "-c", "core.packedGitLimit=33554432",
                    "-c", "core.deltaBaseCacheLimit=8388608",
                    "show", os.environ["GITHUB_SHA"] + ":" + path))
                self.assertIs(check, False)
                calls.append(args)
                return type("GitResult", (), dict(
                    stdout=stdout, stderr=stderr, returncode=returncode))()
            return {"git": run}

        self.f["check_current_committed"](fake_git(expected), path, expected, "Fixture byte mismatch")
        with self.assertRaises(RuntimeError) as failed_read:
            self.f["check_current_committed"](
                fake_git(expected, b"fatal: synthetic read failure\n", 128),
                path, expected, "Fixture byte mismatch")
        self.assertIn('"returncode": 128', str(failed_read.exception))
        self.assertIn("fatal: synthetic read failure", str(failed_read.exception))
        with self.assertRaisesRegex(RuntimeError, "Fixture byte mismatch"):
            self.f["check_current_committed"](
                fake_git(b"different bytes"), path, expected, "Fixture byte mismatch")
        with self.assertRaisesRegex(RuntimeError, "Invalid confined current-source Git read"):
            self.f["check_current_committed"](
                fake_git(expected), "../outside", expected, "Fixture byte mismatch")
        self.assertEqual(len(calls), 3)

    def synthetic_install(self, fault=None):
        with tempfile.TemporaryDirectory(prefix="p196-selective-five-fixture-", dir=self.temp) as directory:
            repo = Path(directory)
            names = {"lean/" + p for m in MODULES for p in self.f["outputs"](m)}
            payload = {name: ("synthetic selected bytes: " + name + "\n").encode() for name in names}
            metadata = {name: pin(value) for name, value in payload.items()}
            ledger = b'{"synthetic-foundation":"unchanged"}\n'
            state = {"lean/" + LEDGER: ledger}
            writes = []
            if fault == "existing":
                state[sorted(names)[0]] = b"preexisting"
            if fault == "ledger":
                state["lean/" + LEDGER] = b"changed-ledger"
            bundle = dict(payload=payload, output_files=metadata,
                          objects=copy.deepcopy(self.bundle["objects"]))
            plan = dict(ledger_raw=ledger)

            def key(root, path):
                joined = Path(root) / path
                require(joined.is_relative_to(repo), "Synthetic read/write escaped its fixture root")
                relative = joined.relative_to(repo).as_posix()
                require(relative in names | {"lean/" + LEDGER},
                        "Producer attempted an old-foundation payload read or unrelated write")
                return relative

            def read(root, path, missing=False):
                relative = key(root, path)
                if relative not in state:
                    if missing:
                        return None
                    raise RuntimeError("Missing synthetic file")
                return state[relative]

            def write(root, path, raw, expected_old):
                relative = key(root, path)
                require(relative in names and expected_old is None and relative not in state,
                        "Synthetic installer attempted a replacement or ledger write")
                state[relative] = raw
                writes.append(relative)
                return "created"

            safe = dict(self.safe, read_regular=read, atomic_write=write)
            if fault is None:
                actions = self.f["install_outputs"](repo, bundle, plan, safe)
                self.assertEqual(set(actions), names)
                self.assertEqual(set(writes), names)
                self.assertEqual(len(writes), 35)
                self.assertEqual(state["lean/" + LEDGER], ledger)
                self.assertEqual({n: state[n] for n in names}, payload)
            else:
                with self.assertRaises(RuntimeError):
                    self.f["install_outputs"](repo, bundle, plan, safe)
                self.assertEqual(writes, [])
                self.assertEqual(state["lean/" + LEDGER], b"changed-ledger" if fault == "ledger" else ledger)
            type(self).synthetic_install_cases += 1

    def test_15_production_install_is_confined_to_exact35_absent_targets(self):
        self.synthetic_install()

    def test_16_preexisting_target_or_changed_ledger_prevents_any_write(self):
        self.synthetic_install("existing")
        self.synthetic_install("ledger")


def main():
    started = time.monotonic()
    temp = checked_temp_root()
    for name in (REPORT, LOG):
        require(not (temp / name).exists() and not (temp / name).is_symlink(),
                "Fixture output already exists")
    stream = io.StringIO()
    result = None
    limits_enforced = False
    harness_error = None

    def deadline(signum, frame):
        raise TimeoutError("Selective-five fixtures exceeded120 seconds")

    previous_handler = signal.getsignal(signal.SIGALRM)
    try:
        resource.setrlimit(resource.RLIMIT_AS, (MEMORY_LIMIT, MEMORY_LIMIT))
        signal.signal(signal.SIGALRM, deadline)
        signal.alarm(WALL_LIMIT)
        limits_enforced = True
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(SelectiveFiveFixtures)
        require(suite.countTestCases() == EXPECTED_TESTS, "Fixture discovery count differs")
        result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    except BaseException as exc:
        harness_error = dict(type=type(exc).__name__, message=str(exc))
        stream.write("\nHarness error: " + type(exc).__name__ + ": " + str(exc) + "\n")
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, previous_handler)
    log = stream.getvalue().encode("utf-8")
    with (temp / LOG).open("xb") as handle:
        handle.write(log)
    run = 0 if result is None else result.testsRun
    failures = 0 if result is None else len(result.failures)
    errors = (0 if result is None else len(result.errors)) + (1 if harness_error else 0)
    passed = bool(result is not None and result.wasSuccessful() and run == EXPECTED_TESTS
                  and not failures and not errors and limits_enforced
                  and SelectiveFiveFixtures.original_retained_bytes_authenticated
                  and not SelectiveFiveFixtures.live_changes_detected)
    receipt = dict(schema=SCHEMA, status="passed" if passed else "failed", passed=passed,
        tests_run=run, failures=failures, errors=errors, returncode=0 if passed else 1,
        discovered_test_methods=EXPECTED_TESTS,
        source_commit=os.environ.get("GITHUB_SHA"), inputs_sha256=os.environ.get("INPUTS_SHA256"),
        helper_sha256=HELPER_SHA256, test_source_sha256=digest(Path(__file__).read_bytes()),
        log_sha256=digest(log), elapsed_seconds=time.monotonic() - started,
        process_virtual_memory_limit_bytes=MEMORY_LIMIT, command_wall_limit_seconds=WALL_LIMIT,
        limit_setup_succeeded=limits_enforced, actual_rlimit_as=list(resource.getrlimit(resource.RLIMIT_AS)),
        original_retained_bytes_authenticated=SelectiveFiveFixtures.original_retained_bytes_authenticated,
        synthetic_install_cases=SelectiveFiveFixtures.synthetic_install_cases,
        compiler_or_checker_executed=False, original_archive_opened=False,
        object_keys_recomputed=False, prior_foundation_payloads_read=False,
        live_cache_or_ledger_modified=SelectiveFiveFixtures.live_changes_detected,
        harness_error=harness_error)
    with (temp / REPORT).open("xb") as handle:
        handle.write(json_bytes(receipt))
    print(log.decode("utf-8"), end="")
    print(json.dumps(receipt, sort_keys=True))
    raise SystemExit(receipt["returncode"])


if __name__ == "__main__":
    main()
