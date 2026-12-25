#!/usr/bin/env python3
"""Bounded Python-only fixtures for selected4 with three unreplayed objects.

The subprocess capture fixture invokes only this Python interpreter to print
bytes. All lake/canonical calls in orchestration fixtures are explicit mocks.
No Lean, checker, real cache installation, repository mutation or replay occurs.
"""
from __future__ import annotations
import ast
import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import resource
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
PACKAGE = HERE.parent


def imported(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


D = imported("terminal16_leaf4_prebuild_fixture_driver", HERE / "prebuild_verify.py")
M = imported("terminal16_leaf4_prebuild_fixture_monitor", HERE / "prebuild_monitor.py")


class Fixtures(unittest.TestCase):
    def setUp(self):
        self.owner = tempfile.TemporaryDirectory(prefix="p196-prebuild-fixture-")
        self.temp = Path(self.owner.name).resolve()
        self.repo = self.temp / "synthetic-repository"
        self.repo.mkdir()
        self.runtime = self.temp / "runtime"
        self.runtime.mkdir()
        self.selected = {"P196.Fixture.M" + str(i) for i in range(4)}
        self.reused = {"P196.Fixture.M" + str(i) for i in range(3)}
        self.reused_resources = {m: {
            "compile_replay_seconds": 42.25, "actual_object_key": "synthetic-object-key:" + m}
            for m in self.reused}
        self.dependencies = {m: [] for m in self.selected}
        self.layers = [sorted(self.selected)]

    def tearDown(self):
        self.owner.cleanup()

    def plan(self):
        return D.prebuild_plan(self.layers, self.selected, self.reused, self.dependencies)[1]

    def test_exact_fresh_scope_and_dependency_order(self):
        self.dependencies["P196.Fixture.M3"] = ["P196.Fixture.M2"]
        self.layers = [sorted(self.selected - {"P196.Fixture.M3"}), ["P196.Fixture.M3"]]
        plan = self.plan()
        self.assertEqual(len(plan), 1)
        self.assertEqual({row["module"] for row in plan}, self.selected - self.reused)
        self.assertTrue(all(row["reason"] == "fresh-selected-source" for row in plan))
        self.assertEqual(plan[-1]["module"], "P196.Fixture.M3")
        self.assertEqual(plan[-1]["selected_dependencies"], ["P196.Fixture.M2"])

    def test_duplicate_or_missing_layer_module_rejected(self):
        for layers in (self.layers + [[next(iter(self.selected))]], self.layers[:-1]):
            with self.assertRaises(AssertionError):
                D.prebuild_plan(layers, self.selected, self.reused, self.dependencies)

    def test_same_layer_and_forward_import_rejected(self):
        self.dependencies["P196.Fixture.M3"] = ["P196.Fixture.M2"]
        with self.assertRaises(AssertionError):
            self.plan()
        self.dependencies["P196.Fixture.M3"] = []
        self.dependencies["P196.Fixture.M0"] = ["P196.Fixture.M3"]
        self.layers = [sorted(self.selected - {"P196.Fixture.M3"}), ["P196.Fixture.M3"]]
        with self.assertRaises(AssertionError):
            self.plan()
        # Even a valid topological order cannot adopt an object whose selected
        # dependency still needs its first successful build.
        self.layers = [["P196.Fixture.M3"], sorted(self.selected - {"P196.Fixture.M3"})]
        with self.assertRaises(AssertionError):
            self.plan()

    def test_failed_dependency_skips_transitive_only_and_continues_independent(self):
        called = []
        def run(entry):
            called.append(entry["module"])
            return dict(entry, status="prebuild-failed" if entry["module"] ==
                        "P196.Fixture.M26" else "built-unreplayed")
        # This independent graph isolates transitive skipping and continuation
        # independently of the complete fresh4 source inventory.
        schedule = [
            {"module": "P196.Fixture.M26", "selected_dependencies": []},
            {"module": "P196.Fixture.M29", "selected_dependencies": []},
            {"module": "P196.Fixture.M30", "selected_dependencies": []},
            {"module": "P196.Fixture.M27", "selected_dependencies": ["P196.Fixture.M26"]},
            {"module": "P196.Fixture.M28", "selected_dependencies": ["P196.Fixture.M27"]},
        ]
        rows, states = D.run_schedule(schedule, set(), run, lambda *_: None)
        self.assertEqual(states["P196.Fixture.M26"], "prebuild-failed")
        self.assertEqual(states["P196.Fixture.M27"], "blocked-not-invoked")
        self.assertEqual(states["P196.Fixture.M28"], "blocked-not-invoked")
        self.assertNotIn("P196.Fixture.M27", called)
        self.assertNotIn("P196.Fixture.M28", called)
        self.assertIn("P196.Fixture.M30", called)
        self.assertEqual(len(called), 3)

    def test_capture_preserves_long_stdout_stderr_and_actual_nonzero_exit(self):
        command = [sys.executable, "-c",
                   "import os;os.write(1,b'A'*20001);os.write(2,b'B'*23003);raise SystemExit(7)"]
        row = D.capture_command(command, self.repo, self.runtime, "large-output")
        self.assertEqual(row["returncode"], 7)
        self.assertTrue(row["full_capture"])
        self.assertEqual(Path(row["stdout"]["path"]).read_bytes(), b"A" * 20001)
        self.assertEqual(Path(row["stderr"]["path"]).read_bytes(), b"B" * 23003)
        self.assertEqual(row["stdout"]["bytes"], 20001)
        self.assertEqual(row["stderr"]["bytes"], 23003)

    def test_capture_rejects_overwrite(self):
        (self.runtime / "stale.stdout.log").write_bytes(b"earlier complete output")
        with self.assertRaises(AssertionError):
            D.capture_command([sys.executable, "-c", "pass"], self.repo, self.runtime, "stale")
        self.assertEqual((self.runtime / "stale.stdout.log").read_bytes(), b"earlier complete output")

    def test_sorry_detection_across_chunk_boundary(self):
        path = self.runtime / "diagnostic"
        path.write_bytes(b"x" * 65529 + b"declaration uses 'sorry'" + b"y" * 70000)
        self.assertTrue(D.contains_sorry([path]))
        path.write_bytes(b"ordinary errors" * 10000)
        self.assertFalse(D.contains_sorry([path]))

    def test_runtime_paths_reject_checkout_parent_traversal_and_symlink(self):
        good = self.runtime / "one.json"
        self.assertEqual(D.safe_runtime_path(good, self.runtime, self.repo), good)
        bad = [self.repo / "one.json", self.runtime / ".." / "one.json"]
        link = self.runtime / "redirect"
        link.symlink_to(self.repo, target_is_directory=True)
        bad.append(link / "one.json")
        for path in bad:
            with self.assertRaises(AssertionError):
                D.safe_runtime_path(path, self.runtime, self.repo)

    def test_exact_six_argument_canonical_command(self):
        cfg = {"comparison_base_commit": "a" * 40,
               "canonical_command": ["python3", "tools/verify.py", "--changed", "a" * 40,
                                     "--report-json", "${RUNNER_TEMP}/w20-downstream-verification.json"]}
        result = D.canonical_command(cfg, self.runtime)
        self.assertEqual(result, ["python3", "tools/verify.py", "--changed", "a" * 40,
                                  "--report-json", str(self.runtime / "w20-downstream-verification.json")])
        cfg["canonical_command"] += ["--rules-only"]
        with self.assertRaises(AssertionError):
            D.canonical_command(cfg, self.runtime)

    def execute_fixture(self, failed=None, canonical_exit=0, interrupted=False):
        ledger = self.runtime / "ledger.json"
        ledger.write_bytes(b'{"old.foundation":"actual-old-key"}\n')
        fake_outputs = {m: {"synthetic/" + m: {"bytes": 1, "sha256": "0" * 64}}
                        for m in self.reused}
        cfg = {"comparison_base_commit": "a" * 40,
               "canonical_command": ["python3", "tools/verify.py", "--changed", "a" * 40,
                                     "--report-json", "${RUNNER_TEMP}/w20-downstream-verification.json"]}
        (self.repo / "tools").mkdir()
        (self.repo / "tools/verify.py").write_text("fixture data only\n")
        context = {"cfg": cfg, "repo": self.repo, "temp": self.runtime,
                   "root": Path("fixture-gate"), "selected": self.selected, "reused": self.reused,
                   "intake": {"prior_object_resources": {}},
                   "partial_intake": {"prior_object_resources": self.reused_resources},
                   "partial_intake_pin": {"sha256": "2" * 64},
                   "ledger_raw": ledger.read_bytes(),
                   "ledger_path": ledger, "intake_pin": {"sha256": "1" * 64},
                   "plan": self.plan()}
        calls, handlers = [], {}
        self.signal_events = []
        original_atomic_json = D.atomic_json
        def durable(path, record):
            if interrupted and record["status"] == "DRIVER_FAILED":
                for signum in (D.signal.SIGTERM, D.signal.SIGINT):
                    handlers[signum](signum, None)
                    self.signal_events.append(("cleanup", signum))
            return original_atomic_json(path, record)
        def capture(command, cwd, directory, label, before_spawn=None, after_spawn=None):
            calls.append(command)
            if interrupted:
                self.assertEqual(command[0], "lake")
                row = {"command": command, "returncode": None, "status": "running",
                       "full_capture": False,
                       "stdout": {"path": str(directory / (label + ".stdout.log"))},
                       "stderr": {"path": str(directory / (label + ".stderr.log"))}}
                if before_spawn:
                    before_spawn(row)
                if after_spawn:
                    after_spawn(row)
                self.signal_events.append(("first", D.signal.SIGTERM))
                handlers[D.signal.SIGTERM](D.signal.SIGTERM, None)
                self.fail("The first termination signal did not interrupt prebuild")
            code = canonical_exit
            if command[0] == "lake":
                module = command[2]
                code = 1 if module == failed else 0
                if code == 0:
                    fake_outputs[module] = {"synthetic/" + module: {"bytes": 1, "sha256": "0" * 64}}
            row = {"command": command, "returncode": code, "full_capture": True,
                   "stdout": {"path": str(directory / (label + ".stdout.log"))},
                   "stderr": {"path": str(directory / (label + ".stderr.log"))}}
            if before_spawn:
                before_spawn(row)
            if after_spawn:
                after_spawn(row)
            return row
        def outputs(_repo, module):
            return dict(fake_outputs.get(module, {}))
        def complete(_repo, module):
            self.assertIn(module, fake_outputs)
            return dict(fake_outputs[module])
        receipt = self.runtime / D.RECEIPT_NAME
        with mock.patch.dict(os.environ, {"GITHUB_SHA": "b" * 40, "INPUTS_SHA256": "c" * 64}), \
             mock.patch.object(D, "monitor_handshake", return_value=None), \
             mock.patch.object(D, "preserved_unchanged", return_value=None), \
             mock.patch.object(D, "capture_command", side_effect=capture), \
             mock.patch.object(D, "module_outputs", side_effect=outputs), \
             mock.patch.object(D, "require_complete_outputs", side_effect=complete), \
             mock.patch.object(D, "check_raw_file", return_value=b"x"), \
             mock.patch.object(D, "contains_sorry", return_value=False), \
             contextlib.redirect_stdout(io.StringIO()):
            if interrupted:
                with mock.patch.object(D, "load_configuration",
                                       return_value=(cfg, self.repo, context["root"], self.runtime, {})), \
                     mock.patch.object(D, "load_inputs", return_value=context), \
                     mock.patch.object(D.signal, "signal",
                                       side_effect=lambda signum, fn: handlers.__setitem__(signum, fn)), \
                     mock.patch.object(D.sys, "argv", ["prebuild_verify.py"]), \
                     mock.patch.object(D, "atomic_json", side_effect=durable):
                    with self.assertRaisesRegex(InterruptedError, "Monitor termination signal 15"):
                        D.main()
                code = None
            else:
                code = D.execute(context, receipt, self.runtime)
        return code, json.loads(receipt.read_bytes()), calls, ledger

    def test_execute_never_launches_canonical_after_prebuild_failure(self):
        code, record, calls, ledger = self.execute_fixture(failed="P196.Fixture.M3")
        self.assertEqual(code, 1)
        self.assertFalse(record["canonical_started"])
        self.assertIsNone(record["canonical_returncode"])
        self.assertEqual(record["status"], "PREBUILD_FAILED_CANONICAL_NOT_RUN")
        self.assertTrue(all(command[0] == "lake" for command in calls))
        self.assertEqual(len(calls), 1)
        self.assertEqual(record["preserved_unreplayed_count"], 3)
        self.assertEqual(record["preserved_unreplayed_modules"], sorted(self.reused))
        self.assertEqual(record["prior_unreplayed_object_resources"], self.reused_resources)
        self.assertTrue(all(command[2] not in self.reused for command in calls))
        self.assertEqual(ledger.read_bytes(), b'{"old.foundation":"actual-old-key"}\n')

    def test_execute_runs_canonical_last_on_same_outputs_and_keeps_returncode(self):
        code, record, calls, ledger = self.execute_fixture(canonical_exit=7)
        self.assertEqual(code, 7)
        self.assertEqual(len(calls), 2)
        self.assertEqual(sum(command[0] == "lake" for command in calls), 1)
        self.assertTrue(all(command[2] not in self.reused for command in calls if command[0] == "lake"))
        self.assertEqual(calls[-1], record["canonical_command"])
        self.assertTrue(record["canonical_selected_outputs_unchanged"])
        self.assertFalse(record["all_selected_modules_fresh"])
        self.assertFalse(record["mathematical_acceptance_inferred"])
        self.assertFalse(record["replay_keys_written_by_driver"])
        self.assertEqual(record["canonical_returncode"], 7)
        self.assertEqual(ledger.read_bytes(), b'{"old.foundation":"actual-old-key"}\n')

    def test_first_signal_preserves_failure_receipt_despite_repeated_delivery(self):
        code, record, calls, ledger = self.execute_fixture(interrupted=True)
        self.assertIsNone(code)
        self.assertEqual(record["status"], "DRIVER_FAILED")
        self.assertEqual(record["phase"], "failed")
        self.assertEqual(record["errors"], [
            {"type": "InterruptedError", "message": "Monitor termination signal 15"}])
        self.assertEqual(self.signal_events, [
            ("first", D.signal.SIGTERM), ("cleanup", D.signal.SIGTERM),
            ("cleanup", D.signal.SIGINT)])
        self.assertEqual(len(calls), 1)
        self.assertEqual(calls[0][0], "lake")
        self.assertFalse(record["canonical_started"])
        self.assertIsNone(record["canonical_returncode"])
        self.assertFalse(record["prebuild_ledger_modified"])
        self.assertFalse(record["active_target"]["capture"]["full_capture"])
        self.assertEqual(record["prior_unreplayed_object_resources"], self.reused_resources)
        self.assertEqual(ledger.read_bytes(), b'{"old.foundation":"actual-old-key"}\n')

    def test_preserved_foundation_scope_forbids_compilation_and_replay(self):
        foundation, selected = {"P196.Foundation"}, {"P196.New"}
        for kind in ("compile", "replay"):
            row = {"kind": kind, "module": "P196.Foundation", "pid": 123,
                   "start_boot_seconds": 10.0}
            self.assertIsNotNone(M.scope_violation(row, selected, foundation, set(), 9.0))
        row = {"kind": "replay", "module": "P196.New", "pid": 123, "start_boot_seconds": 10.0}
        self.assertIsNone(M.scope_violation(row, selected, foundation, set(), 9.0))
        reused = {"P196.New"}
        row["kind"] = "compile"
        self.assertIsNotNone(M.scope_violation(row, selected, foundation, reused, None))
        self.assertIsNotNone(M.scope_violation(row, selected, foundation, reused, 9.0))
        row["kind"] = "replay"
        self.assertIsNotNone(M.scope_violation(row, selected, foundation, reused, None))
        self.assertIsNone(M.scope_violation(row, selected, foundation, reused, 9.0))

    def test_prebuild_replay_or_unknown_compile_and_canonical_recompile_rejected(self):
        sets = ({"P196.New"}, {"P196.Foundation"}, set())
        rows = [{"kind": "replay", "module": "P196.New", "pid": 1, "start_boot_seconds": 5.0},
                {"kind": "compile", "module": "P196.Other", "pid": 2, "start_boot_seconds": 5.0}]
        for row in rows:
            self.assertIsNotNone(M.scope_violation(row, *sets, None))
        row = {"kind": "compile", "module": "P196.New", "pid": 3, "start_boot_seconds": 6.0}
        self.assertIsNotNone(M.scope_violation(row, *sets, 6.0))
        self.assertIsNone(M.scope_violation(row, *sets, 7.0))

    def test_foundation_object_time_is_preserved_without_charging_new_sources(self):
        prior = {"P196.Foundation": 3.25}
        self.assertIsNone(M.prior_total_violation({"P196.Foundation": 1196.5}, prior))
        found = M.prior_total_violation({"P196.Foundation": 1196.75}, prior)
        self.assertEqual(found["known_same_object_seconds"], 1200)
        self.assertIsNone(M.prior_total_violation({"P196.New": 900.0}, prior))
        prior["P196.Reused"] = 42.25
        self.assertIsNone(M.prior_total_violation({"P196.Reused": 1157.5}, prior))
        found = M.prior_total_violation({"P196.Reused": 1157.75}, prior)
        self.assertEqual(found["module"], "P196.Reused")
        self.assertEqual(found["known_same_object_seconds"], 1200)
        self.assertIsNone(M.prior_total_violation({"P196.Repaired": 1199.0}, prior))

    def test_original47a_hash_and_adapter_source_binding(self):
        original = PACKAGE / "original/resource_monitor.py"
        if not original.is_file():
            original = HERE / "resource_monitor.py"
        self.assertEqual(hashlib.sha256(original.read_bytes()).hexdigest(), M.ORIGINAL_MONITOR_SHA256)
        self.assertEqual(hashlib.sha256((HERE / "prebuild_verify.py").read_bytes()).hexdigest(),
                         M.DRIVER_SHA256)
        loaded = M.import_original(original)
        self.assertEqual(loaded.MEMORY_BYTES, 6442450944)
        self.assertEqual(loaded.LIMIT_SECONDS, 1200)
        altered = self.runtime / "altered_monitor.py"
        altered.write_bytes(original.read_bytes() + b"\n")
        with self.assertRaises(AssertionError):
            M.import_original(altered)

    def test_actual_fresh4_and_foundation191_source_binding(self):
        baseline = PACKAGE / "INPUTS.json"
        if not baseline.is_file():
            baseline = PACKAGE / "original/INPUTS.json"
        cfg = json.loads(baseline.read_bytes())
        api = {"module_name": lambda p: p[5:-5].replace("/", ".")}
        selected, foundation = D.source_scope(cfg, api)
        self.assertEqual((len(selected), len(foundation)), (4, 191))
        self.assertFalse(selected & foundation)
        self.assertEqual(len(cfg["required_import_closure_sha256"]), 54)
        self.assertEqual(set(cfg["preservation_import_closure_sha256"]), selected | foundation)
        flattened = [m for layer in cfg["topological_layers"] for m in layer]
        self.assertEqual(len(flattened), 4)
        self.assertEqual(set(flattened), selected)
        self.assertEqual(len(cfg["projects"]), 4)
        self.assertEqual(sum(len(p["endpoints"]) for p in cfg["projects"].values()), 4)
        malformed = []
        overlap = json.loads(json.dumps(cfg))
        old = next(iter(foundation))
        overlap["expected_existing191_sha256"].pop(old)
        overlap["expected_existing191_sha256"][next(iter(selected))] = "f" * 64
        malformed.append(overlap)
        missing = json.loads(json.dumps(cfg))
        missing["preservation_import_closure_sha256"].pop(old)
        malformed.append(missing)
        mismatch = json.loads(json.dumps(cfg))
        mismatch["expected_existing191_sha256"][old] = "f" * 64
        malformed.append(mismatch)
        missing_selected = json.loads(json.dumps(cfg))
        missing_selected["required_import_closure_sha256"].pop(next(iter(selected)))
        malformed.append(missing_selected)
        duplicate_endpoint = json.loads(json.dumps(cfg))
        project = next(p for p in duplicate_endpoint["projects"].values() if p["endpoints"])
        project["endpoints"].append(project["endpoints"][0])
        malformed.append(duplicate_endpoint)
        for damaged in malformed:
            with self.assertRaises(AssertionError):
                D.source_scope(damaged, api)

    def test_no_syntax_or_library_write_calls_in_new_driver(self):
        for path in (HERE / "prebuild_verify.py", HERE / "prebuild_monitor.py"):
            ast.parse(path.read_bytes(), filename=str(path))
        driver_source = (HERE / "prebuild_verify.py").read_text()
        self.assertNotIn("ledger_path.write", driver_source)
        self.assertNotIn("ledger_path.open(", driver_source)


def main():
    resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))
    started = time.monotonic()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Fixtures)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    receipt = {"schema": "p196-terminal16-leaf4-prebuild-python-fixtures-v1",
               "status": "passed" if result.wasSuccessful() else "failed",
               "tests_run": result.testsRun, "failures": len(result.failures), "errors": len(result.errors),
               "elapsed_seconds": time.monotonic() - started, "memory_limit_bytes": 2147483648,
               "lean_or_checker_invoked": False, "real_cache_installed_or_mutated": False,
               "canonical_subprocesses_mocked": True, "capture_subprocess_kind": "Python byte printer",
               "source_files": {p.name: {"bytes": len(p.read_bytes()),
                                        "sha256": hashlib.sha256(p.read_bytes()).hexdigest()}
                                for p in (HERE / "prebuild_verify.py", HERE / "prebuild_monitor.py",
                                          Path(__file__).resolve())}}
    destination = (Path(os.environ["RUNNER_TEMP"]) / "w20-prebuild-fixtures.json"
                   if "RUNNER_TEMP" in os.environ else PACKAGE / "FIXTURE_RESULTS.json")
    destination.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(main())
