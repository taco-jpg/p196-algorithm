#!/usr/bin/env python3
"""Source-only owned metadata fixtures for the current FULL Final11 adapter.

These tests are outside canonical tools/ and do not replace, add to, or claim
the complete separately bound current maintenance-test domain. Synthetic metadata is never a native result,
Root approval, authority, candidate binding, or execution acceptance.
"""
from __future__ import annotations

import ast
import copy
import importlib.util
import inspect
import json
from pathlib import Path
import sys
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parents[1]


def prohibit_process_or_network(event, args):
    if event in {"subprocess.Popen", "os.system", "os.posix_spawn", "os.posix_spawnp",
                 "socket.__new__", "socket.connect", "socket.bind"}:
        raise RuntimeError("No process or network is permitted by this source fixture")


sys.addaudithook(prohibit_process_or_network)


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


C = module("owned_final11_core_fixture", HERE / "core/controls/final11.py")
T = module("owned_final11_host_fixture", HERE / "host/source/host_final11.py")
PLAN_RAW = (HERE / "core/controls/final11-plan.json").read_bytes()
PLAN = json.loads(PLAN_RAW)


def owned_pin(label):
    return C.pin_bytes(("owned synthetic fixture:" + label).encode())


def bound_scope():
    value = copy.deepcopy(PLAN["native_evidence"])
    value["baseline_commit"] = C.CURRENT_B6_CANDIDATE["commit"]
    value["baseline_tree"] = C.CURRENT_B6_CANDIDATE["tree"]
    value["source_binding"] = copy.deepcopy(C.CURRENT_B6_BINDING)
    value["source_counts"] = {"tracked_files": 8185, **C.CURRENT_FULL_EXPECTED_COUNTS}
    return value


def packaging(scope):
    full = {
        "source_commit": scope["baseline_commit"], "source_tree": scope["baseline_tree"],
        "producer_manifest": scope["full_producer_manifest"],
        "producer_contract": scope["full_producer_contract"],
        "source_binding": scope["source_binding"],
        "report": owned_pin("full report"), "independent_acceptance": owned_pin("peer"),
        "run_id": 1, "attempt": 1,
        "ci": {"run_id": 1, "attempt": 1, "mode": "full",
               "conclusion": "success", "job_conclusion": "success"},
        "original_evidence": {name: owned_pin(name) for name in scope["full_original_roles"]}}
    return {
        "schema": "p196.native-evidence-packaging.request.v1",
        "binding": {
            "action": "PACKAGE_ADMITTED_FRESH_CANONICAL_FULL",
            "scope": "FRESH_ISOLATED_CANDIDATE_ONLY",
            "helper_source": scope["packager_source_reference"],
            "candidate_commit": scope["baseline_commit"],
            "candidate_tree": scope["baseline_tree"],
            "extension": None, "full": full,
            "retained_literal_audits": {
                "mode": scope["retained_literal_audits"]["mode"],
                "records": copy.deepcopy(scope["retained_literal_audits"]["records"])},
            "consumers": copy.deepcopy(scope["consumers"]),
            "authority": {"evidence": owned_pin("inert authority metadata")}},
        "source_review": owned_pin("inert source metadata"),
        "input_review": owned_pin("inert input metadata")}


def runtime_fixture():
    executable = {"path": "/owned/synthetic/bin/nonexecutable", "mode": "0o755",
                  "bytes": 1, "sha256": "a" * 64}
    limits = {"wall_seconds": 1200, "cpu_seconds": 1200,
              "virtual_memory_kib": 8388608, "stack_kib": 65536}
    result = {
        "schema_version": 1, "status": "tools-prepared", "toolchain": C.TOOLCHAIN,
        "lean_commit": C.LEAN_COMMIT, "checker_commit": C.CHECKER_COMMIT,
        "native_verification": "not-run", "main_updated": False,
        "compiler_policy": C.COMPILER_POLICY, **limits,
        "lean": {"githash": C.LEAN_COMMIT, "version": "Lean (version 4.19.0, fixture)",
                 "compiler_policy": C.COMPILER_POLICY, **limits,
                 "native": copy.deepcopy(executable), "wrapper": copy.deepcopy(executable)},
        "checker_source": {"commit": C.CHECKER_COMMIT, "clean_before_and_after_build": True},
        "checker_native": copy.deepcopy(executable), "checker_wrapper": copy.deepcopy(executable)}
    result["lean_shared_library"] = {
        "path": "/owned/synthetic/lib/lean/libleanshared.so", "mode": "0o644",
        "bytes": 1, "sha256": "b" * 64}
    result["exports"] = {
        "LEAN4CHECKER": executable["path"], "LEAN_NUM_THREADS": "1",
        "ELAN_TOOLCHAIN": C.TOOLCHAIN, "KERNEL_REPLAY_JOBS": "1",
        "KERNEL_REPLAY_BATCH_SIZE": "1", "KERNEL_REPLAY_CHUNK_SIZE": "1"}
    return result



def current_owned_binding():
    """Tiny source-shaped DATA; no current candidate or native admission."""
    names = ("lean/P196/Owned/A.lean", "lean/P196/Owned/B.lean",
             "lean/registry.d/Owned.json", "archive/owned-\u00e9-\U0001f642.txt")
    tracked = {}
    for name in names:
        p = C.pin_bytes(("Owned current codec: " + name + "\n").encode("utf-8"))
        tracked[name] = {"mode": "100644", "blob": p["git_blob"],
                         "bytes": p["bytes"], "sha256": p["sha256"]}
    native = {name: dict(row) for name, row in tracked.items() if name.startswith("lean/")}
    mathematical = {name: row["blob"] for name, row in native.items()}
    modules = {name[5:-5].replace("/", "."): row["sha256"] for name, row in native.items()
               if name.startswith("lean/P196/") and name.endswith(".lean")}
    return {"schema_version": 1, "candidate_commit": "1" * 40, "candidate_tree": "2" * 40,
            "fixture_only": True, "main_updated": False,
            "source": {"tracked_inventory": tracked, "native_inputs": native,
                       "mathematical_inputs": mathematical, "source_modules_sha256": modules,
                       "tracked_fingerprint_sha256": "a" * 64, "native_fingerprint_sha256": "b" * 64,
                       "mathematical_fingerprint_sha256": "c" * 64, "registry_sha256": "d" * 64,
                       "toolchain": C.TOOLCHAIN,
                       "counts": {"tracked_files": 4, "native_inputs": 3, "mathematical_inputs": 3,
                                  "registry_fragments": 1, "active_modules": 2,
                                  "registered_projects": 1, "registered_endpoints": 2}}}


def current_context_fixture():
    selected = {"schema": "p196.current-full-consumer.actual-context.v1", "executor": "879",
                "main_event": {"commit": "1" * 40, "tree": "2" * 40},
                "main_before": {"commit": "3" * 40, "tree": "4" * 40},
                "detached_controller": {"commit": "5" * 40, "tree": "6" * 40},
                "root_source_approval": owned_pin("synthetic Root source"),
                "root_input_approval": owned_pin("synthetic Root input"),
                "ownership_receipt": owned_pin("synthetic ownership")}
    ci = {"controller_commit": "1" * 40, "controller_tree": "2" * 40}
    context = {"GITHUB_EVENT_NAME": "push", "GITHUB_REPOSITORY": "taco-jpg/p196-algorithm",
               "GITHUB_SHA": "1" * 40, "P196_CONTROL_COMMIT": "5" * 40,
               "P196_CONTROL_TREE": "6" * 40, "P196_MAIN_BEFORE_COMMIT": "3" * 40,
               "P196_MAIN_BEFORE_TREE": "4" * 40}
    return ci, context, selected


def current_cases_fixture():
    context = {"GITHUB_RUN_ID": "1", "GITHUB_RUN_ATTEMPT": "1", "fixture_only": True}
    actual = {}
    specifications = (
        ("compiler-policy-tests", "p196.compiler-policy.synthetic-tests.v1", C.CURRENT_FULL_METHODS_40),
        ("current-full-tests", "p196.full-fresh.current-owned-tests.v1", C.CURRENT_FULL_METHODS_20))
    for name, schema, methods in specifications:
        report = {"schema": schema, "synthetic_only": True, "status": "passed",
                  "expected_count": len(methods), "actual_count": len(methods), "selected_tests": methods,
                  "failures": [], "errors": [], "skips": [], "expected_failures": [],
                  "unexpected_successes": [], "network_calls": 0, "native_invocations": 0,
                  "native_acceptance": False}
        if name == "compiler-policy-tests":
            report["production_approval"] = False
        else:
            report.update(actual_authority=None,
                          current_candidate_inventory="not supplied by synthetic fixtures")
        actual[name + ".json"] = (json.dumps(report, sort_keys=True) + "\n").encode()
        phase_name = name + "-phase"
        log = ("Owned complete phase: " + name + "\n").encode()
        p = C.pin_bytes(log)
        phase = {"schema_version": 1, "phase": phase_name, "status": "passed",
                 "returncode": 0, "runner_exit_code": 0, "timeout_seconds": 45, "argv_exact": True,
                 "run": context, "interruption_signal": None, "evidence_finalization_errors": [],
                 "terminated_remaining_descendants": [],
                 "log": {"path": phase_name + ".log", "finalization": "completed",
                         "file_fsync_succeeded": True, "bytes": p["bytes"], "stream_bytes": p["bytes"],
                         "sha256": p["sha256"], "stream_sha256": p["sha256"]}}
        actual[phase_name + ".json"] = (json.dumps(phase, sort_keys=True) + "\n").encode()
        actual[phase_name + ".log"] = log
    name = "durable-progress-tests"
    report = {"schema": "p196.durable-strong-build-progress.owned-tests.v1", "status": "PASS",
              "expected": 32, "run": 32, "failed": 0,
              "cases": [{"name": method, "status": "PASS"} for method in C.CURRENT_FULL_METHODS_32],
              "exact_case_domain": True, "network_requests": 0, "original_artifact_requests": 0,
              "native_execution": False, "native_acceptance": False}
    actual[name + ".json"] = json.dumps(report).encode()
    log = b"Owned complete durable32 phase.\n"
    p = C.pin_bytes(log)
    phase = copy.deepcopy(json.loads(actual["current-full-tests-phase.json"]))
    phase.update(phase=name + "-phase", timeout_seconds=100,
                 log={"path": name + "-phase.log", "finalization": "completed",
                      "file_fsync_succeeded": True, "bytes": p["bytes"], "stream_bytes": p["bytes"],
                      "sha256": p["sha256"], "stream_sha256": p["sha256"]})
    actual[name + "-phase.json"] = json.dumps(phase).encode()
    actual[name + "-phase.log"] = log
    return actual, context

class CurrentFullSourceFixtures(unittest.TestCase):
    def rejected(self, operation):
        with self.assertRaises((RuntimeError, ValueError, KeyError, TypeError)):
            operation()

    def test_01_actual_plan_is_inert_and_source_pins_join(self):
        self.assertEqual(C.pin_bytes(PLAN_RAW), C.PLAN_PIN)
        self.assertEqual(T.PLAN, C.PLAN_PIN)
        self.assertEqual(C.pin_bytes((HERE / "core/controls/final11.py").read_bytes()), T.CORE)
        value = PLAN["native_evidence"]
        self.assertIsNone(value["baseline_commit"])
        self.assertIsNone(value["baseline_tree"])
        self.assertIsNone(value["source_binding"])
        self.assertTrue(all(item is None for item in value["source_counts"].values()))
        for helper in (C, T):
            self.rejected(lambda: helper.require_fresh_native_scope(value))

    def test_02_all_seven_exact_count_boundaries(self):
        limits = {"tracked_files": C.current_full_codec()["MAX_FILES"],
                  "native_inputs": 16384, "mathematical_inputs": 16384,
                  "registry_fragments": 2048, "active_modules": 8192,
                  "registered_projects": 2048, "registered_endpoints": 65536}
        for helper in (C, T):
            for name, limit in limits.items():
                with self.subTest(helper=helper.__name__, count=name):
                    value = bound_scope()
                    admitted = limit if name == "tracked_files" else C.CURRENT_FULL_EXPECTED_COUNTS[name]
                    value["source_counts"][name] = admitted
                    self.assertEqual(helper.require_fresh_native_scope(value)[name], admitted)
                    invalids = [None, False, True, 0, -1, limit + 1, float(admitted), str(admitted)]
                    if name != "tracked_files":
                        invalids += [1, admitted - 1, admitted + 1, limit]
                    for invalid in invalids:
                        if type(invalid) is int and invalid == admitted:
                            continue
                        value["source_counts"][name] = invalid
                        self.rejected(lambda: helper.require_fresh_native_scope(value))
            value = bound_scope()
            del value["source_counts"]["tracked_files"]
            self.rejected(lambda: helper.require_fresh_native_scope(value))
            value = bound_scope()
            value["source_counts"]["unreviewed_extra_count"] = 1
            self.rejected(lambda: helper.require_fresh_native_scope(value))

    def test_03_required_final_selectors_and_complete_pins(self):
        for helper in (C, T):
            for name in ("baseline_commit", "baseline_tree"):
                for invalid in (None, "", "g" * 40, "1" * 39):
                    value = bound_scope()
                    value[name] = invalid
                    self.rejected(lambda: helper.require_fresh_native_scope(value))
            for name in ("source_binding", "full_producer_manifest", "full_producer_contract",
                         "packager_source_reference", "packager_source_manifest_reference",
                         "packager_runtime_contract"):
                for invalid in (None, {}, {"bytes": 1, "sha256": "a" * 64},
                                {"bytes": True, "sha256": "a" * 64, "git_blob": "b" * 40}):
                    value = bound_scope()
                    value[name] = invalid
                    self.rejected(lambda: helper.require_fresh_native_scope(value))

    def test_04_exact_original_aliases_match_both_actual_implementations(self):
        scope = bound_scope()
        package = packaging(scope)
        a = C.native_role_bindings(package, scope)
        self.assertEqual(a, T.native_role_bindings(package, scope))
        self.assertEqual(len(a), 83)
        self.assertEqual(len([name for name in a if name.startswith("full-original-")
                              and name.endswith(".bin")]), 56)
        self.assertEqual(len([name for name in a if name.startswith("retained-r3-")]), 17)
        for name, pin in scope["retained_literal_audits"]["records"].items():
            self.assertEqual(a["retained-r3-" + name], pin)

    def test_05_extension_donor_ledger_and_old_action_rejected(self):
        scope = bound_scope()
        for helper in (C, T):
            for mutation in (
                lambda b: b.update(action="PACKAGE_ADMITTED_FULL_PLUS_EXTENSION"),
                lambda b: b.update(extension={"historical": "must not add replay credit"}),
                lambda b: b["full"]["original_evidence"].update({"donor/source.json": owned_pin("donor")}),
                lambda b: b["full"]["original_evidence"].update(
                    {"progress-restored-kernel-replay-ok.json": owned_pin("ledger")}),
            ):
                package = packaging(scope)
                mutation(package["binding"])
                self.rejected(lambda: helper.native_role_bindings(package, scope))
            value = bound_scope()
            value["full_optional_original_roles"] = ["ledger"]
            self.rejected(lambda: helper.require_fresh_native_scope(value))

    def test_06_missing_or_extra_original_and_stale_role_pin_rejected(self):
        scope = bound_scope()
        for helper in (C, T):
            package = packaging(scope)
            del package["binding"]["full"]["original_evidence"][scope["full_original_roles"][0]]
            self.rejected(lambda: helper.native_role_bindings(package, scope))
            package = packaging(scope)
            key = next(iter(package["binding"]["retained_literal_audits"]["records"]))
            package["binding"]["retained_literal_audits"]["records"][key] = owned_pin("stale")
            self.rejected(lambda: helper.native_role_bindings(package, scope))
            package = packaging(scope)
            package["binding"]["retained_literal_audits"]["records"]["extra"] = owned_pin("extra")
            self.rejected(lambda: helper.native_role_bindings(package, scope))

    def test_07_current_source_helper_consumers_and_attempt_join(self):
        scope = bound_scope()
        for helper in (C, T):
            for mutation in (
                lambda b: b.update(candidate_commit="3" * 40),
                lambda b: b.update(candidate_tree="4" * 40),
                lambda b: b.update(helper_source=owned_pin("stale helper")),
                lambda b: b["full"].update(source_binding=owned_pin("stale census")),
                lambda b: b["full"].update(producer_manifest=owned_pin("stale manifest")),
                lambda b: b["full"].update(producer_contract=owned_pin("stale contract")),
                lambda b: b["full"].update(attempt=2),
                lambda b: b["full"]["ci"].update(job_conclusion="failure"),
                lambda b: b["full"]["ci"].update(mode="changed"),
                lambda b: b["consumers"].update({"unexpected.py": owned_pin("extra consumer")}),
            ):
                package = packaging(scope)
                mutation(package["binding"])
                self.rejected(lambda: helper.native_role_bindings(package, scope))

    def test_08_zero_credit_and_all_five_audits_required(self):
        for helper in (C, T):
            for mutation in (
                lambda v: v.update(inherited_replay_credit=1),
                lambda v: v.update(historical_0103_or_delta_acceptance_transferred=True),
                lambda v: v.update(fresh_literal_phases=v["fresh_literal_phases"][:4]),
                lambda v: v["retained_literal_audits"].update(argument_counts=[60, 74, 78]),
                lambda v: v["retained_literal_audits"].update(new_native_executions=1),
                lambda v: v["retained_literal_audits"].update(inherited_replay_credit=3),
            ):
                value = bound_scope()
                mutation(value)
                self.rejected(lambda: helper.require_fresh_native_scope(value))

    def test_09_retained_constants_and_actual_early_identity_guard(self):
        scope = bound_scope()
        self.assertEqual(len(C.RETAINED_R3["files"]), 14)
        self.assertEqual(len(C.RETAINED_R3["dependency_imports"]), 5)
        self.assertEqual(len(C.RETAINED_R3["records"]), 17)
        self.assertEqual([row["full_argument_count"] for row in C.THREE_FULL_TYPE_AUDITS], [60, 74, 79])
        self.assertEqual(set(C.THREE_MODULES),
                         {row["module"] for row in C.THREE_FULL_TYPE_AUDITS})
        value = {"mode": scope["retained_literal_audits"]["mode"],
                 "records": copy.deepcopy(scope["retained_literal_audits"]["records"])}
        first = next(iter(value["records"]))
        value["records"][first] = owned_pin("incorrect original")
        self.rejected(lambda: C.validate_retained_literal_audits(value, {}, {}, scope))
        scope["retained_full_type_audits"][0]["full_argument_count"] = 59
        self.rejected(lambda: C.validate_retained_literal_audits(value, {}, {}, scope))

    def test_10_exact_runtime_limits_and_exports(self):
        value = runtime_fixture()
        accepted = C.original_runtime(value, C.COMPILER_POLICY)
        self.assertEqual(accepted["compiler_policy"], C.COMPILER_POLICY)
        for key in ("wall_seconds", "cpu_seconds", "virtual_memory_kib", "stack_kib"):
            bad = copy.deepcopy(value)
            bad[key] += 1
            self.rejected(lambda: C.original_runtime(bad, C.COMPILER_POLICY))
        bad = copy.deepcopy(value)
        bad["exports"]["KERNEL_REPLAY_JOBS"] = "2"
        self.rejected(lambda: C.original_runtime(bad, C.COMPILER_POLICY))
        bad = copy.deepcopy(value)
        bad["checker_source"]["clean_before_and_after_build"] = False
        self.rejected(lambda: C.original_runtime(bad, C.COMPILER_POLICY))


        # The canonical map alone shares the worker's exact 160 MiB envelope.
        # Inspect the three actual map-read call sites without executing setup.
        map_cap = 160 * 1024 ** 2
        old_cap = 128 * 1024 ** 2
        selected = []
        for function, names in (
                (T.hydrate_original_map_objects, {"raw": "read"}),
                (T.checkpoint_contexts, {"before_map": "file_identity",
                                         "after_map": "file_identity"})):
            tree = ast.parse(inspect.getsource(function))
            calls = {}
            for node in ast.walk(tree):
                if not isinstance(node, ast.Assign) or not isinstance(node.value, ast.Call):
                    continue
                for target in node.targets:
                    if isinstance(target, ast.Name) and target.id in names:
                        self.assertNotIn(target.id, calls)
                        self.assertIsInstance(node.value.func, ast.Name)
                        self.assertEqual(node.value.func.id, names[target.id])
                        self.assertEqual(len(node.value.args), 2)
                        self.assertFalse(node.value.keywords)
                        limit = eval(compile(ast.Expression(node.value.args[1]),
                                             "<owned-map-limit>", "eval"), {"__builtins__": {}})
                        self.assertEqual(limit, map_cap)
                        calls[target.id] = limit
            self.assertEqual(set(calls), set(names))
            selected.extend(calls)
        self.assertEqual(sorted(selected), ["after_map", "before_map", "raw"])

        # Evaluate the unchanged actual ownership/size guards with bounded
        # metadata. No large file, map, process or network is created.
        for function, stat_name in ((T.read, "before"), (T.file_identity, "initial")):
            body = ast.parse(inspect.getsource(function)).body[0].body
            guard = next(node for node in body
                         if isinstance(node, ast.Expr) and isinstance(node.value, ast.Call)
                         and isinstance(node.value.func, ast.Name)
                         and node.value.func.id == "need")
            fragment = ast.fix_missing_locations(ast.Module(body=[copy.deepcopy(guard)],
                                                             type_ignores=[]))
            code = compile(fragment, "<owned-actual-map-file-guard>", "exec")
            for size in (old_cap + 1, 143283167, map_cap):
                observed = T.types.SimpleNamespace(
                    st_mode=0o100600, st_uid=T.os.getuid(), st_size=size, st_nlink=1)
                scope = {"need": T.need, "stat": T.stat, "os": T.os,
                         stat_name: observed, "limit": map_cap, "system_executable": False}
                exec(code, scope)
                with self.assertRaises(ValueError):
                    exec(code, {**scope, "limit": old_cap})
            observed.st_size = map_cap + 1
            with self.assertRaises(ValueError):
                exec(code, {**scope, stat_name: observed, "limit": map_cap})
            observed.st_size = 1
            observed.st_uid = T.os.getuid() + 1
            with self.assertRaises(ValueError):
                exec(code, {**scope, stat_name: observed, "limit": map_cap})
            observed.st_uid = T.os.getuid()
            observed.st_mode = 0o120600
            with self.assertRaises(ValueError):
                exec(code, {**scope, stat_name: observed, "limit": map_cap})

        # Exercise both whole readers on a complete tiny owned stream using
        # mocked descriptors; its real Git/SHA256 identity must still agree.
        tiny = b'{"owned-map-fixture": true}\n'
        observed = T.types.SimpleNamespace(
            st_dev=1, st_ino=2, st_mode=0o100600, st_uid=T.os.getuid(),
            st_gid=3, st_nlink=1, st_size=len(tiny), st_mtime_ns=4, st_ctime_ns=5)
        path = mock.Mock()
        path.lstat.return_value = observed
        stream = mock.MagicMock()
        stream.__enter__.return_value = stream
        stream.fileno.return_value = 7
        stream.read.return_value = tiny
        with mock.patch.object(T, "real", return_value=path), \
             mock.patch.object(T.os, "open", return_value=7) as opened, \
             mock.patch.object(T.os, "fdopen", return_value=stream), \
             mock.patch.object(T.os, "fstat", return_value=observed), \
             mock.patch.object(T, "clock", return_value=None):
            self.assertEqual(T.read(path, map_cap), tiny)
            stream.read.assert_called_once_with(map_cap + 1)
            stream.reset_mock()
            stream.read.side_effect = [tiny, b""]
            self.assertEqual(T.file_identity(path, map_cap), T.pin(tiny))
            self.assertEqual(stream.read.call_args_list, [mock.call(1024 ** 2)] * 2)
            opened.reset_mock()
            observed.st_size = map_cap + 1
            with self.assertRaises(ValueError):
                T.read(path, map_cap)
            with self.assertRaises(ValueError):
                T.file_identity(path, map_cap)
            opened.assert_not_called()

    def test_11_whole_phase_log_and_literal_query_rejections(self):
        log = b"owned complete phase stream\n"
        context = {"GITHUB_RUN_ID": "1", "GITHUB_RUN_ATTEMPT": "1"}
        candidate = {"commit": "1" * 40, "tree": "2" * 40}
        pin = C.pin_bytes(log)
        phase = {
            "schema_version": 1, "phase": "fixture", "status": "passed", "argv_exact": True,
            "returncode": 0, "runner_exit_code": 0, "timeout_seconds": 270,
            "interruption_signal": None, "evidence_finalization_errors": [],
            "terminated_remaining_descendants": [], "native_acceptance": "not-assessed",
            "run": context, "source": {"status": "git-head-identity", **candidate},
            "argv": ["owned-inert-command"], "cwd": "/owned/inert",
            "log": {"path": "fixture.log", "finalization": "completed",
                    "file_fsync_succeeded": True, "bytes": pin["bytes"],
                    "stream_bytes": pin["bytes"], "sha256": pin["sha256"],
                    "stream_sha256": pin["sha256"]},
            "started_at": "2026-01-01T00:00:00+00:00",
            "finished_at": "2026-01-01T00:00:01+00:00", "elapsed_seconds": 1}
        C.original_phase(phase, log, "fixture", 270, context, candidate)
        self.rejected(lambda: C.original_phase(phase, log[:-1], "fixture", 270, context, candidate))
        phase["runner_exit_code"] = 1
        self.rejected(lambda: C.original_phase(phase, log, "fixture", 270, context, candidate))
        valid = b"'owned.endpoint' depends on axioms: [propext]\n"
        self.assertEqual(C.literal_axioms(valid, ["owned.endpoint"]), {"owned.endpoint": ["propext"]})
        for bad in (valid + valid, valid.replace(b"propext", b"sorryAx"),
                    valid + b"warning: unexpected\n", b""):
            self.rejected(lambda: C.literal_axioms(bad, ["owned.endpoint"]))

    def test_12_complete_mathematical_map_and_existing_gate_inventory(self):
        item = {"lean/P196/Owned.lean": "1" * 40}
        self.assertEqual(C.validate_original_input_map(item, 1), item)
        self.rejected(lambda: C.validate_original_input_map(item, 2))
        for name in ("../escape.lean", "lean/.lake/Owned.lean", "research/Owned.lean"):
            self.rejected(lambda: C.validate_original_input_map({name: "1" * 40}, 1))
        self.assertEqual(len(PLAN["phases"]), 11)
        self.assertIsNone(PLAN["maintenance"]["test_count"])
        self.assertIsNone(PLAN["maintenance"]["test_ids"])
        self.assertIsNone(PLAN["current_final_scope"])
        self.assertIsNone(PLAN["python_tool_universe"]["count"])
        self.assertEqual(PLAN["python_tool_universe"]["files"], [])
        self.rejected(lambda: C.require_current_final_scope(PLAN))
        self.rejected(lambda: T.require_current_final_scope(PLAN))
        # Owned metadata checks the exact current-domain predicate, not an actual run.
        owned = copy.deepcopy(PLAN)
        candidate = {"commit": "1" * 40, "tree": "2" * 40, "tracked_count": 3}
        ids = ["test_owned.Cases.test_one", "test_owned.Cases.test_two"]
        tool = {"path": "tools/test_owned.py", "mode": "100644",
                **owned_pin("owned current Python source")}
        scope = {"schema": "p196.final11.current-tools-and-test-domain.v1",
                 "candidate": candidate, "generation_candidate": {"commit": "3" * 40, "tree": "4" * 40},
                 "tools_tree": "5" * 40, "tool_count": 1, "test_count": 2, "test_ids": ids,
                 "test_ids_sha256": C.hashlib.sha256(
                     (json.dumps(ids, ensure_ascii=True, separators=(",", ":")) + "\n").encode("ascii")).hexdigest(),
                 "tracked_inventory": owned_pin("owned complete current inventory"),
                 "generation_collection": owned_pin("owned collection"),
                 "generation_result": owned_pin("owned result"),
                 "root_scope_review": owned_pin("owned fixture only, no genuine approval")}
        owned["current_final_scope"] = scope
        owned["maintenance"]["test_count"] = 2
        owned["maintenance"]["test_ids"] = ids
        owned["python_tool_universe"] = {
            "count": 1, "tree": scope["tools_tree"],
            "observed_source": {"commit": candidate["commit"], "tree": candidate["tree"]},
            "files": [tool]}
        self.assertIs(C.require_current_final_scope(owned, candidate), scope)
        self.assertIs(T.require_current_final_scope(owned, candidate), scope)
        for alter in (
                lambda p: p["current_final_scope"].update(test_count=True),
                lambda p: p["current_final_scope"].update(test_ids=[ids[0], ids[0]]),
                lambda p: p["current_final_scope"].update(test_ids_sha256="0" * 64),
                lambda p: p["maintenance"].update(test_ids=[ids[0]]),
                lambda p: p["python_tool_universe"].update(count=2),
                lambda p: p["python_tool_universe"].update(observed_source="historical commit only"),
                lambda p: p["python_tool_universe"]["files"][0].pop("sha256"),
                lambda p: p["python_tool_universe"]["files"][0].update(mode="120000"),
                lambda p: p["current_final_scope"]["candidate"].update(tracked_count=131073),
                lambda p: p["current_final_scope"].update(root_scope_review=None)):
            invalid = copy.deepcopy(owned)
            alter(invalid)
            self.rejected(lambda: C.require_current_final_scope(invalid, candidate))
            self.rejected(lambda: T.require_current_final_scope(invalid, candidate))
        mismatch = dict(candidate, commit="6" * 40)
        self.rejected(lambda: C.require_current_final_scope(owned, mismatch))
        self.rejected(lambda: T.require_current_final_scope(owned, mismatch))
        self.assertEqual(PLAN["canonical_gate_sources"]["tools/verify.py"]["git_blob"],
                         "6c525c2261e20f137f513872d695d0040adf7200")
        gate = next(row for row in PLAN["phases"] if row["id"] == "native-composed-evidence")
        self.assertIn("--full-baseline-only", gate["argv"])
        self.assertNotIn("--extension", gate["argv"])
        self.assertEqual(PLAN["budgets"]["phase_seconds_total"], 6300)
        self.assertEqual(PLAN["budgets"]["outer_seconds_total"], 6630)
        self.assertEqual(PLAN["budgets"]["minimum_caller_remaining_seconds"], 8600)

        # Exercise the actual receipt wrapper after an explicitly stubbed admission.
        # This fixture supplies no native result and cannot run a process or network.
        composition = {"status": "passed", "mode": "full-evidence", "baseline": {},
                       "extensions": [], "coverage": {}, "identity": {}, "limits": {}}
        stream = b"owned synthetic canonical composition\n"
        with mock.patch.object(C, "OUT", Path("/owned/final11-receipt-fixture")), \
             mock.patch.object(C, "file_pin", return_value=owned_pin("phase receipt")), \
             mock.patch.object(C, "validate_composition", return_value=composition) as admitted:
            phase = C.phase_semantics(gate, {}, stream, {}, {}, {}, PLAN, {}, {})
        admitted.assert_called_once_with(stream, {}, {}, PLAN, {})
        self.assertIs(phase["native_composition"]["single_full_current_run_claimed"], True)
        with mock.patch.object(C, "OUT", Path("/owned/final11-receipt-fixture")), \
             mock.patch.object(C, "file_pin", return_value=owned_pin("phase receipt")), \
             mock.patch.object(C, "validate_composition", side_effect=RuntimeError("owned rejected admission")):
            self.rejected(lambda: C.phase_semantics(gate, {}, stream, {}, {}, {}, PLAN, {}, {}))

        # Evaluate only the actual final assignment with owned terminal dictionaries.
        # The initial running/failure claim stays false; all-gate success is required.
        main = ast.parse(inspect.getsource(C.main))
        initialized = next(node.value for node in ast.walk(main)
                           if isinstance(node, ast.Assign) and isinstance(node.value, ast.Dict)
                           and any(isinstance(target, ast.Name) and target.id == "receipt"
                                   for target in node.targets))
        initial_claim = next(value for key, value in zip(initialized.keys, initialized.values)
                             if isinstance(key, ast.Constant)
                             and key.value == "single_full_current_run_claimed")
        self.assertIs(ast.literal_eval(initial_claim), False)
        assignments = [node for node in ast.walk(main) if isinstance(node, ast.Assign)
                       and any(isinstance(target, ast.Subscript)
                               and isinstance(target.value, ast.Name) and target.value.id == "receipt"
                               and isinstance(target.slice, ast.Constant)
                               and target.slice.value == "single_full_current_run_claimed"
                               for target in node.targets)]
        self.assertEqual(len(assignments), 1)
        fragment = ast.fix_missing_locations(ast.Module(body=[copy.deepcopy(assignments[0])],
                                                       type_ignores=[]))
        code = compile(fragment, "<owned-final11-terminal-claim-fixture>", "exec")
        passed = "PASSED_ELEVEN_CANONICAL_GATES_CURRENT_FULL_EVIDENCE_ONLY"
        for status, original, expected in (
                ("RUNNING_NOT_ACCEPTED", None, False),
                ("FAILED_NOT_ACCEPTED", None, False),
                ("FAILED_NOT_ACCEPTED", {"single_full_current_run_claimed": True}, False),
                (passed, {"single_full_current_run_claimed": False}, False),
                (passed, {"single_full_current_run_claimed": True}, True)):
            terminal = {"status": status, "canonical_composition": original,
                        "single_full_current_run_claimed": False,
                        "native_invocations_by_executor": 0}
            exec(code, {"receipt": terminal})
            self.assertIs(terminal["single_full_current_run_claimed"], expected)
            self.assertEqual(terminal["native_invocations_by_executor"], 0)
        self.assertIn('terminal["single_full_current_run_claimed"] is True',
                      inspect.getsource(T.invoke))

    def test_13_shared_actual_scope_functions_are_literal_equal(self):
        for name in ("require_fresh_native_scope", "native_role_bindings"):
            self.assertEqual(inspect.getsource(getattr(C, name)), inspect.getsource(getattr(T, name)))


    def test_14_all_five_fresh_audit_sources_survive_final_packaging(self):
        paths = ["reproduction/owned/audit-" + str(i) + ".lean" for i in range(5)]
        originals = {path: {"mode": "100644", "blob": str(i + 1) * 40,
                           "bytes": 10 + i, "sha256": str(i + 1) * 64}
                     for i, path in enumerate(paths)}
        full = {
            "binding": {"source": {"tracked_inventory": originals}},
            "after": {"literal_type_audits": {
                "fresh_prior_literal_audits": [{"source": {"path": path}} for path in paths[:3]],
                "new_literal_audit": {"path": paths[3]},
                "fresh_full22_literal_audit": {"source": {"path": paths[4]}}}}}
        tracked = {path: {"mode": row["mode"], "bytes": row["bytes"],
                          "sha256": row["sha256"], "git_blob": row["blob"]}
                   for path, row in originals.items()}
        expected = C.validate_final_fresh_audit_sources(full, {"tracked": tracked})
        self.assertEqual(set(expected), set(paths))
        for path in paths:
            for key, invalid in (("mode", "100755"), ("bytes", 999),
                                 ("sha256", "f" * 64), ("git_blob", "f" * 40)):
                current = copy.deepcopy(tracked)
                current[path][key] = invalid
                self.rejected(lambda: C.validate_final_fresh_audit_sources(full, {"tracked": current}))
            current = copy.deepcopy(tracked)
            del current[path]
            self.rejected(lambda: C.validate_final_fresh_audit_sources(full, {"tracked": current}))
        bad = copy.deepcopy(full)
        bad["after"]["literal_type_audits"]["new_literal_audit"]["path"] = paths[0]
        self.rejected(lambda: C.validate_final_fresh_audit_sources(bad, {"tracked": tracked}))


    def test_15_complete_codec_roundtrip_and_canonical_rejection(self):
        owned = current_owned_binding()
        for helper in (C, T):
            codec = helper.current_full_codec()
            self.assertEqual(helper._current_pin(helper.CURRENT_FULL_CODEC_SOURCE.encode()),
                             helper.CURRENT_FULL_CODEC_PIN)
            raw = codec["encode"](owned)
            self.assertEqual(helper.decode_current_full_binding(raw), owned)
            self.assertEqual(codec["encode"](helper.decode_current_full_binding(raw)), raw)
            wire = json.loads(raw)
            for edit in ("truncated", "noncanonical", "duplicate", "identity", "extra"):
                if edit == "truncated":
                    wrong = raw[:-2]
                elif edit == "noncanonical":
                    wrong = json.dumps(wire, indent=2).encode()
                else:
                    bad = copy.deepcopy(wire)
                    if edit == "duplicate":
                        bad["tracked_rows"].append(copy.deepcopy(bad["tracked_rows"][0]))
                    if edit == "identity":
                        bad["expanded_identity"]["sha256"] = "0" * 64
                    if edit == "extra":
                        bad["unreviewed"] = True
                    wrong = codec["encoded"](bad)
                self.rejected(lambda: helper.decode_current_full_binding(wrong))

    def test_16_current_runtime_library_and_historical_policy_stay_separate(self):
        value = runtime_fixture()
        current = C.original_runtime(value, C.CURRENT_FULL_POLICY)
        self.assertEqual(current["lean_shared_library"], C.pair(value["lean_shared_library"]))
        self.assertIsNone(current["historical_shared_library_equality"])
        for key, wrong in (("path", "/owned/wrong/library"), ("mode", "regular"),
                           ("sha256", "not-a-digest"), ("bytes", True)):
            bad = copy.deepcopy(value)
            bad["lean_shared_library"][key] = wrong
            self.rejected(lambda: C.original_runtime(bad, C.CURRENT_FULL_POLICY))
        bad = copy.deepcopy(value)
        del bad["lean_shared_library"]
        self.rejected(lambda: C.original_runtime(bad, C.CURRENT_FULL_POLICY))
        old = copy.deepcopy(value)
        old["compiler_policy"] = old["lean"]["compiler_policy"] = C.HISTORICAL_COMPILER_POLICY
        del old["lean_shared_library"]
        historical = C.original_runtime(old, C.HISTORICAL_COMPILER_POLICY)
        self.assertNotIn("lean_shared_library", historical)
        self.assertNotEqual(historical["compiler_policy"], current["compiler_policy"])
        self.rejected(lambda: C.original_runtime(old, C.CURRENT_FULL_POLICY))

    def test_17_distinct_main_event_and_detached_context_require_complete_review_pins(self):
        for helper in (C, T):
            ci, context, selected = current_context_fixture()
            self.assertEqual(helper.current_full_context(ci, context, selected), selected)
            for edit in ("missing", "same_controller", "same_before", "wrong_provider",
                         "unbound_review", "wrong_executor", "extra"):
                bad, env = copy.deepcopy(selected), dict(context)
                if edit == "missing":
                    del bad["detached_controller"]
                if edit == "same_controller":
                    bad["detached_controller"] = dict(bad["main_event"])
                if edit == "same_before":
                    bad["main_before"] = dict(bad["main_event"])
                if edit == "wrong_provider":
                    env["P196_CONTROL_TREE"] = "f" * 40
                if edit == "unbound_review":
                    bad["root_input_approval"] = None
                if edit == "wrong_executor":
                    bad["executor"] = "301"
                if edit == "extra":
                    bad["historical_acceptance"] = True
                self.rejected(lambda: helper.current_full_context(ci, env, bad))

    def test_18_all_92_current_cases_and_three_complete_phases_are_required(self):
        for helper in (C, T):
            actual, context = current_cases_fixture()
            accepted = helper.current_full_owned_cases(actual, context)
            self.assertEqual([r["tests"] for r in accepted], [40, 20, 32])
            self.assertEqual(sum(r["tests"] for r in accepted), 92)
            for edit in ("missing", "count", "duplicate", "skip", "authority", "log",
                         "phase_exit", "phase_context", "native_credit"):
                bad = dict(actual)
                if edit == "missing":
                    del bad["current-full-tests-phase.log"]
                elif edit == "log":
                    bad["current-full-tests-phase.log"] = bad["current-full-tests-phase.log"][:-1]
                elif edit in ("phase_exit", "phase_context"):
                    phase = json.loads(bad["current-full-tests-phase.json"])
                    if edit == "phase_exit":
                        phase["runner_exit_code"] = 1
                    else:
                        phase["run"] = {"unexpected": "source"}
                    bad["current-full-tests-phase.json"] = json.dumps(phase).encode()
                else:
                    report = json.loads(bad["current-full-tests.json"])
                    if edit == "count":
                        report["actual_count"] = 11
                    if edit == "duplicate":
                        report["selected_tests"][1] = report["selected_tests"][0]
                    if edit == "skip":
                        report["skips"] = ["owned skipped case"]
                    if edit == "authority":
                        report["actual_authority"] = owned_pin("forbidden synthetic authority")
                    if edit == "native_credit":
                        report["native_acceptance"] = True
                    bad["current-full-tests.json"] = json.dumps(report).encode()
                self.rejected(lambda: helper.current_full_owned_cases(bad, context))

    def test_19_wire_identity_is_not_replaced_by_expanded_json_identity(self):
        owned = current_owned_binding()
        for helper in (C, T):
            codec = helper.current_full_codec()
            wire = codec["encode"](owned)
            expanded = codec["encoded"](helper.decode_current_full_binding(wire))
            self.assertNotEqual(helper._current_pin(wire), helper._current_pin(expanded))
            self.assertEqual(json.loads(wire)["expanded_identity"], helper._current_pin(expanded))
            self.rejected(lambda: helper.decode_current_full_binding(expanded))
            self.rejected(lambda: helper.decode_current_full_binding(wire + b"\n"))

    def test_20_current_domain_roles_controls_and_all_fresh_audits_remain_exact(self):
        scope = bound_scope()
        self.assertEqual(scope["source_counts"], {"tracked_files": 8185,
                                                   **C.CURRENT_FULL_EXPECTED_COUNTS})
        self.assertEqual(scope["source_counts"]["active_modules"], 7492)
        self.assertEqual(len(scope["full_control_files"]), 15)
        self.assertEqual(len(scope["full_original_roles"]), 56)
        self.assertEqual(scope["original_copy_alias_count"], 83)
        self.assertEqual(len(scope["retained_literal_audits"]["records"]), 17)
        self.assertEqual(len(scope["retained_literal_audits"]["files"]), 14)
        self.assertEqual(scope["inherited_replay_credit"], 0)
        self.assertIs(scope["historical_0103_or_delta_acceptance_transferred"], False)
        self.assertEqual(scope["fresh_literal_phases"], [
            "fresh-incoming-full-type-audit", "fresh-twelve-full-type-audit",
            "fresh-fourteen-full-type-audit", "one-low-full-type-audit",
            "full22-full-type-audit"])
        self.assertEqual(C.CURRENT_FULL_POLICY["compiler_argv_prefix"],
                         ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true"])
        self.assertEqual(C.CURRENT_FULL_POLICY["checker_argv_prefix"], [])
        for helper in (C, T):
            self.assertEqual(helper.require_fresh_native_scope(scope)["active_modules"], 7492)
            for wrong in (7491, 7493):
                bad = copy.deepcopy(scope); bad["source_counts"]["active_modules"] = wrong
                self.rejected(lambda: helper.require_fresh_native_scope(bad))

    def test_21_each_durable_original_is_mandatory(self):
        for helper in (C, T):
            for name in ("durable-progress-tests.json", "durable-progress-tests-phase.json",
                         "durable-progress-tests-phase.log"):
                actual, context = current_cases_fixture()
                del actual[name]
                self.rejected(lambda: helper.current_full_owned_cases(actual, context))

    def test_22_durable_counts_are_exact_integers(self):
        for key in ("expected", "run", "failed"):
            for value in (True, 31, 33, -1):
                actual, context = current_cases_fixture()
                report = json.loads(actual["durable-progress-tests.json"])
                report[key] = value
                actual["durable-progress-tests.json"] = json.dumps(report).encode()
                self.rejected(lambda: C.current_full_owned_cases(actual, context))

    def test_23_durable_complete_case_names_and_order_are_checked(self):
        for change in ("duplicate", "missing", "extra", "reversed", "unknown"):
            actual, context = current_cases_fixture()
            report = json.loads(actual["durable-progress-tests.json"])
            if change == "duplicate":
                report["cases"][1] = copy.deepcopy(report["cases"][0])
            elif change == "missing":
                report["cases"].pop()
            elif change == "extra":
                report["cases"].append({"name": "test33_invented", "status": "PASS"})
            elif change == "reversed":
                report["cases"].reverse()
            else:
                report["cases"][0]["name"] = "test01_unrecognized"
            actual["durable-progress-tests.json"] = json.dumps(report).encode()
            self.rejected(lambda: C.current_full_owned_cases(actual, context))

    def test_24_durable_failed_skipped_and_incomplete_cases_reject(self):
        for status in ("FAIL", "ERROR", "SKIP"):
            actual, context = current_cases_fixture()
            report = json.loads(actual["durable-progress-tests.json"])
            report["cases"][0]["status"] = status
            actual["durable-progress-tests.json"] = json.dumps(report).encode()
            self.rejected(lambda: C.current_full_owned_cases(actual, context))
        for field, value in (("status", "FAIL"), ("exact_case_domain", False)):
            actual, context = current_cases_fixture()
            report = json.loads(actual["durable-progress-tests.json"])
            report[field] = value
            actual["durable-progress-tests.json"] = json.dumps(report).encode()
            self.rejected(lambda: T.current_full_owned_cases(actual, context))

    def test_25_durable_transport_never_supplies_native_or_endpoint_credit(self):
        for field, value in (("network_requests", 1), ("original_artifact_requests", 1),
                             ("network_requests", False), ("native_execution", True),
                             ("native_acceptance", True)):
            actual, context = current_cases_fixture()
            report = json.loads(actual["durable-progress-tests.json"])
            report[field] = value
            actual["durable-progress-tests.json"] = json.dumps(report).encode()
            self.rejected(lambda: C.current_full_owned_cases(actual, context))

    def test_26_durable_phase_uses_actual100_seconds_and_complete_zero_exit(self):
        for field, value in (("timeout_seconds", 45), ("timeout_seconds", 101),
                             ("returncode", 1), ("runner_exit_code", 1),
                             ("runner_exit_code", False), ("argv_exact", False),
                             ("run", {"different": "provider"}),
                             ("interruption_signal", 15),
                             ("terminated_remaining_descendants", [123]),
                             ("evidence_finalization_errors", ["incomplete"])):
            actual, context = current_cases_fixture()
            phase = json.loads(actual["durable-progress-tests-phase.json"])
            phase[field] = value
            actual["durable-progress-tests-phase.json"] = json.dumps(phase).encode()
            self.rejected(lambda: T.current_full_owned_cases(actual, context))

    def test_27_durable_stream_identity_and_finalization_are_required(self):
        for field, value in (("path", "wrong.log"), ("bytes", 0), ("stream_bytes", 0),
                             ("sha256", "0" * 64), ("stream_sha256", "0" * 64),
                             ("finalization", "pending"), ("file_fsync_succeeded", False)):
            actual, context = current_cases_fixture()
            phase = json.loads(actual["durable-progress-tests-phase.json"])
            phase["log"][field] = value
            actual["durable-progress-tests-phase.json"] = json.dumps(phase).encode()
            self.rejected(lambda: C.current_full_owned_cases(actual, context))
        actual, context = current_cases_fixture()
        actual["durable-progress-tests-phase.log"] += b"unaccounted"
        self.rejected(lambda: C.current_full_owned_cases(actual, context))

    def test_28_old12_and_unselected_snapshot116_cannot_satisfy_current92(self):
        for field, value in (("expected_count", 12), ("actual_count", 12)):
            actual, context = current_cases_fixture()
            report = json.loads(actual["current-full-tests.json"])
            report[field] = value
            actual["current-full-tests.json"] = json.dumps(report).encode()
            self.rejected(lambda: C.current_full_owned_cases(actual, context))
        actual, context = current_cases_fixture()
        report = json.loads(actual["durable-progress-tests.json"])
        report.update(expected=56, run=56)
        actual["durable-progress-tests.json"] = json.dumps(report).encode()
        self.rejected(lambda: T.current_full_owned_cases(actual, context))

    def test_29_exact_b6_wire_join_uses_complete_identity(self):
        raw = b"Owned finite source-shaped wire; no native DATA.\n"
        binding = {"candidate_commit": C.CURRENT_B6_CANDIDATE["commit"],
                   "candidate_tree": C.CURRENT_B6_CANDIDATE["tree"],
                   "control_files": copy.deepcopy(C.CURRENT_B6_CONTROL_FILES)}
        for helper in (C, T):
            with mock.patch.object(helper, "CURRENT_B6_BINDING", helper._current_pin(raw)):
                self.assertIs(helper.current_b6_source_binding(binding, raw), binding)
                self.rejected(lambda: helper.current_b6_source_binding(binding, raw + b"\n"))
                for key in ("bytes", "sha256", "git_blob"):
                    bad = dict(helper.CURRENT_B6_BINDING)
                    bad[key] = 0 if key == "bytes" else "0" * len(bad[key])
                    with mock.patch.object(helper, "CURRENT_B6_BINDING", bad):
                        self.rejected(lambda: helper.current_b6_source_binding(binding, raw))

    def test_30_b6_candidate_and_all_fifteen_controls_are_exact(self):
        raw = b"Owned b6 source fixture only."
        correct = {"candidate_commit": C.CURRENT_B6_CANDIDATE["commit"],
                   "candidate_tree": C.CURRENT_B6_CANDIDATE["tree"],
                   "control_files": copy.deepcopy(C.CURRENT_B6_CONTROL_FILES)}
        with mock.patch.object(C, "CURRENT_B6_BINDING", C._current_pin(raw)):
            for name in ("candidate_commit", "candidate_tree"):
                bad = copy.deepcopy(correct); bad[name] = "0" * 40
                self.rejected(lambda: C.current_b6_source_binding(bad, raw))
            for name in sorted(correct["control_files"]):
                bad = copy.deepcopy(correct); bad["control_files"][name]["sha256"] = "0" * 64
                self.rejected(lambda: C.current_b6_source_binding(bad, raw))
            bad = copy.deepcopy(correct)
            bad["control_files"]["final_full_gate.py"]["git_blob"] = "0" * 40
            self.rejected(lambda: C.current_b6_source_binding(bad, raw))

    def test_31_native_basis_is_distinct_from_later_final_tree_scope(self):
        scope = bound_scope()
        self.assertEqual(C.require_fresh_native_scope(scope)["active_modules"], 7492)
        self.assertEqual(scope["baseline_commit"], "b283d2db20630113f53ca5f8ceff7d8212218480")
        for key, value in (("baseline_commit", "35dae5494f2e8b73eb60b138a85401870f9afd7a"),
                           ("baseline_tree", "90e1928dd8d1d2f6aa87b0ba0142c0fbc071ec43"),
                           ("source_binding", owned_pin("unrelated later binding"))):
            bad = copy.deepcopy(scope); bad[key] = value
            self.rejected(lambda: C.require_fresh_native_scope(bad))
        self.assertIsNone(PLAN["current_final_scope"])
        self.assertIsNone(PLAN["python_tool_universe"]["count"])
        self.assertEqual(len(PLAN["phases"]), 11)
        source = inspect.getsource(C.native_inputs)
        self.assertIn('for name, row in base_state["native_inputs"].items():', source)
        self.assertIn('current["mode"] == row["mode"]', source)
        self.assertIn('current["sha256"] == row["sha256"]', source)

    def test_32_complete_b6_role_and_case_domain_has_no_snapshot_admission(self):
        scope = bound_scope()
        self.assertEqual(len(scope["full_original_roles"]), 56)
        self.assertEqual(scope["original_copy_alias_count"], 83)
        for name in ("cache-save-phase.json", "cache-save-phase.log", "cache-save-guard.json",
                     "durable-progress-tests.json", "durable-progress-tests-phase.json",
                     "durable-progress-tests-phase.log"):
            self.assertIn(name, scope["full_original_roles"])
        self.assertEqual(len(C.CURRENT_FULL_METHODS_40), 40)
        self.assertEqual(len(C.CURRENT_FULL_METHODS_20), 20)
        self.assertEqual(len(C.CURRENT_FULL_METHODS_32), 32)
        self.assertEqual(scope["current_fresh_b6"]["snapshot_consumer_116_selected"], False)
        self.assertIsNone(scope["current_fresh_b6"]["actual_success_DATA"])


if __name__ == "__main__":
    unittest.main()
