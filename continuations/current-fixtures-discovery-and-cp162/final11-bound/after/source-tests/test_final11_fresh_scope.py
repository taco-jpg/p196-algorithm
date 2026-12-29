#!/usr/bin/env python3
"""Source-only owned metadata fixtures for the current FULL Final11 adapter.

These tests are outside canonical tools/ and do not replace, add to, or claim
the required current actual-discovery-bound maintenance tests. Synthetic metadata is never a native result,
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
    value["baseline_commit"] = "1" * 40
    value["baseline_tree"] = "2" * 40
    value["source_binding"] = owned_pin("source binding")
    value["source_counts"] = {
        "tracked_files": 1, "native_inputs": 1, "mathematical_inputs": 1,
        "registry_fragments": 1, "active_modules": 1,
        "registered_projects": 1, "registered_endpoints": 1}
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
    executable = {"path": "/owned/synthetic/nonexecutable", "mode": "0o755",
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
    result["exports"] = {
        "LEAN4CHECKER": executable["path"], "LEAN_NUM_THREADS": "1",
        "ELAN_TOOLCHAIN": C.TOOLCHAIN, "KERNEL_REPLAY_JOBS": "1",
        "KERNEL_REPLAY_BATCH_SIZE": "1", "KERNEL_REPLAY_CHUNK_SIZE": "1"}
    return result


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
        limits = {"tracked_files": 65536, "native_inputs": 16384, "mathematical_inputs": 16384,
                  "registry_fragments": 2048, "active_modules": 8192,
                  "registered_projects": 2048, "registered_endpoints": 65536}
        for helper in (C, T):
            for name, limit in limits.items():
                with self.subTest(helper=helper.__name__, count=name):
                    value = bound_scope()
                    value["source_counts"][name] = limit
                    self.assertEqual(helper.require_fresh_native_scope(value)[name], limit)
                    for invalid in (None, False, True, 0, -1, limit + 1, float(limit), str(limit)):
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
        self.assertEqual(len(a), 95)
        self.assertEqual(len([name for name in a if name.startswith("full-original-")
                              and name.endswith(".bin")]), 68)
        self.assertEqual(len([name for name in a if name.startswith("retained-r3-")]), 17)
        for name, pin in scope["retained_literal_audits"]["records"].items():
            self.assertEqual(a["retained-r3-" + name], pin)

        optional = scope["full_optional_original_roles"][0]
        package["binding"]["full"]["original_evidence"][optional] = owned_pin("retained ledger")
        for helper in (C, T):
            selected = helper.native_role_bindings(package, scope)
            self.assertEqual(len(selected), 96)
            self.assertEqual(len([name for name in selected if name.startswith("full-original-")
                                  and name.endswith(".bin")]), 69)

    def test_05_extension_donor_ledger_and_old_action_rejected(self):
        scope = bound_scope()
        for helper in (C, T):
            for mutation in (
                lambda b: b.update(action="PACKAGE_ADMITTED_FULL_PLUS_EXTENSION"),
                lambda b: b.update(extension={"historical": "must not add replay credit"}),
                lambda b: b["full"]["original_evidence"].update({"donor/source.json": owned_pin("donor")}),
                lambda b: b["full"]["original_evidence"].update(
                    {"unlisted-progress-ledger.json": owned_pin("ledger")}),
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
        self.assertEqual(PLAN["maintenance"]["historical_discovery_test_count"], 968)
        self.assertEqual(PLAN["python_tool_universe"]["count"], 103)
        self.assertEqual(len(PLAN["python_tool_universe"]["files"]), 103)
        self.assertEqual(PLAN["python_tool_universe"]["tree"],
                         "f07f3daabb365493a60c8b7515199dcd82c8056d")
        self.assertEqual(inspect.getsource(C.require_maintenance_scope),
                         inspect.getsource(T.require_maintenance_scope))
        for helper, identity in ((C, C.pin_bytes), (T, T.pin)):
            if PLAN["maintenance"]["test_count"] is None:
                for field in ("ordered_test_ids", "ordered_test_ids_identity", "actual_discovery"):
                    self.assertIsNone(PLAN["maintenance"][field])
                self.rejected(lambda: helper.require_maintenance_scope(PLAN, identity))
            else:
                current = helper.require_maintenance_scope(PLAN, identity)
                self.assertEqual(current["count"], len(current["ids"]))

        # Owned metadata exercises the exact shared admission and ordered-ID guard.
        # It is not an actual discovery DATA record or a canonical test result.
        owned = copy.deepcopy(PLAN)
        ids = ["owned.First.test_alpha", "owned.Second.test_beta\u00e9"]
        identity = C.pin_bytes(C.encoded(ids))
        requirements = owned["maintenance"]["discovery_binding_requirements"]
        proof = {
            "schema": "p196.final11.bound-actual-discovery.v1",
            "source_cut": {"commit": "1" * 40, "tree": "2" * 40,
                           "tools_tree": requirements["tools_tree"]},
            "tools_tree": requirements["tools_tree"],
            "complete_tools_inventory": requirements["complete_tools_inventory"],
            "producer_manifest": requirements["producer_manifest"],
            "records": {name: owned_pin("complete discovery body:" + name)
                        for name in requirements["complete_DATA_records"]},
            "ordered_ids": identity,
            "original_ordered_ids": C.pin_bytes((json.dumps(ids, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()),
            "observed_count": len(ids),
            "tests_executed_by_probe": 0,
            "historical_outcome": {"status": "failed", "returncode": 1,
                                   "unchanged_prior_predicate_passed": False}}
        owned["maintenance"].update(test_count=len(ids), ordered_test_ids=ids,
                                    ordered_test_ids_identity=identity, actual_discovery=proof)
        for helper, pin in ((C, C.pin_bytes), (T, T.pin)):
            accepted = helper.require_maintenance_scope(owned, pin)
            self.assertEqual(accepted["count"], 2)
            self.assertEqual(accepted["ids"], ids)
            for invalid in (None, False, True, 0, -1, 1, 3, 2.0, "2"):
                value = copy.deepcopy(owned)
                value["maintenance"]["test_count"] = invalid
                self.rejected(lambda: helper.require_maintenance_scope(value, pin))
            for invalid in (None, [ids[0], ids[0]], list(reversed(ids)), [ids[0]], ["", ids[1]]):
                value = copy.deepcopy(owned)
                value["maintenance"]["ordered_test_ids"] = invalid
                self.rejected(lambda: helper.require_maintenance_scope(value, pin))
            for mutation in (
                lambda b: b["records"].pop("Root-adoption.json"),
                lambda b: b["records"].update({"Root-adoption.json": None}),
                lambda b: b["records"].update({"unexpected.json": owned_pin("unexpected")}),
                lambda b: b.update(tools_tree="3" * 40),
                lambda b: b["source_cut"].update(tools_tree="3" * 40),
                lambda b: b.update(observed_count=True),
                lambda b: b.update(original_ordered_ids=owned_pin("incorrect original encoding")),
                lambda b: b.update(tests_executed_by_probe=1),
                lambda b: b["historical_outcome"].update(returncode=0),
                lambda b: b["historical_outcome"].update(returncode=True),
                lambda b: b["historical_outcome"].update(unchanged_prior_predicate_passed=0),
            ):
                value = copy.deepcopy(owned)
                mutation(value["maintenance"]["actual_discovery"])
                self.rejected(lambda: helper.require_maintenance_scope(value, pin))

        guards = [node for node in ast.walk(ast.parse(inspect.getsource(C.probes)))
                  if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                  and node.func.id == "need" and len(node.args) == 2
                  and isinstance(node.args[1], ast.Constant)
                  and node.args[1].value ==
                  "Runtime ordered discovery IDs differ from Root-adopted DATA"]
        self.assertEqual(len(guards), 1)
        expression = compile(ast.fix_missing_locations(ast.Expression(guards[0].args[0])),
                             "<owned-current-discovery-guard>", "eval")
        scope = {"expected": {"ids": ids, "identity": identity},
                 "pin_bytes": C.pin_bytes, "encoded": C.encoded}
        self.assertTrue(eval(expression, {"__builtins__": {}}, {**scope, "value": {"ids": ids}}))
        for invalid in (list(reversed(ids)), [ids[0]], [ids[0], ids[0]]):
            self.assertFalse(eval(expression, {"__builtins__": {}},
                                  {**scope, "value": {"ids": invalid}}))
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


if __name__ == "__main__":
    unittest.main()
