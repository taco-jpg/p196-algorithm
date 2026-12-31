#!/usr/bin/env python3
"""Owned artifact-native fixtures. No network, original endpoint, Git, Lean or real Root grant."""
from __future__ import annotations
import argparse
import contextlib
import copy
import datetime
import functools
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compiler_policy_transition as P
import compilation_progress as C
import binding_codec as B
import final_full_gate as G
import test_current_full as T


def fixed_module(name, path, expected):
    raw_pin, _raw = P.read_file(path, 256 * 1024, True)
    if raw_pin != expected:
        raise ValueError("EXACT_OWNED_FIXTURE_MODULE_SOURCE")
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


PRODUCER_FIXTURE = HERE / "inputs/producer-fixture"
for _name, _expected in C.DURABLE_ORIGINAL_CONTROLS.items():
    _actual, _ = P.read_file(PRODUCER_FIXTURE / _name, 2 * 1024 * 1024)
    if {k: _actual[k] for k in ("bytes", "sha256")} != _expected:
        raise ValueError("EXACT_ORIGINAL_FIFTEEN_FIXTURE_CONTROLS")
D = fixed_module("owned_fixed_durable_reader", PRODUCER_FIXTURE / "durable_build_progress.py", C.DURABLE_READER)
F = fixed_module("owned_fixed_durable_fixture", PRODUCER_FIXTURE / "test_durable_build_progress.py", C.DURABLE_READER_TESTS)


@functools.lru_cache(maxsize=1)
def original_fixture():
    original = T.current_native_fixture()
    original["candidate_commit"] = C.DURABLE_TARGET["candidate"]["commit"]
    original["candidate_tree"] = C.DURABLE_TARGET["candidate"]["tree"]
    original["control_files"] = copy.deepcopy(C.DURABLE_ORIGINAL_CONTROLS)
    original["compiler_policy_execution"] = P.execution_contract(original["source"])
    return B.encode(original)


def encoded(value):
    return D.canonical(value)


def complete_phase(provider, name, status="passed", returncode=0):
    return {"phase": name, "status": status, "returncode": returncode,
            "runner_exit_code": returncode, "finished_at": "2026-01-01T01:00:00+00:00",
            "run": copy.deepcopy(provider), "timeout_seconds": 18480,
            "owned_fixture_only": True}


@contextlib.contextmanager
def owned_fixture():
    with tempfile.TemporaryDirectory(prefix="p196-artifact-native-owned-") as td, contextlib.ExitStack() as stack:
        root = Path(td)
        evidence, workspace, package = root / "evidence", root / "workspace", root / "package"
        evidence.mkdir()
        workspace.mkdir()
        package.mkdir()
        candidate = workspace / "candidate"
        (candidate / "lean").mkdir(parents=True)
        env = {
            "RUNNER_TEMP": str(root), "GITHUB_WORKSPACE": str(workspace),
            "GITHUB_REPOSITORY": "taco-jpg/p196-algorithm", "GITHUB_SHA": "e" * 40,
            "GITHUB_RUN_ID": "999999991", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_JOB": "native",
            "GITHUB_WORKFLOW": "Owned artifact-native fixture", "GITHUB_EVENT_NAME": "push",
            "P196_CANDIDATE_COMMIT": C.DURABLE_TARGET["candidate"]["commit"],
            "P196_CANDIDATE_TREE": C.DURABLE_TARGET["candidate"]["tree"],
            "P196_CONTROL_COMMIT": "d" * 40, "P196_CONTROL_TREE": "c" * 40,
            "P196_MAIN_BEFORE_COMMIT": "b" * 40, "P196_MAIN_BEFORE_TREE": "a" * 40,
            "P196_FINAL_BINDING_SHA256": "7" * 64,
        }
        stack.enter_context(mock.patch.dict(os.environ, env))
        os.environ.pop("P196_RESTORED_CACHE_HIT", None)
        os.environ.pop("P196_RESTORED_CACHE_KEY", None)
        stack.enter_context(mock.patch.object(C, "PACKAGE", package))
        (root / "original").mkdir()
        fixture = F.fixture(root / "original")
        old = B.decode(original_fixture())
        target = copy.deepcopy(C.DURABLE_TARGET)
        target["binding"] = D.identity(original_fixture())
        stack.enter_context(mock.patch.object(C, "DURABLE_TARGET", target))
        provider = fixture["manifest"]["producer"]
        provider.update({
            "GITHUB_RUN_ID": target["run_id"], "GITHUB_SHA": target["head"],
            "P196_CONTROL_COMMIT": target["controller"]["commit"],
            "P196_CONTROL_TREE": target["controller"]["tree"],
            "P196_CANDIDATE_COMMIT": target["candidate"]["commit"],
            "P196_CANDIDATE_TREE": target["candidate"]["tree"],
        })
        runtime_key = {
            "toolchain": P.TOOLCHAIN, "lean_commit": P.LEAN_COMMIT, "checker_commit": P.CHECKER_COMMIT,
            "lean_version": "owned synthetic official-policy fixture",
            "lean_native": {"bytes": 11, "sha256": "1" * 64},
            "checker_native": {"bytes": 22, "sha256": "2" * 64},
            "lean_shared_library": {"bytes": 33, "sha256": "3" * 64},
            "historical_shared_library_equality": None,
            "compiler_policy": old["runtime_contract"]["compiler_policy"],
        }
        runtime_binding = {
            "schema_version": 2, "toolchain": P.TOOLCHAIN, "lean_commit": P.LEAN_COMMIT,
            "checker_commit": P.CHECKER_COMMIT, "compiler_policy": runtime_key["compiler_policy"],
            "lean_native_sha256": runtime_key["lean_native"]["sha256"],
            "checker_native_sha256": runtime_key["checker_native"]["sha256"],
            "verifier_sha256": P.VERIFIER_SHA256, "owned_fixture_only": True,
        }
        F.alter_member(fixture, "cache/" + D.RUNTIME, encoded(runtime_binding))
        census = fixture["manifest"]["cache_census"]
        runtime_entry = next(x for x in fixture["manifest"]["entries"] if x["path"] == "cache/" + D.RUNTIME)
        census["files"][D.RUNTIME] = {k: runtime_entry[k] for k in ("bytes", "sha256", "mode")}
        cache_source = {
            "binding_sha256": target["binding"]["sha256"], "candidate_commit": target["candidate"]["commit"],
            "candidate_tree": target["candidate"]["tree"],
            "tracked_fingerprint_sha256": old["source"]["tracked_fingerprint_sha256"],
            "mathematical_fingerprint_sha256": old["source"]["mathematical_fingerprint_sha256"],
            "cache_epoch": old["cache_epoch"],
        }
        marker = {"schema_version": 1, "source": cache_source, "runtime": runtime_key, "contents": census,
                  "native_acceptance": "not-asserted; inspect original full report and final receipt"}
        marker_raw = encoded(marker)
        F.alter_member(fixture, "cache/" + D.MARKER, marker_raw)
        runtime = {
            "status": "tools-prepared", "compiler_policy": runtime_key["compiler_policy"],
            "replay_cache": {"expected": runtime_binding, "action": "fresh-ledger-required",
                             "previous_binding_matches": False},
            "compiler_policy_transition": {"status": "AUTHORIZED_FRESH_COMPILER_POLICY_RUNTIME_SETUP",
                                           "inherited_replay_acceptance": False},
        }
        source_summary = {k: v for k, v in old["source"].items() if k not in (
            "tracked_inventory", "native_inputs", "mathematical_inputs", "source_modules_sha256")}
        values = {
            "source-before.json": {
                "status": "ready-for-full-verification", "source": source_summary,
                "cache_source": cache_source, "runtime": runtime_key, "provider_context": provider,
            },
            "runtime-preparation.json": runtime,
            "canonical-verification.json": complete_phase(provider, "canonical-verification", "failed", 1),
            "cache-save-guard.json": {
                "status": "source-bound-progress-preserved", "native_acceptance": "not-asserted",
                "marker": {k: D.identity(marker_raw)[k] for k in ("bytes", "sha256")},
            },
            "cache-source-check.json": {
                "action": "fresh-empty-project-cache", "previous_marker": None,
                "policy_binding": target["binding"], "native_verification": "not-run",
            },
        }
        for name in ("cache-save-phase.json", "compiler-policy-tests-phase.json",
                     "current-full-tests-phase.json", "durable-progress-tests-phase.json"):
            values[name] = complete_phase(provider, name.removesuffix(".json"))
        for name, value in values.items():
            F.alter_member(fixture, C.DURABLE_RECORD_PATHS[name], encoded(value))
        F.alter_member(fixture, "evidence/final-binding.json", original_fixture())
        authority = D.parse(fixture["sources"]["evidence/compiler-policy-authorization.json"].read_bytes())
        authority["binding"] = target["binding"]
        F.alter_member(fixture, "evidence/compiler-policy-authorization.json", encoded(authority))
        fixture["authority"] = D.identity(encoded(authority))
        fixture["manifest"].update(binding=target["binding"], runtime_key=runtime_key, cache_source=cache_source)
        archive, first_data, _ = F.seal(fixture)
        index_raw = (archive / "build-progress.index.json").read_bytes()
        index = D.parse(index_raw)
        adoption = {
            "schema": "p196.durable-full.Root-SOURCE-actual-adoption.v1",
            "status": "ROOT_ACCEPTED_EXACT_SOURCE_AND_IMMUTABLE_CONTROLLER", "executor": "879",
            "controller": target["controller"], "binding": target["binding"],
            "current_required_cases": {"policy": 40, "current_controller": 20,
                                       "durable_transport": 32, "total": 92},
            "owned_fixture_only": True,
        }
        adoption_raw = encoded(adoption)
        stack.enter_context(mock.patch.object(C, "DURABLE_SOURCE_ADOPTION", D.identity(adoption_raw)))
        data = D.parse(first_data)
        data["source_adoption"] = D.identity(adoption_raw)
        data_raw = encoded(data)
        input_dir = package / "inputs/durable-artifact"
        input_dir.mkdir(parents=True)
        (input_dir / "Root-DATA.json").write_bytes(data_raw)
        (input_dir / "producer-Root-SOURCE.json").write_bytes(adoption_raw)
        (input_dir / "durable_input_reader.py").write_bytes((PRODUCER_FIXTURE / "durable_build_progress.py").read_bytes())
        (package / "test_durable_artifact_native.py").write_bytes(Path(__file__).read_bytes())
        providers = {
            "original-run.json": {"id": int(target["run_id"]), "run_attempt": 1,
                                  "head_sha": target["head"], "status": "completed", "conclusion": "failure"},
            "original-job.json": {"id": 777, "run_id": int(target["run_id"]), "head_sha": target["head"],
                                  "status": "completed", "conclusion": "failure"},
            "original-artifact.json": {
                "id": data["artifact"]["id"], "name": data["artifact"]["name"],
                "size_in_bytes": data["artifact"]["archive"]["bytes"],
                "digest": "sha256:" + data["artifact"]["archive"]["sha256"],
            },
        }
        provider_pins = {}
        for name, value in providers.items():
            raw = encoded(value)
            (input_dir / name).write_bytes(raw)
            provider_pins[name] = D.identity(raw)
        config = {
            "schema": C.DURABLE_SCHEMA + ".donor.v1", "status": "COMPLETE_SNAPSHOT_DATA_BOUND_NO_NATIVE_CREDIT",
            "producer": target, "producer_job_id": "777", "Root_DATA": D.identity(data_raw),
            "producer_source_adoption": D.identity(adoption_raw),
            "reader": C.DURABLE_READER, "reader_tests": C.DURABLE_READER_TESTS,
            "snapshot_index": D.identity(index_raw), "snapshot_manifest": index["manifest"],
            "custody": {"commit": "a" * 40, "tree": "b" * 40, "ordered_parents": ["c" * 40],
                        "ref": "refs/heads/organization/owned-durable-fixture", "prefix": "snapshot"},
            "files": {name: {"identity": D.identity(fixture["sources"][path].read_bytes()), "original_member": path}
                      for name, path in C.DURABLE_RECORD_PATHS.items()},
            "providers": provider_pins, "source_counts": old["source"]["counts"], "runtime_key": runtime_key,
            "marker": {k: D.identity(marker_raw)[k] for k in ("bytes", "sha256")},
            "control_transition": {
                name: {"before": old["control_files"][name], "after": G.control_identity()[name]}
                for name in C.DURABLE_CHANGED_CONTROLS},
            "limits": C.DURABLE_INPUT_LIMITS, "completed_build_count": None,
            "inherited_replay_acceptance": False, "native_acceptance": False,
        }
        current = copy.deepcopy(old)
        current["control_files"] = G.control_identity()
        current["compiler_policy_execution"] = C.durable_execution_contract(current["source"], config)
        current_pin, auth_pin = D.identity(B.encode(current)), D.identity(b"owned current authority, never real\n")
        private = C.durable_private_path(evidence)
        reader_receipt = D.archive_read(archive, data_raw, config["Root_DATA"], private)
        restore = {
            "schema": C.DURABLE_SCHEMA + ".private-restore.v1", "status": "COMPLETE_PRIVATE_RESTORE_ONLY",
            "binding": current_pin, "authority": auth_pin, "Root_DATA": config["Root_DATA"],
            "custody": config["custody"], "private_path": str(private), "reader": C.DURABLE_READER,
            "reader_receipt": D.identity((private / "restore-receipt.json").read_bytes()),
            "snapshot_index": config["snapshot_index"], "snapshot_manifest": config["snapshot_manifest"],
            "project_mutated": False, "inherited_replay_acceptance": False, "native_acceptance": False,
        }
        C.write_record(evidence, "durable-private-restore.json", restore)
        phase = complete_phase(G.provider_context(), "durable-private-restore-phase")
        phase["timeout_seconds"] = 330
        C.write_record(evidence, "durable-private-restore-phase.json", phase)
        donor = {name: B.decode(fixture["sources"][path].read_bytes()) if name == "final-binding.json"
                 else D.parse(fixture["sources"][path].read_bytes()) for name, path in C.DURABLE_RECORD_PATHS.items()}
        yield {
            "root": root, "evidence": evidence, "candidate": candidate, "package": package,
            "input": input_dir, "fixture": fixture, "manifest": fixture["manifest"], "index": index,
            "archive": archive, "data": data, "data_raw": data_raw, "providers": providers,
            "config": config, "old": old, "current": current, "binding_pin": current_pin,
            "auth_pin": auth_pin, "private": private, "donor": donor,
            "reader_receipt": reader_receipt, "marker_raw": marker_raw,
        }


def write_current_cases(f):
    evidence = f["evidence"]
    provider = G.provider_context()
    for name in ("compiler-policy-tests-phase.json", "current-full-tests-phase.json",
                 "durable-input-reader-tests-phase.json", "durable-artifact-native-tests-phase.json"):
        C.write_record(evidence, name, complete_phase(provider, name.removesuffix(".json")))
    names = sorted(n for n in dir(OwnedArtifactNativeCases) if n.startswith("test"))
    C.write_record(evidence, "durable-artifact-native-tests.json", {
        "schema": C.DURABLE_SCHEMA + ".owned-tests.v1", "status": "PASS", "expected": 24, "run": 24,
        "failed": 0, "cases": [{"name": name, "status": "PASS"} for name in names],
        "exact_case_domain": True, "network_requests": 0, "original_artifact_requests": 0,
        "native_execution": False, "native_acceptance": False, "owned_fixture_only": True,
    })
    raw = f["fixture"]["sources"]["evidence/durable-progress-tests.json"].read_bytes()
    C.retain(evidence, "durable-progress-tests.json", raw)


class OwnedArtifactNativeCases(unittest.TestCase):
    def test01_distinct_typed_execution_has_no_cache_credit(self):
        with owned_fixture() as f:
            out = C.durable_execution_contract(f["old"]["source"], f["config"])
            self.assertEqual(out["mode"], C.DURABLE_MODE)
            self.assertFalse(out["cache_restore_allowed"])
            self.assertFalse(out["inherited_replay_acceptance"])
            self.assertEqual(out["fresh_official_replays_required"], 7492)
            self.assertEqual(out["literal_audits_required"], 5)

    def test02_other_producer_head_is_refused(self):
        with owned_fixture() as f:
            value = copy.deepcopy(f["config"])
            value["producer"]["head"] = "0" * 40
            with self.assertRaisesRegex(ValueError, "EXACT_FIXED_DURABLE_DONOR"):
                C.durable_donor_contract(value)

    def test03_null_data_does_not_become_native_authority(self):
        with owned_fixture() as f:
            value = copy.deepcopy(f["config"])
            value["Root_DATA"] = None
            with self.assertRaisesRegex(ValueError, "genuine external Root approval"):
                C.durable_donor_contract(value)

    def test04_typed_authority_requires_every_fresh_replay(self):
        with owned_fixture() as f:
            adoption = D.identity(b"owned current source adoption, never real\n")
            config = f["config"]
            auth = {
                "schema": C.DURABLE_AUTHORIZATION_SCHEMA, "status": C.DURABLE_AUTHORIZATION_STATUS,
                "progress_donor": config, "donor_DATA": config["Root_DATA"],
                "artifact_restore_allowed": True, "cache_restore_allowed": False,
                "cache_fallback_allowed": False, "compilation_progress_only": True,
                "fresh_official_replays_required": 7492, "accepted_unchanged_count_required": 0,
                "literal_audits_required": 5, "inherited_replay_acceptance": False,
                "native_acceptance": False, "branch": C.DURABLE_TARGET["ref"],
                "root_source_approval": adoption,
                "artifact_native_input": {
                    "schema": C.DURABLE_SCHEMA + ".input-grant.v1",
                    "status": "ROOT_AUTHORIZED_EXACT_SNAPSHOT_FOR_FRESH_FULL_REPLAY",
                    "Root_DATA": config["Root_DATA"], "snapshot_index": config["snapshot_index"],
                    "snapshot_manifest": config["snapshot_manifest"], "custody": config["custody"],
                    "reader": C.DURABLE_READER, "reader_tests": C.DURABLE_READER_TESTS,
                    "consumer_tests": D.identity(Path(__file__).read_bytes()),
                    "required_cases": {"policy": 40, "current_controller": 20,
                                       "literal_input_reader": 32, "artifact_native": 24},
                    "source_adoption": adoption, "original_provider_pins": config["providers"],
                    "native_acceptance": False,
                },
            }
            C.require_durable_authorized(f["current"], auth)
            auth["fresh_official_replays_required"] = 7491
            with self.assertRaisesRegex(ValueError, "DISTINCT_GENUINE_CURRENT_DURABLE_NATIVE_AUTHORITY"):
                C.require_durable_authorized(f["current"], auth)

    def test05_changed_source_map_is_refused(self):
        with owned_fixture() as f:
            changed = copy.deepcopy(f["current"])
            changed["source"]["registry_sha256"] = "b" * 64
            with self.assertRaisesRegex(ValueError, "WHOLE_DURABLE_SOURCE_CANDIDATE_EQUALITY"):
                C.durable_control_relation(changed, f["old"])

    def test06_unselected_verifier_control_is_refused(self):
        with owned_fixture() as f:
            changed = copy.deepcopy(f["current"])
            changed["control_files"]["report_validation.py"]["sha256"] = "0" * 64
            with self.assertRaisesRegex(ValueError, "EXACT_DURABLE_CONTROL_TRANSITION"):
                C.durable_control_relation(changed, f["old"])

    def test07_weaker_policy_is_refused(self):
        with owned_fixture() as f:
            value = copy.deepcopy(f["config"])
            value["runtime_key"]["compiler_policy"]["compiler_argv_prefix"] = ["-j1"]
            with self.assertRaisesRegex(ValueError, "UNCHANGED_STRONG_COMPILER_POLICY"):
                C.durable_donor_contract(value)

    def test08_mutated_root_data_is_refused(self):
        with owned_fixture() as f:
            path = f["input"] / "Root-DATA.json"
            path.write_bytes(path.read_bytes() + b" ")
            with self.assertRaisesRegex(ValueError, "WHOLE_GENUINE_DURABLE_DATA"):
                C.durable_input_records(f["config"])

    def test09_original_job_head_must_match(self):
        with owned_fixture() as f:
            value = copy.deepcopy(f["providers"])
            value["original-job.json"]["head_sha"] = "0" * 40
            with self.assertRaisesRegex(ValueError, "COMPLETE_ORIGINAL_RUN_JOB_ARTIFACT_PROVIDERS"):
                C.durable_provider_join(f["config"], f["data"], value, f["manifest"], f["donor"])

    def test10_original_success_is_not_relabelled_as_timeout(self):
        with owned_fixture() as f:
            value = copy.deepcopy(f["donor"])
            value["canonical-verification.json"]["status"] = "passed"
            with self.assertRaisesRegex(ValueError, "ORIGINAL_NATIVE_ATTEMPT_REMAINS_NONACCEPTED"):
                C.durable_provider_join(f["config"], f["data"], f["providers"], f["manifest"], value)

    def test11_complete_original_failure_and_controls_join(self):
        with owned_fixture() as f:
            before = encoded(f["donor"]["canonical-verification.json"])
            C.durable_provider_join(f["config"], f["data"], f["providers"], f["manifest"], f["donor"])
            C.durable_control_relation(f["current"], f["old"])
            self.assertEqual(before, encoded(f["donor"]["canonical-verification.json"]))

    def test12_every_private_member_and_mode_is_authenticated(self):
        with owned_fixture() as f:
            census, pins = C.durable_private_inventory(f["private"], f["manifest"])
            self.assertEqual(census, C.build_only(f["manifest"]["cache_census"]))
            self.assertEqual(pins["evidence/final-binding.json"], f["config"]["producer"]["binding"])

    def test13_extra_private_file_is_refused(self):
        with owned_fixture() as f:
            (f["private"] / "extra.txt").write_bytes(b"unlisted")
            with self.assertRaisesRegex(ValueError, "EXACT_COMPLETE_PRIVATE_PATH_DOMAIN"):
                C.durable_private_inventory(f["private"], f["manifest"])

    def test14_changed_build_mode_is_refused(self):
        with owned_fixture() as f:
            (f["private"] / "build-progress/build/bin/owned-helper").chmod(0o644)
            with self.assertRaisesRegex(ValueError, "WHOLE_PRIVATE_BUILD_CENSUS"):
                C.durable_private_inventory(f["private"], f["manifest"])

    def test15_changed_directory_mode_is_refused(self):
        with owned_fixture() as f:
            (f["private"] / "build-progress/build").chmod(0o700)
            with self.assertRaisesRegex(ValueError, "EXACT_PRIVATE_DIRECTORY_MODE"):
                C.durable_private_inventory(f["private"], f["manifest"])

    def test16_inherited_ledger_mutation_is_refused(self):
        with owned_fixture() as f:
            (f["private"] / "preserved/cache" / C.LEDGER).write_bytes(b"not the original ledger")
            with self.assertRaisesRegex(ValueError, "COMPLETE_PRIVATE_PRESERVED_ENTRY"):
                C.durable_private_inventory(f["private"], f["manifest"])

    def test17_install_retains_then_retires_all_original_metadata(self):
        with owned_fixture() as f:
            original = {name: (f["private"] / "preserved/cache" / name).read_bytes()
                        for name in (C.CACHE_MARKER, C.RUNTIME_BINDING, C.LEDGER)}
            C.durable_install_build(f["candidate"], f["private"], f["manifest"])
            result = C.stage_progress(f["candidate"], f["evidence"], f["donor"], f["config"])
            self.assertEqual(result["retired_metadata"], [C.LEDGER, C.RUNTIME_BINDING, C.CACHE_MARKER])
            self.assertEqual(C.cache_census(f["candidate"] / "lean/.lake", False),
                             C.build_only(f["manifest"]["cache_census"]))
            for name, raw in original.items():
                retained = "progress-restored-cache-marker.json" if name == C.CACHE_MARKER else "progress-restored-" + name
                self.assertEqual((f["evidence"] / retained).read_bytes(), raw)
                self.assertEqual((f["private"] / "preserved/cache" / name).read_bytes(), raw)
            self.assertFalse(result["inherited_replay_acceptance"])

    def test18_existing_project_cache_is_never_replaced(self):
        with owned_fixture() as f:
            cache = f["candidate"] / "lean/.lake"
            cache.mkdir()
            (cache / "unrelated").write_bytes(b"keep")
            with self.assertRaisesRegex(ValueError, "empty project cache"):
                C.durable_install_build(f["candidate"], f["private"], f["manifest"])
            self.assertEqual((cache / "unrelated").read_bytes(), b"keep")
            self.assertTrue((f["private"] / "build-progress/build").is_dir())

    def test19_custody_exact_parent_and_local_only_commands(self):
        with owned_fixture() as f:
            checkout = f["root"] / "custody"
            (checkout / "snapshot").mkdir(parents=True)
            import subprocess
            answers = [f["config"]["custody"]["commit"], f["config"]["custody"]["tree"], "0" * 40]
            calls = []
            def run(argv, **kwargs):
                calls.append(argv)
                return subprocess.CompletedProcess(argv, 0, (answers.pop(0) + "\n").encode(), b"")
            with mock.patch("subprocess.run", side_effect=run):
                with self.assertRaisesRegex(ValueError, "EXACT_LOCAL_CUSTODY_COMMIT_TREE_PARENTS"):
                    C.durable_custody_checkout(checkout, f["config"])
            self.assertEqual(len(calls), 3)
            self.assertTrue(all("fetch" not in call and "push" not in call for call in calls))
            self.assertEqual(calls[0][-3:], ["rev-parse", "--verify", "HEAD"])

    def test20_missing_current_case_receipt_refuses_installation(self):
        with owned_fixture() as f:
            with self.assertRaises(FileNotFoundError):
                C.durable_cache_check(f["candidate"], f["evidence"], f["current"], {},
                                      f["binding_pin"], f["auth_pin"], D.identity(b"literal audits"))
            self.assertFalse((f["candidate"] / "lean/.lake").exists())

    def test21_complete_private_to_fresh_runtime_preflight(self):
        with owned_fixture() as f:
            write_current_cases(f)
            result = C.durable_cache_check(
                f["candidate"], f["evidence"], f["current"], {}, f["binding_pin"], f["auth_pin"],
                D.identity(b"owned literal audits before\n"))
            before = C.runtime_preflight(f["candidate"], f["evidence"], f["current"],
                                         f["binding_pin"], f["auth_pin"],
                                         f["current"]["runtime_contract"]["compiler_policy"])
            self.assertEqual(before["status"], C.RUNTIME_STATUS)
            self.assertFalse(before["inherited_replay_acceptance"])
            self.assertFalse(before["native_acceptance"])
            self.assertEqual(result["compilation_progress"]["donor"], f["config"])
            for name, item in f["config"]["files"].items():
                self.assertEqual(D.identity((f["evidence"] / "durable-original-records" / name).read_bytes()),
                                 item["identity"])

    def test22_expired_preparation_cannot_start_native(self):
        with owned_fixture() as f:
            value = {"schema_version": 1, "status": "initialized-before-checkout",
                     "native_verification": "not-run", "main_updated": False,
                     "recorded_at": (datetime.datetime.now(datetime.timezone.utc) -
                                     datetime.timedelta(seconds=1201)).isoformat()}
            for name in ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
                         "GITHUB_JOB", "P196_CANDIDATE_COMMIT", "P196_CANDIDATE_TREE", "P196_FINAL_BINDING_SHA256"):
                value[name] = os.environ[name]
            C.write_record(f["evidence"], "job-started.json", value)
            with self.assertRaisesRegex(ValueError, "DURABLE_NATIVE_START_WITHIN_RESERVED_PREPARATION"):
                C.require_durable_job_budget(f["evidence"])

    def test23_complete_binding_inverse_and_current_mode(self):
        with owned_fixture() as f:
            raw = C.derive_durable_binding(original_fixture(), G.control_identity(), f["config"])
            value = B.decode(raw)
            self.assertEqual(value["compiler_policy_execution"]["mode"], C.DURABLE_MODE)
            self.assertEqual(value["source"], f["old"]["source"])
            value["control_files"] = f["old"]["control_files"]
            value["compiler_policy_execution"] = f["old"]["compiler_policy_execution"]
            self.assertEqual(B.encode(value), original_fixture())

    def test24_fabricated_cache_hit_is_refused_before_input(self):
        with owned_fixture() as f:
            with mock.patch.dict(os.environ, {"P196_RESTORED_CACHE_HIT": "true",
                                             "P196_RESTORED_CACHE_KEY": "owned-fabricated-hit"}):
                with self.assertRaisesRegex(ValueError, "NO_FABRICATED_PROVIDER_CACHE_HIT"):
                    C.durable_cache_check(f["candidate"], f["evidence"], f["current"], {},
                                          f["binding_pin"], f["auth_pin"], D.identity(b"owned audits"))
            self.assertFalse((f["candidate"] / "lean/.lake").exists())


class RecordingResult(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.records = []
    def addSuccess(self, test):
        super().addSuccess(test)
        self.records.append({"name": test._testMethodName, "status": "PASS"})
    def addFailure(self, test, error):
        super().addFailure(test, error)
        self.records.append({"name": test._testMethodName, "status": "FAIL"})
    def addError(self, test, error):
        super().addError(test, error)
        self.records.append({"name": test._testMethodName, "status": "ERROR"})
    def addSkip(self, test, reason):
        super().addSkip(test, reason)
        self.records.append({"name": test._testMethodName, "status": "SKIP"})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    expected = sorted(name for name in dir(OwnedArtifactNativeCases) if name.startswith("test"))
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(OwnedArtifactNativeCases)
    result = unittest.TextTestRunner(verbosity=2, resultclass=RecordingResult).run(suite)
    names = sorted(x["name"] for x in result.records)
    passed = result.wasSuccessful() and not result.skipped and names == expected and len(expected) == 24
    record = {
        "schema": C.DURABLE_SCHEMA + ".owned-tests.v1", "status": "PASS" if passed else "FAIL",
        "expected": 24, "run": result.testsRun, "failed": len(result.failures) + len(result.errors) + len(result.skipped),
        "cases": result.records, "exact_case_domain": names == expected,
        "network_requests": 0, "original_artifact_requests": 0, "native_execution": False, "native_acceptance": False,
    }
    args.evidence.mkdir(parents=True, exist_ok=True)
    C.write_record(args.evidence, "durable-artifact-native-tests.json", record)
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
