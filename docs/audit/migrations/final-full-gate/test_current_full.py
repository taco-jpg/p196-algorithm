#!/usr/bin/env python3
"""Owned current FULL representation/admission cases; no proof or network calls."""
from __future__ import annotations
import copy
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
PACKAGE = Path(__file__).resolve().parent
sys.path.insert(0, str(PACKAGE))
import binding_codec as codec
import compiler_policy_transition as guard
import prepare_runtime as runtime
import final_full_gate as gate
EXPECTED_TESTS = 20
_OWNED_BASH_RUN = subprocess.run


def owned_identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def owned_authorization_fixture():
    """Entirely synthetic DATA; it is never a genuine execution decision."""
    pin = {"bytes": 1, "sha256": "a" * 64, "git_blob": "b" * 40}
    bound = {"candidate_commit": "1" * 40, "candidate_tree": "2" * 40,
             "source": {"counts": {"active_modules": 2}, "fixture_only": True},
             "runtime_contract": {"compiler_policy": runtime.compiler_policy()}}
    bound["compiler_policy_execution"] = guard.execution_contract(bound["source"])
    now = datetime.datetime.now(datetime.timezone.utc)
    auth = {
        "schema": "p196.full-fresh.main-execution-authorization.v1",
        "status": "ROOT_AUTHORIZED_SINGLE_FRESH_POLICY_FULL_ATTEMPT",
        "executor": "879", "repository": guard.REPOSITORY, "mode": guard.MODE, "binding": pin,
        "candidate": {"commit": bound["candidate_commit"], "tree": bound["candidate_tree"]},
        "source_state_sha256": guard.fingerprint(bound["source"]),
        "expected_counts": bound["source"]["counts"],
        "compiler_policy": bound["runtime_contract"]["compiler_policy"],
        "single_run": True, "attempt": 1, "native_acceptance": False,
        "cache_restore_allowed": False, "prior_probe_success_required": False,
        "branch": "refs/heads/main", "workflow_path": guard.WORKFLOW_PATH,
        "root_source_approval": pin, "root_input_approval": pin, "ownership_receipt": pin,
        "ownership": {name: {"task_id": "owned-synthetic-" + name, "fence": 1, "owner": "879"}
                      for name in ("assembly", "transport", "organization")},
        "controller": {"commit": "4" * 40, "tree": "5" * 40},
        "main_before": {"commit": "6" * 40, "tree": "7" * 40},
        "provider": {"actor": "synthetic", "actor_id": "101", "repository_id": "102", "owner_id": "103"},
        "not_before_utc": (now - datetime.timedelta(minutes=1)).isoformat(),
        "execution_expires_at_utc": (now + datetime.timedelta(minutes=5)).isoformat(),
        "lease_receipts_are_separate": True,
    }
    env = {
        "GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": guard.REPOSITORY,
        "GITHUB_REF": "refs/heads/main", "GITHUB_EVENT_NAME": "push",
        "GITHUB_RUN_ATTEMPT": "1", "GITHUB_RUN_ID": "123", "GITHUB_SHA": "3" * 40,
        "P196_CANDIDATE_COMMIT": bound["candidate_commit"], "P196_CANDIDATE_TREE": bound["candidate_tree"],
        "P196_CONTROL_COMMIT": "4" * 40, "P196_CONTROL_TREE": "5" * 40,
        "P196_MAIN_BEFORE_COMMIT": "6" * 40, "P196_MAIN_BEFORE_TREE": "7" * 40,
        "GITHUB_ACTOR": "synthetic", "GITHUB_ACTOR_ID": "101",
        "GITHUB_REPOSITORY_ID": "102", "GITHUB_REPOSITORY_OWNER_ID": "103",
        "GITHUB_WORKFLOW_REF": guard.REPOSITORY + "/" + guard.WORKFLOW_PATH + "@refs/heads/main",
        "GITHUB_WORKFLOW_SHA": "3" * 40, "GITHUB_EVENT_PATH": "/synthetic/push.json",
    }
    event = {"before": "6" * 40, "after": "3" * 40, "ref": "refs/heads/main",
             "created": False, "deleted": False, "forced": False,
             "repository": {"full_name": guard.REPOSITORY, "id": 102, "owner": {"id": 103}},
             "sender": {"id": 101}}
    return bound, pin, auth, env, event


def owned_binding():
    names = ("lean/P196/Synthetic/A.lean", "lean/P196/Synthetic/B.lean",
             "lean/registry.d/Owned.json", "archive/owned-\u00e9-\U0001f642.txt")
    tracked = {}
    for name in names:
        body = ("Owned fixture: " + name + "\n").encode("utf-8")
        pin = owned_identity(body)
        tracked[name] = {"mode": "100644", "blob": pin["git_blob"],
                         "bytes": pin["bytes"], "sha256": pin["sha256"]}
    native = {name: dict(value) for name, value in tracked.items() if name.startswith("lean/")}
    mathematical = {name: value["blob"] for name, value in native.items()}
    modules = {name[5:-5].replace("/", "."): value["sha256"] for name, value in native.items()
               if name.startswith("lean/P196/") and name.endswith(".lean")}
    source = {"tracked_inventory": tracked, "tracked_fingerprint_sha256": guard.fingerprint(tracked),
              "native_inputs": native, "native_fingerprint_sha256": guard.fingerprint(native),
              "mathematical_inputs": mathematical, "mathematical_fingerprint_sha256": guard.fingerprint(mathematical),
              "source_modules_sha256": modules, "registry_sha256": "a" * 64,
              "toolchain": guard.TOOLCHAIN,
              "counts": {"tracked_files": 4, "native_inputs": 3, "mathematical_inputs": 3,
                         "registry_fragments": 1, "active_modules": 2,
                         "registered_projects": 1, "registered_endpoints": 2}}
    return {"schema_version": 1, "candidate_commit": "1" * 40, "candidate_tree": "2" * 40,
            "source": source, "fixture_only": True, "main_updated": False}


def current_native_fixture():
    """Exact held native DATA with synthetic outer candidate/registry placeholders."""
    domain = guard.parse((PACKAGE / "native_domain.json").read_bytes())
    native = copy.deepcopy(domain["native_inputs"])
    side = {".gitattributes", "tools/verify.py", "tools/lean_source.py", "tools/registry_fragments.py"}
    mathematical = {name: value["blob"] for name, value in native.items() if name not in side}
    modules = {name[5:-5].replace("/", "."): value["sha256"] for name, value in native.items()
               if name.startswith("lean/P196/") and name.endswith(".lean")}
    source = {
        "tracked_inventory": copy.deepcopy(native), "tracked_fingerprint_sha256": guard.fingerprint(native),
        "native_inputs": native, "native_fingerprint_sha256": guard.fingerprint(native),
        "mathematical_inputs": mathematical, "mathematical_fingerprint_sha256": guard.fingerprint(mathematical),
        "source_modules_sha256": modules, "registry_sha256": "a" * 64, "toolchain": domain["toolchain"],
        "counts": {"tracked_files": len(native), **domain["expected_native_counts"]},
    }
    binding = {"schema_version": 1, "purpose": "Owned source-shaped DATA only; not an actual candidate",
               "candidate_commit": "1" * 40, "candidate_tree": "2" * 40,
               "source": source, "control_files": gate.control_identity(), "cache_epoch": guard.CACHE_EPOCH,
               "runtime_contract": {"toolchain": guard.TOOLCHAIN, "lean_commit": guard.LEAN_COMMIT,
                                    "checker_commit": guard.CHECKER_COMMIT, "wall_seconds_per_file": 1200,
                                    "cpu_seconds_per_file": 1200, "virtual_memory_kib": 8388608,
                                    "stack_kib": 65536, "compiler_policy": runtime.compiler_policy()},
               "compiler_policy_execution": guard.execution_contract(source),
               "native_command": ["<observed-python-executable>", "-B", "tools/verify.py",
                                  "--report-json", "<outside-evidence>/final-verification.json"],
               "main_updated": False}
    return binding


def strong_owned_fixture(mutation=None):
    """Source-shaped owned records only; no actual donor DATA or native command."""
    import compilation_progress as progress
    original = current_native_fixture()
    controls = copy.deepcopy(original["control_files"])
    for name in progress.STRONG_CHANGED_CONTROLS:
        original["control_files"][name] = {"bytes": controls[name]["bytes"] + 1, "sha256": "a" * 64}
    original_raw = codec.encode(original)
    target = copy.deepcopy(progress.STRONG_TARGET)
    target["candidate"] = {"commit": original["candidate_commit"], "tree": original["candidate_tree"]}
    target["binding"] = owned_identity(original_raw)
    target["job_id"] = "777"
    target["controller_commit"] = "f" * 40
    runtime_key = {
        "toolchain": guard.TOOLCHAIN, "lean_commit": guard.LEAN_COMMIT,
        "checker_commit": guard.CHECKER_COMMIT, "lean_version": "owned synthetic version",
        "lean_native": {"bytes": 11, "sha256": "1" * 64},
        "checker_native": {"bytes": 22, "sha256": "2" * 64},
        "lean_shared_library": {"bytes": 33, "sha256": "3" * 64},
        "historical_shared_library_equality": None, "compiler_policy": runtime.compiler_policy(),
    }
    config = {
        "schema": "p196.same-strong-policy-full-progress.donor.v1",
        "status": "COMPLETE_DONOR_DATA_BOUND_NO_NATIVE_CREDIT",
        **target, "job_id": "777", "controller_commit": "f" * 40,
        "cache_availability": None, "completed_build_count": None,
        "marker": {"bytes": 1, "sha256": "4" * 64},
        "runtime_key": runtime_key, "source_counts": copy.deepcopy(original["source"]["counts"]),
        "original_DATA": None, "files": {}, "original_member_count": 53,
        "control_transition": {name: {"before": original["control_files"][name],
                                      "after": controls[name]}
                               for name in progress.STRONG_CHANGED_CONTROLS},
        "inherited_replay_acceptance": False, "native_acceptance": False,
    }
    provider = {
        "GITHUB_SHA": config["controller_commit"], "GITHUB_RUN_ID": config["run_id"],
        "GITHUB_RUN_ATTEMPT": "1", "GITHUB_REPOSITORY": guard.REPOSITORY, "GITHUB_JOB": "native",
        "P196_CANDIDATE_COMMIT": original["candidate_commit"],
        "P196_CANDIDATE_TREE": original["candidate_tree"],
    }
    prepared = {"status": "tools-prepared", "compiler_policy": runtime_key["compiler_policy"],
                "replay_cache": {"action": "fresh-ledger-required", "previous_binding_matches": False},
                "compiler_policy_transition": {"status": "AUTHORIZED_FRESH_COMPILER_POLICY_RUNTIME_SETUP",
                                                "inherited_replay_acceptance": False}}
    values = {
        "runtime-preparation.json": prepared,
        "source-before.json": {
            "status": "ready-for-full-verification",
            "source": {k: v for k, v in original["source"].items()
                       if k not in ("tracked_inventory", "native_inputs",
                                    "mathematical_inputs", "source_modules_sha256")},
            "runtime": runtime_key,
            "runtime_receipt": {k: owned_identity(codec.encoded(prepared))[k] for k in ("bytes", "sha256")},
            "provider_context": provider,
        },
        "canonical-verification.json": {"run": provider, "status": "timed-out", "returncode": -9,
            "runner_exit_code": 124, "timeout_seconds": 18480, "interruption_signal": None},
        "cache-save-phase.json": {"run": provider, "status": "passed", "returncode": 0,
            "runner_exit_code": 0, "interruption_signal": None},
        "final-verification.json": {"status": "incomplete", "mode": "full",
            "source_commit": original["candidate_commit"],
            "source_modules_sha256": original["source"]["source_modules_sha256"],
            "phases": {"rules": {"status": "passed"}}},
        "cache-save-guard.json": {"status": "source-bound-progress-preserved",
            "marker": config["marker"], "native_acceptance": "not-asserted"},
        "cache-source-check.json": {"action": "fresh-empty-project-cache", "previous_marker": None,
            "policy_binding": target["binding"], "compiler_policy": runtime_key["compiler_policy"],
            "native_verification": "not-run"},
        "job-outcomes.json": {"steps": {"cache_save": {"outcome": "success"},
                                        "canonical_gate": {"outcome": "failure"}}},
        "original-run.json": {"id": int(target["run_id"]), "run_attempt": 1,
            "head_sha": config["controller_commit"], "status": "completed", "conclusion": "failure"},
        "original-job.json": {"id": 777, "run_id": int(target["run_id"]),
            "head_sha": config["controller_commit"], "status": "completed", "conclusion": "failure"},
        "original-artifact.json": {"id": 18285218319,
            "name": "final-integrated-migration-52808440909-1"},
    }
    if mutation == "false-report-success":
        values["final-verification.json"]["status"] = "passed"
    elif mutation == "wrong-timeout":
        values["canonical-verification.json"]["runner_exit_code"] = 0
    elif mutation == "wrong-provider":
        values["original-job.json"]["head_sha"] = "0" * 40
    raw = {name: codec.encoded(value) for name, value in values.items()}
    members = [{"path": path, "directory": False, "declared_bytes": len(raw[name]),
                "identity": owned_identity(raw[name]), "complete_CRC_checked": True}
               for name, path in progress.STRONG_REPORT_PATHS.items()]
    members += [{"path": "owned-unused-%02d.txt" % i, "directory": False, "declared_bytes": 0,
                 "identity": owned_identity(b""), "complete_CRC_checked": True}
                for i in range(53 - len(members))]
    if mutation == "bad-member-CRC":
        members[0]["complete_CRC_checked"] = False
    values["member-inventory.json"] = {
        "schema": "p196-original-full-complete-member-inventory-v1",
        "target": {"run_id": int(config["run_id"]), "job_id": int(config["job_id"]),
            "attempt": 1, "head": config["controller_commit"],
            "workflow_path": ".github/workflows/verify-final-integrated-migration.yml",
            "artifact_id": progress.STRONG_ARTIFACT["id"],
            "artifact_name": progress.STRONG_ARTIFACT["name"],
            "archive": progress.STRONG_ARTIFACT["archive"], "file_count": 53,
            "expected_reports": list(progress.STRONG_REPORT_PATHS.values())},
        "archive": {**progress.STRONG_ARTIFACT["archive"], "git_blob": "b" * 40},
        "file_count": 53, "members": members, "all_members_crc_checked": True,
        "members_executed": False, "cache_restored": False, "native_acceptance": False,
    }
    raw["member-inventory.json"] = codec.encoded(values["member-inventory.json"])
    raw["final-binding.json"] = original_raw
    values["final-binding.json"] = original
    config["files"] = {name: {"identity": owned_identity(body),
                               "original_member": progress.STRONG_REPORT_PATHS.get(name)}
                       for name, body in raw.items()}
    data = {"schema": "p196.Root-strong-full-progress-DATA.v1",
            "status": "ACCEPTED_COMPLETE_STRONG_POLICY_TIMEOUT_DONOR_DATA",
            "donor": copy.deepcopy({k: v for k, v in config.items() if k != "original_DATA"}),
            "complete_original_archive_and_members": True, "native_acceptance": False}
    if mutation == "false-DATA-success":
        data["native_acceptance"] = True
    raw["Root-DATA.json"] = codec.encoded(data)
    config["original_DATA"] = owned_identity(raw["Root-DATA.json"])
    current = copy.deepcopy(original)
    current["control_files"] = controls
    with mock.patch.object(progress, "STRONG_TARGET", target):
        current["compiler_policy_execution"] = progress.strong_execution_contract(current["source"], config)
    return {"target": target, "config": config, "original": original, "current": current,
            "original_raw": original_raw, "raw": raw, "values": values}

class CurrentFullCases(unittest.TestCase):
    def test_01_complete_codec_roundtrip_owned_and_current_native_data(self):
        for binding in (owned_binding(), current_native_fixture()):
            raw = codec.encode(binding)
            self.assertLessEqual(len(raw), 16 * 1024 * 1024)
            self.assertEqual(codec.decode(raw), binding)
            self.assertEqual(codec.encode(codec.decode(raw)), raw)
            wire = codec.parse(raw)
            self.assertEqual(wire["expanded_identity"], owned_identity(codec.encoded(binding)))
            self.assertEqual(len(wire["tracked_rows"]), len(binding["source"]["tracked_inventory"]))
        self.assertEqual(current_native_fixture()["source"]["counts"]["active_modules"], 7492)

    def test_02_duplicate_nonfinite_and_noncanonical_json_reject(self):
        raw = codec.encode(owned_binding())
        duplicate = raw.replace(b'{"binding_metadata":', b'{"schema":"duplicate","binding_metadata":', 1)
        for bad in (duplicate, raw.replace(b'"schema_version":1', b'"schema_version":NaN', 1),
                    b" " + raw, raw + b" ", raw[:-1], raw.replace(b'":', b'": ', 1)):
            with self.subTest(raw_bytes=len(bad)), self.assertRaises((ValueError, TypeError)):
                codec.decode(bad)

    def test_03_unsafe_paths_rows_and_duplicate_indices_reject(self):
        wire = codec.parse(codec.encode(owned_binding()))
        for kind in ("directory-parent", "absolute", "leaf-slash", "empty-leaf",
                     "duplicate-path", "duplicate-native", "math-outside-native", "module-outside-math"):
            bad = copy.deepcopy(wire)
            if kind == "directory-parent": bad["directories"][0] = "../owned"
            elif kind == "absolute": bad["directories"][0] = "/owned"
            elif kind == "leaf-slash": bad["tracked_rows"][0][1] = "a/b"
            elif kind == "empty-leaf": bad["tracked_rows"][0][1] = ""
            elif kind == "duplicate-path": bad["tracked_rows"][1] = copy.deepcopy(bad["tracked_rows"][0])
            elif kind == "duplicate-native": bad["native_indices"].append(bad["native_indices"][0])
            elif kind == "math-outside-native": bad["native_indices"] = bad["native_indices"][1:]
            else: bad["module_indices"] = [0]
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                codec.decode(codec.encoded(bad))

    def test_04_complete_tuple_modes_hashes_and_identity_reject(self):
        wire = codec.parse(codec.encode(owned_binding()))
        for field, value in ((2, "100600"), (3, "not-a-blob"), (4, -1), (4, True),
                             (5, "0" * 63), (5, "f" * 64)):
            bad = copy.deepcopy(wire)
            bad["tracked_rows"][0][field] = value
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                codec.decode(codec.encoded(bad))
        for key in ("bytes", "sha256", "git_blob"):
            bad = copy.deepcopy(wire)
            bad["expanded_identity"][key] = 1 if key == "bytes" else "0" * len(bad["expanded_identity"][key])
            with self.subTest(identity=key), self.assertRaises(ValueError):
                codec.decode(codec.encoded(bad))

    def test_05_sorted_complete_domains_and_metadata_are_required(self):
        wire = codec.parse(codec.encode(owned_binding()))
        for kind in ("extra", "missing", "unused-dir", "reverse-rows", "reverse-native",
                     "reverse-module", "source-metadata-map", "binding-metadata-source"):
            bad = copy.deepcopy(wire)
            if kind == "extra": bad["extra"] = 1
            elif kind == "missing": bad.pop("mathematical_indices")
            elif kind == "unused-dir": bad["directories"].append("zz-unused")
            elif kind == "reverse-rows": bad["tracked_rows"].reverse()
            elif kind == "reverse-native": bad["native_indices"].reverse()
            elif kind == "reverse-module": bad["module_indices"].reverse()
            elif kind == "source-metadata-map": bad["source_metadata"]["tracked_inventory"] = {}
            else: bad["binding_metadata"]["source"] = {}
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                codec.decode(codec.encoded(bad))

    def test_06_wire_expanded_file_and_index_bounds_are_real(self):
        binding = owned_binding()
        raw = codec.encode(binding)
        for constant, maximum in (("MAX_WIRE", len(raw) - 1),
                                  ("MAX_EXPANDED", len(codec.encoded(binding)) - 1),
                                  ("MAX_FILES", 3), ("MAX_NATIVE", 2), ("MAX_MODULES", 1),
                                  ("MAX_FILE_BYTES", 1)):
            with self.subTest(constant=constant), mock.patch.object(codec, constant, maximum):
                with self.assertRaises(ValueError):
                    codec.encode(binding)
                with self.assertRaises(ValueError):
                    codec.decode(raw)
        wire = codec.parse(raw)
        for field in ("native_indices", "mathematical_indices", "module_indices"):
            bad = copy.deepcopy(wire)
            bad[field][0] = True
            with self.subTest(field=field), self.assertRaises(ValueError):
                codec.decode(codec.encoded(bad))

        # Capacity-only successor. These are owned source tuples, never final-candidate DATA.
        self.assertEqual(codec.MAX_FILES, 131072)
        self.assertEqual(codec.MAX_WIRE, 16 * 1024 * 1024)
        self.assertEqual(codec.MAX_EXPANDED, 64 * 1024 * 1024)
        capacity = owned_binding()
        tracked = capacity["source"]["tracked_inventory"]
        empty = {"mode": "100644", "blob": hashlib.sha1(b"blob 0\0").hexdigest(),
                 "bytes": 0, "sha256": hashlib.sha256(b"").hexdigest()}
        for index in range(65537 - len(tracked)):
            tracked["archive/owned-capacity/f%05d" % index] = dict(empty)
        capacity["source"]["counts"]["tracked_files"] = len(tracked)
        capacity["source"]["tracked_fingerprint_sha256"] = guard.fingerprint(tracked)
        self.assertEqual(len(tracked), 65537)
        capacity_wire = codec.encode(capacity)
        self.assertLessEqual(len(capacity_wire), codec.MAX_WIRE)
        self.assertEqual(codec.decode(capacity_wire), capacity)
        # Exercise exact row/directory domains without weakening actual wire or expansion limits.
        for field, code in (("directories", "CODEC_DIRECTORY_DOMAIN"),
                            ("tracked_rows", "CODEC_TRACKED_ROW_DOMAIN")):
            over = copy.deepcopy(wire)
            over[field] = [over[field][0]] * 131073
            with self.subTest(over_domain=field), mock.patch.object(codec, "parse", return_value=over):
                with self.assertRaisesRegex(ValueError, code):
                    codec.decode(raw)

    def test_07_current_native_inputs_and_all_7492_identities_are_exact(self):
        binding = current_native_fixture()
        source = guard.source_contract(binding)
        self.assertEqual(guard.require_current_native(source), source)
        for kind in ("input", "module", "native-count", "endpoint-count", "native-fingerprint", "toolchain"):
            bad = copy.deepcopy(source)
            if kind == "input":
                name = next(iter(bad["native_inputs"]))
                bad["native_inputs"][name]["sha256"] = "f" * 64
            elif kind == "module":
                name = next(iter(bad["source_modules_sha256"]))
                bad["source_modules_sha256"][name] = "f" * 64
            elif kind == "native-count": bad["counts"]["native_inputs"] -= 1
            elif kind == "endpoint-count": bad["counts"]["registered_endpoints"] -= 1
            elif kind == "native-fingerprint": bad["native_fingerprint_sha256"] = "f" * 64
            else: bad["toolchain"] = "unapproved"
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                guard.require_current_native(bad)

    def test_08_complete_controls_are_authenticated_before_codec_execution(self):
        binding = current_native_fixture()
        with tempfile.TemporaryDirectory(prefix="p196-owned-full-binding-") as directory:
            path = Path(directory) / "binding.json"
            raw = codec.encode(binding)
            path.write_bytes(raw)
            with mock.patch.dict(os.environ, {"P196_FINAL_BINDING_SHA256": hashlib.sha256(raw).hexdigest(),
                                             "P196_COMPILER_EXECUTION_MODE": guard.MODE}):
                observed, pin = guard.load_bound_input(path)
            self.assertEqual(observed, binding)
            self.assertEqual(pin, owned_identity(raw))
            for kind in ("codec-sha", "control-missing", "control-extra"):
                bad = copy.deepcopy(binding)
                if kind == "codec-sha": bad["control_files"]["binding_codec.py"]["sha256"] = "0" * 64
                elif kind == "control-missing": bad["control_files"].pop("native_domain.json")
                else: bad["control_files"]["unapproved.py"] = {"bytes": 1, "sha256": "f" * 64}
                wire = codec.encode(bad)
                path.write_bytes(wire)
                with self.subTest(kind=kind), \
                     mock.patch.dict(os.environ, {"P196_FINAL_BINDING_SHA256": hashlib.sha256(wire).hexdigest()}), \
                     mock.patch.object(codec, "decode", side_effect=AssertionError("Unverified codec executed")), \
                     self.assertRaises(ValueError):
                    guard.load_bound_input(path)

    def test_09_fixed_policy_rejects_competing_options_without_native_exec(self):
        script = (b"set -euo pipefail\n" + runtime.compiler_argument_guard_bytes()
                  + runtime.compiler_fixed_policy_guard_bytes() + b'printf "%s\\0" "$@"\n')
        self.assertNotIn(b"exec ", script)
        accepted = (["--version"], ["-s65536"], ["-s", "65536"], ["--tstack=65536"],
                    ["--tstack", "65536"], ["-qDsafety=true", "file.lean"],
                    ["-DElab.async=false", "-DwarningAsError=true"],
                    ["-D", "Elab.async=false"], ["-qDwarningAsError=true"],
                    ["-o", "-s123"], ["--root", "-DElab.async=true"],
                    ["--", "-s1", "-DElab.async=true", "--threads=8"])
        rejected = (["-s1"], ["-s", "1"], ["--tstack=1"], ["--tstack", "1"],
                    ["-qs1"], ["-DElab.async=true"], ["-D", "Elab.async=true"],
                    ["-DwarningAsError=false"], ["-qDwarningAsError=false"],
                    ["-DwarningAsError"], ["-s"], ["-D"], ["-j1"], ["--th=1"])
        with tempfile.TemporaryDirectory(prefix="p196-owned-fixed-options-") as directory:
            for expected, cases in ((0, accepted), (64, rejected)):
                for argv in cases:
                    with self.subTest(argv=argv):
                        result = _OWNED_BASH_RUN(
                            ["/bin/bash", "--noprofile", "--norc", "-c", script.decode("ascii"),
                             "p196-owned-guard-only", *argv],
                            cwd=directory, env={"PATH": "/usr/bin:/bin", "LANG": "C", "LC_ALL": "C"},
                            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=2, check=False)
                        self.assertEqual(result.returncode, expected)
                        self.assertLessEqual(len(result.stdout) + len(result.stderr), 8192)
                        if expected == 0:
                            self.assertEqual(result.stdout, b"".join(item.encode("ascii") + b"\0" for item in argv))
                            self.assertEqual(result.stderr, b"")
                        else:
                            self.assertEqual(result.stdout, b"")
                            self.assertTrue(result.stderr)

    def test_10_fresh_mode_refuses_all_inherited_acceptance(self):
        source = current_native_fixture()["source"]
        execution = guard.execution_contract(source)
        self.assertEqual(execution["fresh_official_replays_required"], 7492)
        self.assertEqual(execution["accepted_unchanged_count_required"], 0)
        self.assertFalse(execution["cache_restore_allowed"])
        self.assertFalse(execution["cache_fallback_allowed"])
        self.assertFalse(execution["inherited_replay_acceptance"])
        for mode in (None, guard.PROGRESS_MODE, "resume", "fresh-with-fallback"):
            with self.subTest(mode=mode), self.assertRaises(ValueError):
                guard.execution_contract(source, mode)
        with tempfile.TemporaryDirectory(prefix="p196-owned-fresh-cache-") as directory:
            root = Path(directory)
            guard.require_empty_cache(root)
            cache = root / "lean/.lake"
            cache.mkdir(parents=True)
            marker = cache / "p196-final-source-cache.json"
            marker.write_bytes(b"owned old marker\n")
            with self.assertRaises(ValueError):
                guard.require_empty_cache(root)
            self.assertEqual(marker.read_bytes(), b"owned old marker\n")

    def test_11_archive_only_equivalence_does_not_weaken_whole_tree_guard(self):
        binding = current_native_fixture()
        with mock.patch.object(gate, "source_state", return_value=binding["source"]):
            gate.assert_source(Path("/synthetic/repository"), binding)
        changed = copy.deepcopy(binding["source"])
        body = b"owned new archival body\n"
        pin = owned_identity(body)
        changed["tracked_inventory"]["research/owned/new.txt"] = {
            "mode": "100644", "blob": pin["git_blob"], "bytes": pin["bytes"], "sha256": pin["sha256"]}
        changed["tracked_fingerprint_sha256"] = guard.fingerprint(changed["tracked_inventory"])
        changed["counts"]["tracked_files"] += 1
        self.assertEqual(guard.require_current_native(changed), changed)
        with mock.patch.object(gate, "source_state", return_value=changed), self.assertRaises(ValueError):
            gate.assert_source(Path("/synthetic/repository"), binding)
        self.assertEqual(binding["source"]["counts"]["tracked_files"], 8185)

    def test_12_concrete_renderer_requires_full_current_binding_and_run_fit(self):
        bound, _pin, auth, _env, _event = owned_authorization_fixture()
        with tempfile.TemporaryDirectory(prefix="p196-owned-main-render-") as directory:
            root = Path(directory)
            path = root / "binding.json"
            path.write_bytes(codec.encode(owned_binding()))
            auth["binding"] = owned_identity(path.read_bytes())
            (root / "workflow.yml.in").write_bytes((PACKAGE / "workflow.yml.in").read_bytes())
            for mutation in (None, "source-approval", "input-approval", "before", "controller", "branch"):
                selected = copy.deepcopy(auth)
                if mutation == "source-approval": selected["root_source_approval"] = None
                elif mutation == "input-approval": selected["root_input_approval"] = None
                elif mutation == "before": selected["main_before"] = {}
                elif mutation == "controller": selected["controller"]["tree"] = "0" * 40
                elif mutation == "branch": selected["branch"] = "refs/heads/obsolete"
                (root / "compiler-policy-authorization.json").write_bytes(codec.encoded(selected))
                output = root / ("owned-" + str(mutation) + ".yml")
                with self.subTest(mutation=mutation), mock.patch.object(gate, "PACKAGE", root), \
                     mock.patch.object(gate, "load_binding", return_value=bound):
                    if mutation is None:
                        result = gate.render(path, output, "main", "4" * 40, "5" * 40)
                        rendered = output.read_text()
                        self.assertEqual(result["activation"], "not-performed")
                        self.assertIn("branches: [main]", rendered)
                        self.assertIn("P196_COMPILER_EXECUTION_MODE: fresh-project-cache", rendered)
                        self.assertIn("P196_MAIN_BEFORE_COMMIT: " + "6" * 40, rendered)
                        self.assertNotIn("actions/cache/restore", rendered)
                        self.assertNotIn("@@", rendered)
                    else:
                        with self.assertRaises(ValueError):
                            gate.render(path, output, "main", "4" * 40, "5" * 40)


    def test_13_strong_contract_needs_exact_complete_current_donor_DATA(self):
        import compilation_progress as progress
        f = strong_owned_fixture()
        with mock.patch.object(progress, "STRONG_TARGET", f["target"]):
            contract = guard.execution_contract(f["current"]["source"], guard.STRONG_PROGRESS_MODE, f["config"])
            self.assertEqual(contract["fresh_official_replays_required"], 7492)
            self.assertEqual(contract["accepted_unchanged_count_required"], 0)
            self.assertFalse(contract["inherited_replay_acceptance"])
            self.assertFalse(contract["cache_fallback_allowed"])
            for value in (None, {}, progress.DONOR):
                with self.subTest(value=type(value).__name__), self.assertRaises(ValueError):
                    guard.execution_contract(f["current"]["source"], guard.STRONG_PROGRESS_MODE, value)
            for key in ("original_DATA", "marker", "runtime_key", "files"):
                changed = copy.deepcopy(f["config"])
                changed[key] = None
                with self.subTest(key=key), self.assertRaises(ValueError):
                    progress.strong_donor_contract(changed)

    def test_14_strong_donor_rejects_weaker_policy_and_inherited_acceptance(self):
        import compilation_progress as progress
        f = strong_owned_fixture()
        with mock.patch.object(progress, "STRONG_TARGET", f["target"]):
            for kind in ("j1-only", "checker-option", "wrong-run", "wrong-candidate",
                         "member-count", "availability-credit", "replay-credit", "native-credit"):
                changed = copy.deepcopy(f["config"])
                if kind == "j1-only":
                    changed["runtime_key"]["compiler_policy"]["compiler_argv_prefix"] = ["-j1"]
                elif kind == "checker-option":
                    changed["runtime_key"]["compiler_policy"]["checker_argv_prefix"] = ["-j1"]
                elif kind == "wrong-run": changed["run_id"] = "52508374659"
                elif kind == "wrong-candidate": changed["candidate"]["tree"] = "0" * 40
                elif kind == "member-count": changed["original_member_count"] = 58
                elif kind == "availability-credit": changed["cache_availability"] = True
                elif kind == "replay-credit": changed["inherited_replay_acceptance"] = True
                else: changed["native_acceptance"] = True
                with self.subTest(kind=kind), self.assertRaises(ValueError):
                    progress.strong_donor_contract(changed)

    def test_15_strong_relation_is_whole_source_runtime_and_fifteen_controls(self):
        import compilation_progress as progress
        f = strong_owned_fixture()
        with mock.patch.object(progress, "STRONG_TARGET", f["target"]):
            progress.require_strong_donor_relation(f["current"], f["original"])
            for kind in ("outer-source", "runtime", "native-command", "unchanged-control",
                         "missing-control", "old-mode"):
                changed = copy.deepcopy(f["current"])
                old = copy.deepcopy(f["original"])
                if kind == "outer-source": changed["source"]["registry_sha256"] = "0" * 64
                elif kind == "runtime": changed["runtime_contract"]["stack_kib"] = 32768
                elif kind == "native-command": changed["native_command"].append("--skip")
                elif kind == "unchanged-control": changed["control_files"]["prepare_runtime.py"]["sha256"] = "0" * 64
                elif kind == "missing-control": changed["control_files"].pop("native_domain.json")
                else: old["compiler_policy_execution"]["mode"] = progress.MODE
                with self.subTest(kind=kind), self.assertRaises(ValueError):
                    progress.require_strong_donor_relation(changed, old)

    def test_16_strong_binding_constructor_has_exact_complete_codec_inverse(self):
        import compilation_progress as progress
        f = strong_owned_fixture()
        with mock.patch.object(progress, "STRONG_TARGET", f["target"]):
            raw = progress.derive_strong_binding(f["original_raw"], f["current"]["control_files"], f["config"])
            self.assertEqual(codec.decode(raw), f["current"])
            self.assertEqual(codec.decode(raw)["source"], f["original"]["source"])
            for bad in (f["original_raw"][:-1], f["original_raw"] + b" "):
                with self.subTest(size=len(bad)), self.assertRaises(ValueError):
                    progress.derive_strong_binding(bad, f["current"]["control_files"], f["config"])

    def test_17_strong_reader_joins_all53_members_original_phases_and_DATA(self):
        import compilation_progress as progress
        for mutation in (None, "false-report-success", "wrong-timeout", "wrong-provider",
                         "bad-member-CRC", "false-DATA-success"):
            f = strong_owned_fixture(mutation)
            def owned_read(path, maximum, keep=False):
                raw = f["raw"][Path(path).name]
                self.assertLessEqual(len(raw), maximum)
                return owned_identity(raw), raw if keep else None
            with self.subTest(mutation=mutation), \
                 mock.patch.object(progress, "STRONG_TARGET", f["target"]), \
                 mock.patch.object(progress, "read_file", side_effect=owned_read):
                if mutation is None:
                    observed, pins = progress.load_strong_donor(f["current"])
                    self.assertEqual(observed, f["values"])
                    self.assertEqual(set(pins), set(f["config"]["files"]))
                    self.assertEqual(len(observed["member-inventory.json"]["members"]), 53)
                else:
                    with self.assertRaises(ValueError):
                        progress.load_strong_donor(f["current"])

    def test_18_strong_cache_metadata_target_is_exact_with_no_fallback(self):
        import compilation_progress as progress
        import cache_metadata_preflight as metadata
        target = metadata.selected_target(progress.STRONG_MODE)
        query = metadata.urllib.parse.parse_qs(metadata.urllib.parse.urlparse(target["url"]).query)
        self.assertEqual(target["ref"], "refs/heads/main")
        self.assertEqual(target["key"], progress.STRONG_TARGET["cache_key"])
        self.assertEqual(query, {"key": [target["key"]], "ref": [target["ref"]],
                                 "per_page": ["100"], "page": ["1"]})
        self.assertEqual(metadata.API_VERSION, "2022-11-28")
        for mode in ("resume-any", guard.MODE, None):
            with self.subTest(mode=mode), self.assertRaises(metadata.Stop):
                metadata.selected_target(mode)
        self.assertEqual(metadata.selected_target(progress.MODE),
                         {"ref": metadata.REF, "key": metadata.KEY, "url": metadata.URL})

    def test_19_strong_authority_remains_distinct_from_a_fresh_or_changed_grant(self):
        import compilation_progress as progress
        f = strong_owned_fixture()
        _bound, binding_pin, auth, env, event = owned_authorization_fixture()
        auth.update(schema=progress.STRONG_AUTHORIZATION_SCHEMA,
                    status=progress.STRONG_AUTHORIZATION_STATUS, mode=guard.STRONG_PROGRESS_MODE,
                    progress_donor=f["config"], donor_DATA=f["config"]["original_DATA"],
                    compilation_progress_only=True, fresh_official_replays_required=7492,
                    accepted_unchanged_count_required=0, inherited_replay_acceptance=False,
                    cache_restore_allowed=True, cache_fallback_allowed=False,
                    source_state_sha256=guard.fingerprint(f["current"]["source"]),
                    expected_counts=f["current"]["source"]["counts"])
        for mutation in (None, "fresh-schema", "changed-DATA", "replay-credit"):
            selected = copy.deepcopy(auth)
            if mutation == "fresh-schema": selected["schema"] = "p196.full-fresh.main-execution-authorization.v1"
            elif mutation == "changed-DATA": selected["donor_DATA"] = None
            elif mutation == "replay-credit": selected["inherited_replay_acceptance"] = True
            raw = codec.encoded(selected)
            auth_pin = owned_identity(raw)
            current_env = dict(env, P196_COMPILER_EXECUTION_MODE=guard.STRONG_PROGRESS_MODE,
                               P196_COMPILER_POLICY_AUTHORIZATION_SHA256=auth_pin["sha256"])
            def owned_read(path, maximum, keep=False):
                value = raw if Path(path).name == "compiler-policy-authorization.json" else codec.encoded(event)
                self.assertLessEqual(len(value), maximum)
                return owned_identity(value), value if keep else None
            with self.subTest(mutation=mutation), mock.patch.dict(os.environ, current_env, clear=True), \
                 mock.patch.object(progress, "STRONG_TARGET", f["target"]), \
                 mock.patch.object(progress, "load_strong_donor", return_value=({}, {})), \
                 mock.patch.object(guard, "load_bound_input", return_value=(f["current"], binding_pin)), \
                 mock.patch.object(guard, "read_file", side_effect=owned_read):
                if mutation is None:
                    observed, actual_pin, actual_auth = guard.authorize(Path("/owned/binding.json"))
                    self.assertEqual(observed, f["current"])
                    self.assertEqual(actual_pin, binding_pin)
                    self.assertEqual(actual_auth, auth_pin)
                else:
                    with self.assertRaises(ValueError):
                        guard.authorize(Path("/owned/binding.json"))

    def test_20_strong_workflow_preserves_native_limits_and_refuses_late_preparation(self):
        import compilation_progress as progress
        f = strong_owned_fixture()
        template = (PACKAGE / "workflow.yml.in").read_text()
        auth = {"schema": progress.STRONG_AUTHORIZATION_SCHEMA,
                "status": progress.STRONG_AUTHORIZATION_STATUS, "mode": progress.STRONG_MODE,
                "progress_donor": f["config"], "donor_DATA": f["config"]["original_DATA"],
                "compilation_progress_only": True, "fresh_official_replays_required": 7492,
                "accepted_unchanged_count_required": 0, "inherited_replay_acceptance": False}
        with mock.patch.object(progress, "STRONG_TARGET", f["target"]):
            rendered = progress.render_strong_workflow(template, f["current"], auth)
            self.assertEqual(rendered.count("actions/cache/restore@v4"), 1)
            self.assertIn("fail-on-cache-miss: true", rendered)
            self.assertNotIn("restore-keys:", rendered)
            self.assertIn("--timeout 18480 canonical-verification --", rendered)
            self.assertIn("    timeout-minutes: 360\n", rendered)
            self.assertIn("P196_COMPILER_EXECUTION_MODE: " + progress.STRONG_MODE, rendered)
            self.assertNotIn("actions/cache/restore", template)
            self.assertEqual(rendered.count("full-type-audit --"), template.count("full-type-audit --"))
        names = ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
                 "GITHUB_JOB", "P196_CANDIDATE_COMMIT", "P196_CANDIDATE_TREE",
                 "P196_FINAL_BINDING_SHA256")
        env = {name: "owned-" + name for name in names}
        for minutes, wrong in ((24, False), (26, False), (-1, False), (24, True)):
            receipt = dict(env, schema_version=1, status="initialized-before-checkout",
                           native_verification="not-run", main_updated=False,
                           recorded_at=(datetime.datetime.now(datetime.timezone.utc) -
                                        datetime.timedelta(minutes=minutes)).isoformat())
            if wrong: receipt["GITHUB_RUN_ID"] = "wrong"
            raw = codec.encoded(receipt)
            with self.subTest(minutes=minutes, wrong=wrong), mock.patch.dict(os.environ, env, clear=True), \
                 mock.patch.object(progress, "read_file", return_value=(owned_identity(raw), raw)):
                if minutes == 24 and not wrong:
                    self.assertEqual(progress.require_strong_job_budget(Path("/owned")), owned_identity(raw))
                else:
                    with self.assertRaises(ValueError):
                        progress.require_strong_job_budget(Path("/owned"))

def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    evidence = args.evidence.resolve()
    runner_temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    if not evidence.is_relative_to(runner_temp) or not evidence.is_dir():
        raise ValueError("Owned test results require existing external RUNNER_TEMP evidence")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CurrentFullCases)
    selected = [case.id() for case in suite]
    if len(selected) != EXPECTED_TESTS or len(set(selected)) != EXPECTED_TESTS:
        raise ValueError("Current FULL fixture domain differs")
    with mock.patch.object(subprocess, "run", side_effect=AssertionError("Only the captured owned Bash guard is allowed")):
        result = unittest.TextTestRunner(verbosity=2).run(suite)
    passed = (result.wasSuccessful() and result.testsRun == EXPECTED_TESTS
              and not result.skipped and not result.expectedFailures and not result.unexpectedSuccesses)
    report = {"schema": "p196.full-fresh.current-owned-tests.v1", "synthetic_only": True,
              "network_calls": 0, "native_invocations": 0, "selected_tests": selected,
              "expected_count": EXPECTED_TESTS, "actual_count": result.testsRun,
              "status": "passed" if passed else "failed",
              "failures": [case.id() for case, _ in result.failures],
              "errors": [case.id() for case, _ in result.errors],
              "skips": [case.id() for case, _ in result.skipped],
              "expected_failures": [case.id() for case, _ in result.expectedFailures],
              "unexpected_successes": [case.id() for case in result.unexpectedSuccesses],
              "current_candidate_inventory": "not supplied by synthetic fixtures",
              "actual_authority": None, "native_acceptance": False}
    with (evidence / "current-full-tests.json").open("xb") as stream:
        stream.write(codec.encoded(report))
        stream.flush()
        os.fsync(stream.fileno())
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
