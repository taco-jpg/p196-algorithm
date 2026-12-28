#!/usr/bin/env python3
"""16 synthetic boundary tests; no native, Git, cache or HTTP invocation."""
import importlib.util
import io
import json
import os
from pathlib import Path
import tempfile
import sys
import time
import unittest
from unittest import mock
from types import SimpleNamespace
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("diagnostic", HERE / "diagnostic.py")
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)
FORBIDDEN_ATTEMPTS = []
def fixture_audit(event, args):
    if event.startswith(("socket.", "subprocess.")) or event in ("os.system", "os.posix_spawn", "os.fork", "os.exec", "os.spawn"):
        FORBIDDEN_ATTEMPTS.append(event)
        raise RuntimeError("Synthetic diagnostic fixtures forbid process and network operations")
sys.addaudithook(fixture_audit)

def clone(value):
    return json.loads(json.dumps(value))

def controls():
    manifest = D.identity(b"synthetic source manifest")
    pins = {name: D.identity(name.encode()) for name in D.PIN_FIELDS}
    subject = D.fixed_subject(manifest, pins["source"])
    docs = {
        "source": {"schema": D.SCHEMA + ".source-approval.v1", "status": "APPROVED_SOURCE_ONLY",
                   "issuer_agent": 301, "actual_complete_source_read": True,
                   "subject": {"source_manifest": manifest, "scope": D.FIXED["scope"]}},
        "input": {"schema": D.SCHEMA + ".input-approval.v1", "status": "APPROVED_EXACT_PROFILED_TRANSDUCER_INPUT",
                  "issuer_agent": 301, "subject": subject,
                  "safe_to_publish_complete_diagnostic_data": True},
        "authority": {"schema": D.SCHEMA + ".authority.v1", "status": "AUTHORIZED_SINGLE_DIAGNOSTIC_ATTEMPT",
                      "issuer_agent": 301, "assembly_fence": 23, "transport_fence": 25, "subject": subject,
                      "max_runs": 1, "max_attempt": 1, "max_project_commands": 2,
                      "source_approval": pins["source"], "input_approval": pins["input"],
                      "assembly_task": "synthetic-assembly", "transport_task": "synthetic-transport",
                      "issued_at": "2026-01-01T00:00:00Z", "expires_at": "2026-01-01T01:00:00Z"}}
    for name, original, fence, schema, task in (
            ("lease", "lease_original", 23, "p196.root.assembly-lease-evidence.v1", "assembly_task"),
            ("transport_lease", "transport_lease_original", 25, "p196.root.transport-lease-evidence.v1", "transport_task")):
        docs[name] = {"schema": schema, "agent_id": 301, "fence": fence, "task": docs["authority"][task],
                      "observed_at": "2025-12-31T23:59:00Z", "expires_at": "2026-01-01T00:14:00Z",
                      "original_evidence": pins[original]}
        docs[original] = {"synthetic_fixture": True}
        docs["authority"][name], docs["authority"][original] = pins[name], pins[original]
    return docs, pins, manifest

class DiagnosticTests(unittest.TestCase):
    def setUp(self):
        D.C.DEADLINE = time.monotonic() + 45
        D.C.INTERRUPTED = None

    def test_01_fixed_command_and_whole_target(self):
        raw = (HERE / "diagnostic-target.json").read_bytes()
        self.assertEqual(D.identity(raw), D.TARGET_PIN)
        self.assertEqual(json.loads(raw), D.FIXED)
        target = "P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesChecks"
        dependencies = ["P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesData",
                        "P196.Automata.FoldedTransducer.ExactGraph.TransducerDefs",
                        "P196.Foundations.LychrelDigitSums"]
        self.assertEqual([r["module"] for r in D.FIXED["targets"]], [target])
        self.assertEqual([r["module"] for r in D.FIXED["dependencies"]], dependencies)
        self.assertEqual(D.FIXED["target_count"], 1)
        self.assertEqual(D.FIXED["dependency_count"], 3)
        self.assertEqual(D.FIXED["selected_source_count"], 4)
        self.assertEqual(D.FIXED["target_source_bytes"], 1415358)
        self.assertEqual(D.FIXED["dependency_source_bytes"], 269467)
        self.assertEqual(D.SELECTED_SOURCE_BYTES, 1684825)
        self.assertEqual(D.SELECTED_SOURCE_LIMIT, 1415358)
        self.assertEqual(D.SMALL_LIMIT, 262144)
        self.assertEqual(D.FIXED["candidate_commit"], "e3a2cdb0388594ff6dc33d97992de6e13c8ba341")
        self.assertEqual(D.FIXED["candidate_tree"], "05ab6a57b953374d09be4999a0be2e303f21918e")
        self.assertEqual(D.FIXED["expected_parent"], "a711a8dfb87026d6813a09468bb97ff280ba91d2")
        self.assertEqual(D.FIXED["custody_branch"], "maintenance/full521610-transducer-sync-data301-f23-f25-r1")
        self.assertEqual(D.FIXED["build_mode"], "FRESH_EMPTY_PROJECT_OUTPUT_NO_CACHE")
        self.assertEqual(D.FIXED["phase_timeout_seconds"], 1230)
        self.assertEqual(D.FIXED["max_project_commands"], 2)
        self.assertFalse(D.FIXED["full_native_acceptance"])
        self.assertFalse(D.FIXED["git_source_read"]["preload_index"])
        self.assertEqual(D.FIXED["project_commands"][0]["argv"], ["lake", "build", "+" + dependencies[0]])
        self.assertEqual(D.FIXED["project_commands"][1]["argv"][-4:],
                         ["--json", "--profile", "-Dprofiler.threshold=0", "--stats"])
        self.assertEqual(D.FIXED["profiler_flags"], ["--profile", "-Dprofiler.threshold=0", "--stats"])
        self.assertFalse(D.FIXED["shared_deadline"]["per_command_budget_reset"])

        manifest = json.loads((HERE / "source-manifest.json").read_bytes())
        actual = D.identity(raw)
        self.assertEqual(manifest["files"]["diagnostic-target.json"], actual)
        self.assertEqual(D.target_binding(HERE, manifest), actual)
        stale = {"bytes": 18214, "git_blob": "0712959163d052bdbbd77e6500cc706cf789aca0",
                 "sha256": "e60956a761ec0b4eb0ebd12173adaa8eccd2308cd69d1dfcab64db159ca80333"}
        with mock.patch.object(D, "TARGET_PIN", stale), self.assertRaises(D.C.Stop):
            D.target_binding(HERE, manifest)
        wrong_manifest = clone(manifest)
        wrong_manifest["files"]["diagnostic-target.json"] = stale
        with self.assertRaises(D.C.Stop):
            D.target_binding(HERE, wrong_manifest)
        with tempfile.TemporaryDirectory() as name:
            copied = Path(name)
            (copied / "diagnostic-target.json").write_bytes(raw + b"\n")
            with self.assertRaises(D.C.Stop):
                D.target_binding(copied, manifest)

        # Whole owned target files test semantic predicates after explicitly mocked identities.
        for mutation in ("missing-target", "duplicate-path", "missing-dependency", "wrong-dependency",
                         "extra-command", "reversed-commands", "extra-profile-flag", "bad-mode",
                         "wrong-total", "wrong-target-size", "old-source", "source-overflow",
                         "reset-deadline", "new-session", "raised-output", "truncation-pass"):
            value = clone(D.FIXED)
            if mutation == "missing-target":
                value["targets"] = []
            elif mutation == "duplicate-path":
                value["dependencies"][0]["path"] = value["targets"][0]["path"]
            elif mutation == "missing-dependency":
                value["dependencies"].pop()
            elif mutation == "wrong-dependency":
                value["dependencies"][2]["module"] = "P196.Other.Foundation"
            elif mutation == "extra-command":
                value["project_commands"].append(clone(value["project_commands"][1]))
            elif mutation == "reversed-commands":
                value["project_commands"].reverse()
            elif mutation == "extra-profile-flag":
                value["project_commands"][1]["argv"].append("--memory=99999")
            elif mutation == "bad-mode":
                value["targets"][0]["mode"] = "100755"
            elif mutation == "wrong-total":
                value["selected_source_bytes"] += 1
            elif mutation == "wrong-target-size":
                value["target_source_bytes"] += 1
            elif mutation == "old-source":
                value["targets"][0]["identity"]["sha256"] = value["targets"][0]["failed_full_sha256"]
            elif mutation == "source-overflow":
                value["targets"][0]["identity"]["bytes"] = D.SELECTED_SOURCE_LIMIT + 1
            elif mutation == "reset-deadline":
                value["shared_deadline"]["per_command_budget_reset"] = True
            elif mutation == "new-session":
                value["shared_deadline"]["commands_inherit_outer_process_group"] = False
            elif mutation == "raised-output":
                value["profile_output"]["aggregate_retained_bytes"] += 1
            else:
                value["profile_output"]["truncation_can_pass"] = True
            body = D.canonical(value)
            pin = D.identity(body)
            mutated_manifest = clone(manifest)
            mutated_manifest["files"]["diagnostic-target.json"] = pin
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as name:
                control = Path(name)
                (control / "diagnostic-target.json").write_bytes(body)
                with mock.patch.object(D, "FIXED", value), mock.patch.object(D, "TARGET_PIN", pin):
                    with self.assertRaises(D.C.Stop):
                        D.target_binding(control, mutated_manifest)

    def test_02_actual_empty_fresh_admission_and_prerequisite(self):
        # Only immutable Git source checking is stubbed; actual file census and admission run.
        with tempfile.TemporaryDirectory() as name:
            temp = Path(name)
            repo, root = temp / "repository", temp / "evidence"
            (repo / "lean").mkdir(parents=True)
            root.mkdir()
            with mock.patch.dict(os.environ, {}, clear=True), \
                    mock.patch.object(D, "source_state", return_value={"owned_fixture": True}):
                self.assertEqual(D.fresh_admission(HERE, root, repo, {}), 0)
            receipt = json.loads((root / "fresh-admission.json").read_bytes())
            before_raw = (root / "fresh-build-before.json").read_bytes()
            before = json.loads(before_raw)
            self.assertEqual(receipt["status"], "FRESH_EMPTY_PROJECT_OUTPUT_ADMITTED")
            self.assertIsNone(receipt["error"])
            self.assertEqual(receipt["inherited_project_artifacts"], 0)
            self.assertEqual(receipt["created_directories"], ["lean/.lake", "lean/.lake/build"])
            self.assertEqual(receipt["fresh_before"], D.identity(before_raw))
            self.assertEqual(before["files"], {})
            self.assertEqual(before["directories"], [".", "build"])
            self.assertEqual(before["total_bytes"], 0)
            self.assertEqual(before, D.fresh_build_census(repo, require_empty=True))
            self.assertEqual(D.fresh_prerequisite(root, repo), D.identity(before_raw))
            (repo / "lean/.lake/build/late.olean").write_bytes(b"owned late fixture")
            with self.assertRaises(D.C.Stop):
                D.fresh_prerequisite(root, repo)

    def test_03_existing_project_outputs_are_rejected_without_deletion(self):
        variants = ("old-olean", "old-ilean", "saved-marker", "old-runtime", "old-ledger",
                    "outside-olean", "outside-ilean", "packages", "output-symlink",
                    "build-symlink", "source-symlink", "output-file", "cache-env")
        for variant in variants:
            with self.subTest(fresh_rejection=variant), tempfile.TemporaryDirectory() as name:
                temp = Path(name)
                repo, root = temp / "repository", temp / "evidence"
                lean = repo / "lean"
                lean.mkdir(parents=True); root.mkdir()
                output, build = lean / ".lake", lean / ".lake/build"
                retained = None
                if variant == "output-symlink":
                    (temp / "outside").mkdir()
                    output.symlink_to(temp / "outside", target_is_directory=True)
                elif variant == "output-file":
                    output.write_bytes(b"owned non-directory fixture")
                    retained = output
                else:
                    output.mkdir()
                    if variant == "build-symlink":
                        (temp / "outside").mkdir()
                        build.symlink_to(temp / "outside", target_is_directory=True)
                    else:
                        build.mkdir()
                    if variant in ("old-olean", "old-ilean"):
                        retained = build / ("old." + variant.removeprefix("old-"))
                    elif variant in ("saved-marker", "old-runtime", "old-ledger"):
                        retained = output / {"saved-marker": "p196-final-source-cache.json",
                                             "old-runtime": "p196-runtime-binding.json",
                                             "old-ledger": "kernel-replay-ok.json"}[variant]
                    elif variant in ("outside-olean", "outside-ilean"):
                        retained = lean / ("old." + variant.removeprefix("outside-"))
                    elif variant == "packages":
                        (output / "packages").mkdir()
                        retained = output / "packages/old-package.txt"
                    elif variant == "source-symlink":
                        (temp / "outside").mkdir()
                        (lean / "P196").symlink_to(temp / "outside", target_is_directory=True)
                    if retained is not None:
                        retained.write_bytes(b"owned old bytes must remain exact")
                original = None if retained is None else retained.read_bytes()
                environment = {"P196_CACHE_HIT": "true"} if variant == "cache-env" else {}
                with mock.patch.dict(os.environ, environment, clear=True), \
                        mock.patch.object(D, "source_state", return_value={"owned_fixture": True}):
                    self.assertEqual(D.fresh_admission(HERE, root, repo, {}), 1)
                receipt = json.loads((root / "fresh-admission.json").read_bytes())
                self.assertEqual(receipt["status"], "FAILED")
                self.assertIsNotNone(receipt["error"])
                self.assertIsNone(receipt["inherited_project_artifacts"])
                self.assertIsNone(receipt["fresh_before"])
                self.assertFalse((root / "fresh-build-before.json").exists())
                if retained is not None:
                    self.assertEqual(retained.read_bytes(), original)

    def test_04_complete_fresh_output_census_and_existing_bounds(self):
        with tempfile.TemporaryDirectory() as name:
            repo = Path(name) / "repository"
            output = repo / "lean/.lake"
            (output / "build/lib/lean/P196").mkdir(parents=True)
            (output / "packages").mkdir()
            source = repo / "lean/P196"
            source.mkdir()
            (source / "Owned.lean").write_bytes(b"-- owned source fixture\n")
            records = {"build/lib/lean/P196/Owned.olean": b"owned synthetic olean",
                       "build/lib/lean/P196/Owned.trace": b"owned synthetic trace",
                       "lakefile.olean": b"owned local Lake configuration output"}
            for relative, body in records.items():
                (output / relative).write_bytes(body)
            census = D.fresh_build_census(repo)
            self.assertEqual(set(census["files"]), set(records))
            self.assertEqual(census["total_bytes"], sum(map(len, records.values())))
            self.assertEqual(census["external_packages"], 0)
            self.assertFalse(census["inherited_runtime_or_replay_metadata"])
            for relative, body in records.items():
                self.assertEqual(census["files"][relative],
                                 {**D.identity(body), "mode": oct((output / relative).stat().st_mode & 0o7777)})
            with self.assertRaises(D.C.Stop):
                D.fresh_build_census(repo, require_empty=True)
            (output / "build/redirect").symlink_to(output / "lakefile.olean")
            with self.assertRaises((D.C.Stop, ValueError)):
                D.fresh_build_census(repo)
            (output / "build/redirect").unlink()
            for field in ("max_files", "max_total_bytes", "max_path_bytes"):
                changed = clone(D.FIXED)
                changed["fresh_build_policy"][field] = 0
                with mock.patch.object(D, "FIXED", changed), self.assertRaises(D.C.Stop):
                    D.fresh_build_census(repo)
            self.assertEqual(D.FIXED["fresh_build_policy"]["max_files"], D.L.MAX_CACHE_FILES)
            self.assertEqual(D.FIXED["fresh_build_policy"]["max_file_bytes"], D.L.MAX_CACHE_FILE_BYTES)
            self.assertEqual(D.FIXED["fresh_build_policy"]["max_total_bytes"], D.L.MAX_CACHE_TOTAL_BYTES)

        # Exercise the actual walker against owned regular directories; only one
        # directory enumeration is made to fail. Both complete-census modes fail closed.
        for site in ("source", "output"):
            for require_empty in (True, False):
                with self.subTest(enumeration_site=site, require_empty=require_empty), \
                     tempfile.TemporaryDirectory() as name:
                    repo = Path(name) / "repository"
                    source = repo / "lean/P196"
                    output = repo / "lean/.lake"
                    source.mkdir(parents=True)
                    (output / "build").mkdir(parents=True)
                    unreadable = (source if site == "source" else output / "build") / "Unreadable"
                    unreadable.mkdir()
                    (unreadable / "owned.txt").write_bytes(b"owned enumeration fixture")
                    real_scandir = os.scandir
                    def failing_scandir(path):
                        if os.fspath(path) == os.fspath(unreadable):
                            raise PermissionError("owned enumeration failure")
                        return real_scandir(path)
                    with mock.patch.object(D.os, "scandir", side_effect=failing_scandir), \
                         self.assertRaisesRegex(PermissionError, "owned enumeration failure"):
                        D.fresh_build_census(repo, require_empty=require_empty)

    def test_05_fresh_subject_excludes_all_old_cache_admission(self):
        absent = {"cache_key", "cache_target", "cache_marker", "accepted_current_inspector",
                  "inspector_controller", "restore_paths", "runtime_binding_identity", "source_binding"}
        self.assertTrue(absent.isdisjoint(D.FIXED))
        policy = D.FIXED["fresh_build_policy"]
        for name in ("old_project_artifacts_allowed", "restore", "fallback", "save",
                     "full_runtime_or_replay_credit"):
            self.assertFalse(policy[name])
        for key, value in (("cache_key", "old-cache"), ("expected_parent", "e198e3687e0afad47b595145356e8d732c9b95c6"),
                           ("build_mode", "RESTORED_PROGRESS"), ("official_replays", 1),
                           ("target_count", 17), ("target_count", 18), ("argv", ["lake", "build"])):
            docs, pins, manifest = controls()
            docs["input"]["subject"] = {**docs["input"]["subject"], key: value}
            with self.assertRaises(D.C.Stop):
                D.approvals(docs, pins, manifest, D.C.instant("2026-01-01T00:01:00Z"))

    def test_06_exact_context_and_rejected_transitions(self):
        env = {"GITHUB_ACTIONS": "true", "GITHUB_EVENT_NAME": "push", "GITHUB_REPOSITORY": D.FIXED["repository"],
               "GITHUB_REF": D.FIXED["ref"], "GITHUB_RUN_ATTEMPT": "1", "GITHUB_ACTOR_ID": D.FIXED["actor_id"],
               "GITHUB_RUN_ID": "999", "GITHUB_SHA": "c" * 40}
        event = {"ref": D.FIXED["ref"], "before": D.FIXED["expected_parent"], "after": "c" * 40,
                 "created": False, "deleted": False, "forced": False}
        self.assertEqual(D.context(env, event, D.FIXED["expected_parent"])["GITHUB_SHA"], "c" * 40)
        for key, value in (("created", True), ("forced", True), ("deleted", True), ("before", "e" * 40)):
            with self.assertRaises(D.C.Stop):
                D.context(env, {**event, key: value}, D.FIXED["expected_parent"])
        with self.assertRaises(D.C.Stop):
            D.context({**env, "GITHUB_RUN_ATTEMPT": "2"}, event, D.FIXED["expected_parent"])

        for wrong in ("097bb0e423f5953695a12f04690f7c3502c62a00",
                      "f7eb535621f2043d484839da0a2fe2e85ae4cb71",
                      "c982351e3b05ac9dc816f6eff924b9eb3bb11219",
                      "e198e3687e0afad47b595145356e8d732c9b95c6",
                      "2993b2191631d1441f06b840ccbdddd5ec7cfbe7",
                      "eba65adf85954991639e9c32663fa94085bc5bc4",
                      "8bb5e801e3015b9b642e61f429f04084681c60e0",
                      "5a3d55c3edcbc1206d1c7baba533fd046d1df6b3", "b" * 40):
            with self.assertRaises(D.C.Stop):
                D.context(env, {**event, "before": wrong}, wrong)

    def test_07_complete_approval_fixture(self):
        docs, pins, manifest = controls()
        actual, _ = D.approvals(docs, pins, manifest, D.C.instant("2026-01-01T00:01:00Z"))
        self.assertEqual(actual, D.fixed_subject(manifest, pins["source"]))

    def test_08_stale_fences_and_multiple_commands_rejected(self):
        for key, value in (("assembly_fence", 22), ("transport_fence", 24), ("assembly_fence", 24), ("transport_fence", 26), ("assembly_fence", 21), ("transport_fence", 23), ("assembly_fence", 20), ("transport_fence", 22), ("assembly_fence", 17), ("transport_fence", 19), ("assembly_fence", 18), ("transport_fence", 20), ("max_project_commands", 0), ("max_project_commands", 1), ("max_project_commands", 3), ("max_project_commands", 18), ("max_project_commands", 17), ("max_attempt", 2)):
            docs, pins, manifest = controls()
            docs["authority"][key] = value
            with self.assertRaises(D.C.Stop):
                D.approvals(docs, pins, manifest, D.C.instant("2026-01-01T00:01:00Z"))

    def test_09_expired_or_unbound_approval_rejected(self):
        docs, pins, manifest = controls()
        with self.assertRaises(D.C.Stop):
            D.approvals(docs, pins, manifest, D.C.instant("2026-01-01T01:00:00Z"))
        docs["source"]["actual_complete_source_read"] = None
        with self.assertRaises(D.C.Stop):
            D.approvals(docs, pins, manifest, D.C.instant("2026-01-01T00:01:00Z"))

    def test_10_exact_compiler_recipe_and_resources(self):
        self.assertEqual(D.P.compiler_policy(), D.FIXED["compiler_policy"])
        raw = D.P.compiler_wrapper_bytes(Path("/P196_SOURCE_BOUND_NATIVE_LEAN"))
        for token in (b' -j1 "$@"', b"1200", b"8388608", b"65536"):
            self.assertIn(token, raw)
        self.assertEqual(D.FIXED["official_replays"], 0)
        self.assertEqual(D.FIXED["inherited_replay_credit"], 0)
        with self.assertRaises(D.C.Stop):
            D.prepared_compiler_matches({"compiler_policy": {}})

        # Status/export unit fixtures only. Compiler commands and identities are explicit stubs.
        # No fake identity is admitted outside these owned temporary test directories.
        for failure in ("GITHUB_PATH", "GITHUB_ENV", None):
            with self.subTest(export_failure=failure), tempfile.TemporaryDirectory() as name:
                temp = Path(name)
                evidence, repo = temp / "evidence", temp / "repository"
                evidence.mkdir(); (repo / "lean").mkdir(parents=True)
                home = temp / "p196-final-elan"
                selected = home / "toolchains" / "synthetic" / "bin" / "lean"
                selected.parent.mkdir(parents=True)
                selected.write_bytes(b"owned inert compiler fixture")
                lake = selected.with_name("lake")
                lake.write_bytes(b"owned inert Lake fixture"); lake.chmod(0o755)
                exports = {key: temp / key.lower() for key in ("GITHUB_PATH", "GITHUB_ENV")}
                for key, path in exports.items():
                    path.mkdir() if key == failure else path.write_bytes(b"")
                compiler = {"compiler_policy": D.FIXED["compiler_policy"],
                            "native": D.FIXED["retained_compiler_native"],
                            "wrapper": D.FIXED["retained_compiler_wrapper"],
                            "wall_seconds": 1200, "cpu_seconds": 1200,
                            "virtual_memory_kib": 8388608, "stack_kib": 65536}
                def fake_identity(path):
                    return {"path": str(path), "mode": "0o755", **D.FIXED["native_lean"]}
                def fake_run(argv, *, cwd, stdout, stderr, timeout, check):
                    if argv == ["elan", "toolchain", "install", D.FIXED["toolchain"]]:
                        body = b"synthetic toolchain fixture\n"
                    elif argv == ["elan", "which", "lean"]:
                        body = (str(selected) + "\n").encode()
                    elif argv == [str(selected), "--version"]:
                        body = b"Lean (version 4.19.0, synthetic fixture)\n"
                    elif argv == [str(selected), "--githash"]:
                        body = (D.FIXED["lean_commit"] + "\n").encode()
                    else:
                        raise AssertionError("unlisted fixture command")
                    stdout.write(body)
                    return SimpleNamespace(returncode=0)
                environment = {"RUNNER_TEMP": str(temp), "ELAN_HOME": str(home),
                               **{key: str(path) for key, path in exports.items()}}
                with mock.patch.dict(os.environ, environment), \
                     mock.patch.object(D.subprocess, "run", side_effect=fake_run), \
                     mock.patch.object(D.P, "identity", side_effect=fake_identity), \
                     mock.patch.object(D.P, "install_lean_wrapper", return_value=compiler), \
                     mock.patch.object(D, "prepared_compiler_matches", return_value=compiler), \
                     mock.patch.object(D, "fresh_prerequisite", return_value=D.identity(b"owned fixture")) as fresh:
                    returncode = D.compiler_setup(evidence, repo)
                fresh.assert_called_once_with(evidence, repo)
                receipt = json.loads((evidence / "compiler-setup.json").read_bytes())
                if failure is None:
                    self.assertEqual(returncode, 0)
                    self.assertEqual(receipt["status"], "EXACT_COMPILER_ONLY_PREPARED")
                    self.assertIsNone(receipt["error"])
                    self.assertEqual(exports["GITHUB_PATH"].read_text(), str(selected.parent) + "\n")
                    self.assertEqual(exports["GITHUB_ENV"].read_text(),
                                     "ELAN_TOOLCHAIN=" + D.FIXED["toolchain"] + "\nLEAN_NUM_THREADS=1\n")
                else:
                    self.assertEqual(returncode, 1)
                    self.assertEqual(receipt["status"], "FAILED")
                    self.assertIsNotNone(receipt["error"])

    def test_11_complete_failed_stream_and_truncation(self):
        body = b"synthetic complete compiler error\n"
        pin = D.identity(body)
        phase = {"phase": D.FIXED["phase"], "argv": D.profile_driver_argv(), "argv_exact": True,
                 "cwd": "/synthetic/lean", "timeout_seconds": 1230, "status": "failed", "runner_exit_code": 1,
                 "log": {"bytes": pin["bytes"], "sha256": pin["sha256"], "stream_bytes": pin["bytes"],
                         "stream_sha256": pin["sha256"], "file_fsync_succeeded": True, "finalization": "completed"}}
        self.assertEqual(D.diagnostic_phase_exact(phase, body, "/synthetic/lean"), pin)
        for changed in ({**phase, "argv": ["lake", "build"]}, {**phase, "timeout_seconds": 18480}):
            with self.assertRaises(D.C.Stop):
                D.diagnostic_phase_exact(changed, body, "/synthetic/lean")
        with self.assertRaises(D.C.Stop):
            D.diagnostic_phase_exact(phase, body[:-1], "/synthetic/lean")


        # Actual Git wrapper exercised with file-writing process stubs; no process launches.
        base = ["git", "-c", "core.packedGitWindowSize=16m", "-c", "core.packedGitLimit=64m",
                "-c", "core.preloadIndex=false", "-C", "/synthetic"]
        status_args = ["status", "--porcelain=v1", "--untracked-files=all"]
        for label, args, out, err, code, timed_out in (
                ("success", ["rev-parse", "HEAD"], b"synthetic-head\n", b"warning\xff\n", 0, False),
                ("failure", ["rev-parse", "HEAD"], b"partial\0", b"fatal: synthetic Git failure\n", 128, False),
                ("timeout", ["rev-parse", "HEAD"], b"before-timeout\n", b"timed-out-stream\n", 0, True),
                ("overflow", ["rev-parse", "HEAD"], b"x" * (D.SMALL_LIMIT + 1), b"overflow-tail", 0, False),
                ("status-clean", status_args, b"", b"", 0, False),
                ("threaded-lstat", status_args, b"",
                 b"fatal: unable to create threaded lstat: Resource temporarily unavailable\n", 128, False)):
            argv = base + args
            class FixtureProcess:
                def __init__(self, stdout, stderr):
                    stdout.write(out); stderr.write(err)
                    self.returncode = None
                    self.first_wait = True
                    self.kills = 0
                def wait(self, timeout):
                    if timed_out and self.first_wait:
                        self.first_wait = False
                        raise D.subprocess.TimeoutExpired(argv, timeout)
                    if self.returncode is None:
                        self.returncode = code
                    return self.returncode
                def poll(self):
                    return self.returncode
                def kill(self):
                    self.kills += 1
                    self.returncode = -9
            made = []
            def launch(actual, *, stdout, stderr):
                self.assertEqual(actual, argv)
                process = FixtureProcess(stdout, stderr)
                made.append(process)
                return process
            sink = io.StringIO()
            with self.subTest(git_case=label), mock.patch.object(D.subprocess, "Popen", side_effect=launch) as popen, \
                    mock.patch("sys.stdout", sink):
                if label in ("success", "status-clean"):
                    self.assertEqual(D.git(Path("/synthetic"), args), out)
                else:
                    with self.assertRaises(D.C.Stop):
                        D.git(Path("/synthetic"), args)
            popen.assert_called_once()
            frames = [json.loads(line.removeprefix("P196_DIAGNOSTIC_GIT_V1 "))
                      for line in sink.getvalue().splitlines()]
            self.assertEqual([frame["event"] for frame in frames], ["BEGIN", "RESULT"])
            result = frames[1]
            self.assertEqual(result["argv"], argv)
            self.assertEqual(result["returncode"], -9 if timed_out else code)
            self.assertEqual(result["timed_out"], timed_out)
            self.assertEqual(made[0].kills, 1 if timed_out else 0)
            self.assertEqual(result["stdout"]["file_bytes"], len(out))
            self.assertEqual(result["stderr"]["file_bytes"], len(err))
            retained_out = out[:D.SMALL_LIMIT]
            retained_err = err[:D.SMALL_LIMIT - len(retained_out)]
            for name, expected in (("stdout", retained_out), ("stderr", retained_err)):
                stream = result[name]
                self.assertEqual(D.base64.b64decode(stream["body"], validate=True), expected)
                self.assertEqual(stream["retained_identity"], D.identity(expected))
                self.assertEqual(stream["complete"], len(expected) == stream["file_bytes"])
            self.assertEqual(result["complete"], label != "overflow")
        sink = io.StringIO()
        with mock.patch.object(D.subprocess, "Popen", side_effect=OSError("synthetic launch failure")), \
                mock.patch("sys.stdout", sink), self.assertRaises(D.C.Stop):
            D.git(Path("/synthetic"), ["rev-parse", "HEAD"])
        failure = json.loads(sink.getvalue().splitlines()[-1].removeprefix("P196_DIAGNOSTIC_GIT_V1 "))
        self.assertIsNone(failure["returncode"])
        self.assertFalse(failure["complete"])
        self.assertIn("synthetic launch failure", str(failure["error"]))
        with mock.patch.object(D.subprocess, "Popen") as popen, self.assertRaises(D.C.Stop):
            D.git(Path("/synthetic"), ["fetch", "origin"])
        popen.assert_not_called()

        # Only Git results and file identity are stubbed; source_state itself is exercised.
        # These owned synthetic values cannot be used as real source or runtime evidence.
        expected_calls = [mock.call(Path("/synthetic"), ["rev-parse", "HEAD"]),
                          mock.call(Path("/synthetic"), ["rev-parse", "HEAD^{tree}"]),
                          mock.call(Path("/synthetic"), status_args)]
        for status in (b"", b" M tracked.lean\n", b"?? untracked.lean\n"):
            results = [(D.FIXED["candidate_commit"] + "\n").encode(),
                       (D.FIXED["candidate_tree"] + "\n").encode(), status]
            with self.subTest(porcelain=status), \
                    mock.patch.object(D, "git", side_effect=results) as checked, \
                    mock.patch.object(D.C, "read_file", return_value=b"synthetic target") as read, \
                    mock.patch.object(D.C, "exact_identity") as exact:
                if status:
                    with self.assertRaises(D.C.Stop):
                        D.source_state(Path("/synthetic"))
                    read.assert_not_called()
                    exact.assert_not_called()
                else:
                    self.assertEqual(D.source_state(Path("/synthetic"))["git_status"], "clean")
                    expected_identities = [mock.call(b"synthetic target", row["identity"])
                                           for row in D.FIXED["targets"] + D.FIXED["dependencies"]]
                    expected_identities.extend(mock.call(b"synthetic target", pin)
                                               for pin in D.FIXED["project_configuration"].values())
                    self.assertEqual(exact.call_args_list, expected_identities)
                    expected_reads = [mock.call(Path("/synthetic") / row["path"], row["identity"]["bytes"])
                                      for row in D.FIXED["targets"] + D.FIXED["dependencies"]]
                    expected_reads.extend(mock.call(Path("/synthetic") / name, D.SMALL_LIMIT)
                                          for name in D.FIXED["project_configuration"])
                    self.assertEqual(read.call_args_list, expected_reads)
            self.assertEqual(checked.call_args_list, expected_calls)

        # Real file reads and identity checks cover every selected target independently.
        # Only the read-only Git responses and owned fixture selectors are substituted.
        with tempfile.TemporaryDirectory() as name:
            repo = Path(name)
            fixture = clone(D.FIXED)
            source_bytes = {}
            for row in fixture["targets"] + fixture["dependencies"]:
                body = ("owned source fixture " + row["module"] + "\n").encode()
                path = repo / row["path"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(body)
                row["identity"] = D.identity(body)
                row["failed_full_sha256"] = row["identity"]["sha256"]
                source_bytes[row["path"]] = body
            for path in fixture["project_configuration"]:
                body = ("owned configuration fixture " + path + "\n").encode()
                full = repo / path
                full.parent.mkdir(parents=True, exist_ok=True)
                full.write_bytes(body)
                fixture["project_configuration"][path] = D.identity(body)
            fixture["target_source_bytes"] = sum(row["identity"]["bytes"] for row in fixture["targets"])
            def fake_git(actual_repo, argv):
                self.assertEqual(actual_repo, repo)
                if argv == ["rev-parse", "HEAD"]:
                    return (fixture["candidate_commit"] + "\n").encode()
                if argv == ["rev-parse", "HEAD^{tree}"]:
                    return (fixture["candidate_tree"] + "\n").encode()
                self.assertEqual(argv, ["status", "--porcelain=v1", "--untracked-files=all"])
                return b""
            with mock.patch.object(D, "FIXED", fixture), mock.patch.object(D, "git", side_effect=fake_git):
                observed = D.source_state(repo)
                self.assertEqual(observed["target_count"], 1)
                self.assertEqual(observed["selected_source_count"], 4)
                self.assertEqual(observed["target_source_bytes"], fixture["target_source_bytes"])
                self.assertEqual([row["identity"] for row in observed["targets"]],
                                 [row["identity"] for row in fixture["targets"]])
                for path, body in source_bytes.items():
                    with self.subTest(changed_target=path):
                        (repo / path).write_bytes(body + b"changed")
                        with self.assertRaises(D.C.Stop):
                            D.source_state(repo)
                        (repo / path).write_bytes(body)
                self.assertEqual(D.source_state(repo), observed)

                # Real owned files exercise above-small and exact-largest source reads.
                # Controls keep SMALL_LIMIT; only these explicit source selectors are patched.
                large_row = fixture["targets"][0]
                large_path = repo / large_row["path"]
                prior_identity = clone(large_row["identity"])
                prior_body = source_bytes[large_row["path"]]
                for size in (D.SMALL_LIMIT, D.SMALL_LIMIT + 1, D.SELECTED_SOURCE_LIMIT):
                    with self.subTest(selected_source_bytes=size):
                        body = b"x" * size
                        large_row["identity"] = D.identity(body)
                        fixture["target_source_bytes"] = sum(row["identity"]["bytes"] for row in fixture["targets"])
                        large_path.write_bytes(body)
                        self.assertEqual(D.source_state(repo)["target_source_bytes"], fixture["target_source_bytes"])
                        for changed in (body + b"x", body[:-1], b"y" + body[1:]):
                            large_path.write_bytes(changed)
                            with self.assertRaises(D.C.Stop):
                                D.source_state(repo)
                        large_path.write_bytes(body)
                        self.assertEqual(D.source_state(repo)["target_source_bytes"], fixture["target_source_bytes"])
                large_row["identity"] = prior_identity
                large_path.write_bytes(prior_body)
                fixture["target_source_bytes"] = sum(row["identity"]["bytes"] for row in fixture["targets"])
                self.assertEqual(D.source_state(repo), observed)

    def test_12_publisher_routes_and_identity_bounds(self):
        self.assertFalse(D.valid_pin(None))
        self.assertFalse(D.valid_pin({"bytes": True, "sha256": "a" * 64, "git_blob": "b" * 40}))
        with tempfile.TemporaryDirectory() as name:
            api = D.API(Path(name), "synthetic-token", lambda: None)
            for method, suffix in (("GET", "/actions/artifacts/1/zip"), ("GET", "/actions/caches"),
                                   ("POST", "/git/refs/heads/main"), ("DELETE", "/git/refs/heads/main")):
                with self.assertRaises(D.C.Stop):
                    api.request("forbidden", method, suffix)
        self.assertIsNone(D.C.NoRedirect().redirect_request(None, None, 302, "redirect", {}, "https://example.invalid"))
        git_logs = {"fresh-guard.log", "diagnostic-admit.log", "diagnostic-after.log"}
        self.assertTrue(git_logs.issubset(set(D.LARGE_ROLES)))
        self.assertTrue(git_logs.isdisjoint(set(D.SMALL_ROLES)))
        self.assertTrue(set(D.LARGE_ROLES).isdisjoint(set(D.SMALL_ROLES)))
        self.assertEqual(len(D.LARGE_ROLES), 15)
        self.assertEqual(D.FILE_LIMIT, 16 * 1024 * 1024)
        self.assertEqual(D.C.EVIDENCE_LIMIT, 128 * 1024 * 1024)
        # Three bounded raw Git streams become larger complete base64 phase records.
        raw = b"x" * D.SMALL_LIMIT
        result_line = b"P196_DIAGNOSTIC_GIT_V1 " + D.canonical({
            "event": "RESULT", "complete": True, "returncode": 0,
            "stdout": {"file_bytes": len(raw), "retained_identity": D.identity(raw),
                       "complete": True, "encoding": "base64",
                       "body": D.base64.b64encode(raw).decode("ascii")}})
        phase_log = result_line * 3
        self.assertGreater(len(result_line), D.SMALL_LIMIT)
        self.assertGreater(len(phase_log), D.SMALL_LIMIT)
        self.assertLess(len(phase_log), D.FILE_LIMIT)
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            self.assertEqual(D.publication_large_bodies(root), {})
            for role in sorted(git_logs):
                (root / role).write_bytes(phase_log)
            bodies = D.publication_large_bodies(root)
            self.assertEqual(set(bodies), git_logs)
            for role in sorted(git_logs):
                self.assertEqual(bodies[role], phase_log)
                self.assertEqual(D.identity(bodies[role]), D.identity(phase_log))
            with (root / "fresh-guard.log").open("wb") as handle:
                handle.truncate(D.FILE_LIMIT + 1)
            with self.assertRaises(D.C.Stop):
                D.publication_large_bodies(root)
        # Two whole POST/GET calls per body plus the six tree/commit/ref calls.
        self.assertEqual(2 * (len(D.LARGE_ROLES) + 2) + 6, 40)
        self.assertLessEqual(2 * (len(D.LARGE_ROLES) + 2) + 6, 48)

        # Execute only the fixed workflow's local frame emitter on owned files.
        # The existing audit hook prohibits any process or network attempt.
        workflow = (HERE.parent / ".github" / "workflows" / "diagnostic.yml").read_text()
        begin = "          # P196_AUTH_FAILURE_FRAMES_BEGIN\n"
        end = "          # P196_AUTH_FAILURE_FRAMES_END\n"
        self.assertEqual(workflow.count(begin), 1)
        self.assertEqual(workflow.count(end), 1)
        indented = workflow.split(begin, 1)[1].split(end, 1)[0]
        self.assertTrue(all(not line or line.startswith("          ") for line in indented.splitlines()))
        script = "\n".join(line[10:] if line else "" for line in indented.splitlines()) + "\n"
        prefix = "P196_TRANSDUCER_PROFILE_AUTH_FAILURE_V1 "
        optional = {"authorization.stdout", "authorization.stderr", "authorize-control-failure.json"}
        for variant, expected_exit in (("complete", 0), ("preflight-only", 0), ("missing-required", 1),
                                       ("symlink", 1), ("oversize", 1), ("credential", 1), ("invalid-token", 1)):
            with self.subTest(authorization_frames=variant), tempfile.TemporaryDirectory() as name:
                temp = Path(name)
                root = temp / D.OUTPUT_NAME
                root.mkdir()
                secret = "owned-synthetic-private-token-301"
                records = {"authorization-preflight.stdout": b"synthetic checked sources\n",
                           "authorization-preflight.stderr": b"",
                           "authorization-exit.json": D.canonical({"preflight_returncode": 0,
                               "authorization_command_executed": True, "authorization_returncode": 1,
                               "returncode": 1, "full_native_acceptance": False}),
                           "authorization.stdout": b"", "authorization.stderr": b"synthetic authorization failure\n",
                           "authorize-control-failure.json": D.canonical({"status": "FAILED",
                               "error": "synthetic invalid control", "full_native_acceptance": False})}
                if variant == "preflight-only":
                    for role in optional:
                        del records[role]
                    records["authorization-exit.json"] = D.canonical({"preflight_returncode": 1,
                        "authorization_command_executed": False, "authorization_returncode": None,
                        "returncode": 1, "full_native_acceptance": False})
                if variant == "missing-required":
                    del records["authorization-exit.json"]
                if variant == "credential":
                    records["authorization.stderr"] = secret.encode()
                for role, body in records.items():
                    (root / role).write_bytes(body)
                if variant == "symlink":
                    (root / "authorization.stderr").unlink()
                    (root / "authorization.stderr").symlink_to(root / "authorization.stdout")
                if variant == "oversize":
                    with (root / "authorization.stderr").open("wb") as handle:
                        handle.truncate(D.SMALL_LIMIT + 1)
                environment = {"RUNNER_TEMP": str(temp), "P196_EVIDENCE": str(root),
                               "GITHUB_TOKEN": "" if variant == "invalid-token" else secret,
                               "GITHUB_REPOSITORY": D.FIXED["repository"], "GITHUB_RUN_ATTEMPT": "1",
                               "GITHUB_RUN_ID": "999", "GITHUB_SHA": "c" * 40, "GITHUB_JOB": "synthetic",
                               "P196_SOURCE_MANIFEST": json.dumps(D.identity(b"synthetic manifest")),
                               "P196_BINDING": json.dumps(D.identity(b"synthetic binding"))}
                output = io.StringIO()
                with mock.patch.dict(os.environ, environment, clear=True), mock.patch.object(sys, "stdout", output):
                    with self.assertRaises(SystemExit) as exit_value:
                        exec(compile(script, "owned-workflow-auth-frame-fixture", "exec"), {})
                self.assertEqual(exit_value.exception.code, expected_exit)
                lines = output.getvalue().splitlines()
                self.assertEqual(len(lines), 6)
                self.assertTrue(all(line.startswith(prefix) for line in lines))
                frames = {frame["name"]: frame for frame in (json.loads(line[len(prefix):]) for line in lines)}
                self.assertEqual(len(frames), 6)
                self.assertNotIn(secret, output.getvalue())
                for role, frame in frames.items():
                    self.assertFalse(frame["native_acceptance"])
                    if frame["status"] == "COMPLETE":
                        decoded = D.base64.b64decode(frame["complete_body"], validate=True)
                        self.assertEqual(decoded, records[role])
                        self.assertEqual(frame["identity"], D.identity(records[role]))
                    else:
                        self.assertIsNone(frame["complete_body"])
                        self.assertIsNone(frame["identity"])
                if variant == "complete":
                    self.assertTrue(all(frame["status"] == "COMPLETE" for frame in frames.values()))
                elif variant == "preflight-only":
                    self.assertTrue(all(frames[role]["status"] == "ABSENT" for role in optional))
                elif variant == "missing-required":
                    self.assertEqual(frames["authorization-exit.json"]["status"], "ABSENT")
                elif variant == "invalid-token":
                    self.assertTrue(all(frame["status"] == "REJECTED" for frame in frames.values()))
                else:
                    self.assertEqual(frames["authorization.stderr"]["status"], "REJECTED")

    def test_13_real_profile_reader_with_owned_process_stubs(self):
        # Only the process, selector, descriptor reads and clock are stubs.
        # The real bounded reader, hashes, ordering and failure decisions run.
        for case in ("passed", "failed", "signal", "timeout", "spawn-failure", "overflow", "descendant"):
            with self.subTest(case=case):
                clock = [10.0]
                output = io.BytesIO()
                chunks = ([b"x" * 65536] * (D.FILE_LIMIT // 65536) + [b"z", b""]
                          if case == "overflow" else [b"compiler out\x00\xff\n", b"compiler stderr\n", b""])
                expected_code = 0 if case == "passed" else 1 if case == "failed" else -9 if case == "signal" else 0
                made, snapshots = [], []
                class Reader:
                    def fileno(self): return 987654
                    def close(self): pass
                class Process:
                    def __init__(self):
                        self.pid, self.stdout, self.returncode, self.kills = 43210, Reader(), None, 0
                    def poll(self):
                        if not chunks and self.returncode is None:
                            self.returncode = expected_code
                        return self.returncode
                    def wait(self, timeout):
                        if self.returncode is None:
                            self.returncode = expected_code
                        return self.returncode
                    def kill(self):
                        self.kills += 1
                        self.returncode = -9
                class Selector:
                    def __init__(self): self.active = False
                    def register(self, fileobj, event): self.active = True; self.fileobj = fileobj
                    def unregister(self, fileobj): self.active = False
                    def get_map(self): return {987654: True} if self.active else {}
                    def select(self, timeout):
                        if case == "descendant":
                            clock[0] += 1.0
                            return []
                        return [(SimpleNamespace(fd=987654, fileobj=self.fileobj), 1)] if self.active else []
                    def close(self): self.active = False
                def launch(argv, *, cwd, stdin, stdout, stderr, start_new_session):
                    self.assertEqual(argv, D.FIXED["project_commands"][0]["argv"])
                    self.assertEqual(cwd, "/synthetic/repository/lean")
                    self.assertEqual(stdin, D.subprocess.DEVNULL)
                    self.assertEqual(stdout, D.subprocess.PIPE)
                    self.assertEqual(stderr, D.subprocess.STDOUT)
                    self.assertIs(start_new_session, False)
                    if case == "spawn-failure":
                        raise OSError("owned synthetic launch failure")
                    process = Process(); made.append(process)
                    if case == "timeout":
                        clock[0] = 1001.0
                    elif case == "descendant":
                        process.returncode = 0
                    return process
                def read(fd, size):
                    self.assertEqual(fd, 987654)
                    self.assertLessEqual(size, 65536)
                    block = chunks.pop(0)
                    if len(block) > size:
                        chunks.insert(0, block[size:])
                        block = block[:size]
                    return block
                item = clone(D.FIXED["project_commands"][0])
                stream = {"bytes": 0, "digest": D.hashlib.sha256()}
                def save(): snapshots.append(clone(item))
                with mock.patch.object(D.subprocess, "Popen", side_effect=launch) as popen, \
                     mock.patch.object(D.selectors, "DefaultSelector", Selector), \
                     mock.patch.object(D.os, "set_blocking"), mock.patch.object(D.os, "read", side_effect=read), \
                     mock.patch.object(D.time, "monotonic", side_effect=lambda: clock[0]), \
                     mock.patch.object(D.sys, "stdout", SimpleNamespace(buffer=output)):
                    code = D.profile_command(Path("/synthetic/repository"), D.FIXED["project_commands"][0],
                                             item, 1000.0, stream, save)
                popen.assert_called_once()
                retained = output.getvalue()
                self.assertEqual(stream["bytes"], len(retained))
                self.assertEqual(stream["digest"].hexdigest(), D.identity(retained)["sha256"])
                self.assertEqual(item["stream_bytes"], len(retained))
                self.assertEqual(item["stream_sha256"], D.identity(retained)["sha256"])
                self.assertEqual(item["shared_deadline_monotonic"], 1000.0)
                self.assertEqual(item["remaining_seconds_at_start"], 990.0)
                self.assertGreaterEqual(len(snapshots), 2)
                if case in ("passed", "failed", "signal"):
                    self.assertEqual(retained, b"compiler out\x00\xff\ncompiler stderr\n")
                    self.assertTrue(item["stream_complete"])
                    self.assertTrue(item["eof"])
                    self.assertEqual(item["returncode"], expected_code)
                    self.assertEqual(code, 0 if case == "passed" else 1 if case == "failed" else 137)
                else:
                    self.assertNotEqual(code, 0)
                    self.assertFalse(item["stream_complete"])
                if case == "overflow":
                    self.assertEqual(code, 74)
                    self.assertEqual(len(retained), D.FILE_LIMIT)
                    self.assertEqual(item["observed_bytes"], D.FILE_LIMIT + 1)
                    self.assertEqual(D.base64.b64decode(item["overflow_probe_base64"], validate=True), b"z")
                    self.assertEqual(item["observed_sha256"], D.identity(retained + b"z")["sha256"])
                    self.assertEqual(made[0].kills, 1)
                elif case == "timeout":
                    self.assertEqual(code, 124)
                    self.assertEqual(made[0].kills, 1)
                elif case == "spawn-failure":
                    self.assertIsNone(item["pid"])
                    self.assertIsNone(item["returncode"])
                elif case == "descendant":
                    self.assertIn("Descendant retained", str(item["error"]))
        self.assertEqual(FORBIDDEN_ATTEMPTS, [])

    def test_14_real_two_command_driver_shared_deadline_and_skip(self):
        for case in ("passed", "dependency-failed", "target-failed", "deadline-before-target"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as name:
                temp = Path(name); root, repo = temp / "evidence", temp / "repository"
                root.mkdir(); (repo / "lean").mkdir(parents=True)
                binding = D.identity(b"owned synthetic binding")
                bound = {"binding": binding, "authority_expires_at": "2099-01-01T00:00:00Z"}
                admission = {"binding": binding, "argv": D.profile_driver_argv(),
                             "project_commands": D.FIXED["project_commands"], "empty_at_command_admission": True}
                (root / "diagnostic-admission.json").write_bytes(D.canonical(admission))
                clock, calls, sink = [100.0], [], io.BytesIO()
                def command(actual_repo, row, item, deadline, stream, save):
                    self.assertEqual(actual_repo, repo)
                    self.assertEqual(deadline, 1330.0)
                    calls.append((row["index"], deadline))
                    started = clock[0]
                    body = (row["role"] + "\n").encode()
                    kept, probe = D.profile_forward(body, stream, sink)
                    self.assertFalse(probe)
                    code = 1 if (case == "dependency-failed" and row["index"] == 1) or (
                        case == "target-failed" and row["index"] == 2) else 0
                    item.update(status="PASSED" if code == 0 else "FAILED",
                                started_at="2026-01-01T00:00:00Z", started_monotonic=started,
                                shared_deadline_monotonic=deadline,
                                remaining_seconds_at_start=deadline - started,
                                stream_offset=stream["bytes"] - len(kept), stream_bytes=len(kept),
                                stream_sha256=D.identity(kept)["sha256"], observed_bytes=len(kept),
                                observed_sha256=D.identity(kept)["sha256"], eof=True, error=None,
                                overflow_probe_base64=None, stream_complete=True,
                                returncode=code, pid=1234 + row["index"], driver_exit_code=code)
                    clock[0] = deadline if case == "deadline-before-target" else clock[0] + 10.0
                    save()
                    return code
                with mock.patch.object(D.time, "monotonic", side_effect=lambda: clock[0]), \
                     mock.patch.object(D, "fresh_prerequisite", return_value=D.identity(b"owned empty census")) as fresh, \
                     mock.patch.object(D, "runtime_admission", return_value={}), \
                     mock.patch.object(D, "profile_command", side_effect=command):
                    code = D.profile_run(root, repo, bound)
                fresh.assert_called_once_with(root, repo)
                value = json.loads((root / "profile-execution.json").read_bytes())
                self.assertEqual(value["shared_deadline_monotonic"], 1330.0)
                self.assertEqual(value["timeout_seconds"], 1230)
                self.assertFalse(value["per_command_budget_reset"])
                self.assertTrue(value["native_processes_inherit_outer_session"])
                self.assertEqual(value["stream"]["bytes"], len(sink.getvalue()))
                self.assertEqual(value["stream"]["sha256"], D.identity(sink.getvalue())["sha256"])
                if case == "passed":
                    self.assertEqual(code, 0); self.assertTrue(value["both_commands_succeeded"])
                    self.assertEqual(calls, [(1, 1330.0), (2, 1330.0)])
                elif case == "dependency-failed":
                    self.assertEqual(code, 1); self.assertEqual(calls, [(1, 1330.0)])
                    self.assertEqual(value["commands"][1]["status"], "SKIPPED_AFTER_DEPENDENCY_FAILURE")
                elif case == "target-failed":
                    self.assertEqual(code, 1); self.assertEqual(calls, [(1, 1330.0), (2, 1330.0)])
                else:
                    self.assertEqual(code, 124); self.assertEqual(calls, [(1, 1330.0)])
                    self.assertEqual(value["commands"][1]["status"], "TIMED_OUT_BEFORE_START")
                if case != "passed":
                    self.assertFalse(value["both_commands_succeeded"])
                self.assertEqual(FORBIDDEN_ATTEMPTS, [])

    def test_15_profile_receipt_binding_and_no_false_success(self):
        binding = D.identity(b"owned synthetic binding")
        bodies = [b"dependency output\n", b"profiled target output\n"]
        log = b"".join(bodies)
        rows, offset = [], 0
        for index, (fixed, body) in enumerate(zip(D.FIXED["project_commands"], bodies)):
            row = clone(fixed)
            row.update(status="PASSED", started_at="2026-01-01T00:00:00Z",
                       started_monotonic=100.0 + index * 10, shared_deadline_monotonic=1330.0,
                       remaining_seconds_at_start=1230.0 - index * 10,
                       stream_offset=offset, stream_bytes=len(body),
                       stream_sha256=D.identity(body)["sha256"], observed_bytes=len(body),
                       observed_sha256=D.identity(body)["sha256"], stream_complete=True,
                       eof=True, error=None, overflow_probe_base64=None, pid=index + 1,
                       returncode=0, driver_exit_code=0)
            offset += len(body); rows.append(row)
        value = {"schema": D.SCHEMA + ".profile-execution.v1", "binding": binding,
                 "candidate_commit": D.FIXED["candidate_commit"], "candidate_tree": D.FIXED["candidate_tree"],
                 "cwd": "/synthetic/lean", "timeout_seconds": 1230, "max_project_commands": 2,
                 "per_command_budget_reset": False, "outer971_deadline_authoritative": True,
                 "native_processes_inherit_outer_session": True,
                 "started_monotonic": 100.0, "shared_deadline_monotonic": 1330.0,
                 "commands": rows, "status": "PASSED", "driver_exit_code": 0,
                 "both_commands_succeeded": True,
                 "stream": {"bytes": len(log), "sha256": D.identity(log)["sha256"],
                            "complete": True, "overflow": False, "limit_bytes": D.FILE_LIMIT}}
        bound = {"binding": binding}
        phase = {"status": "passed", "runner_exit_code": 0}
        good = D.profile_receipt_exact(value, log, phase, bound, "/synthetic/lean")
        self.assertTrue(good["diagnostic_compile_success"])
        self.assertTrue(good["complete_native_output"])
        outer_timeout = D.profile_receipt_exact(value, log, {"status": "timed-out", "runner_exit_code": 124},
                                                bound, "/synthetic/lean")
        self.assertFalse(outer_timeout["diagnostic_compile_success"])
        for mutation in ("reset", "argv", "offset", "hash", "false-eof", "failed-dependency",
                         "wrong-binding", "fake-success"):
            bad = clone(value)
            if mutation == "reset":
                bad["commands"][1]["shared_deadline_monotonic"] += 1230
            elif mutation == "argv":
                bad["commands"][1]["argv"].append("-j8")
            elif mutation == "offset":
                bad["commands"][1]["stream_offset"] += 1
            elif mutation == "hash":
                bad["stream"]["sha256"] = "0" * 64
            elif mutation == "false-eof":
                bad["commands"][0]["eof"] = False
            elif mutation == "failed-dependency":
                bad["commands"][0].update(status="FAILED", returncode=1)
            elif mutation == "wrong-binding":
                bad["binding"] = D.identity(b"unapproved binding")
            else:
                bad["both_commands_succeeded"] = False
            with self.subTest(mutation=mutation), self.assertRaises(D.C.Stop):
                D.profile_receipt_exact(bad, log, phase, bound, "/synthetic/lean")
        with self.assertRaises(D.C.Stop):
            D.profile_receipt_exact(value, log[:-1], phase, bound, "/synthetic/lean")
        pending = clone(value)
        partial = bodies[0][:3]
        pending.update(status="RUNNING", driver_exit_code=None, both_commands_succeeded=False)
        pending["commands"][0].update(status="RUNNING", returncode=None, stream_complete=False, eof=False,
                                      stream_bytes=len(partial), stream_sha256=D.identity(partial)["sha256"])
        pending["commands"][1] = {**clone(D.FIXED["project_commands"][1]), "status": "NOT_STARTED",
                                  "pid": None, "returncode": None}
        pending["stream"].update(bytes=len(partial), sha256=D.identity(partial)["sha256"], complete=False)
        incomplete = D.profile_receipt_exact(pending, bodies[0], {"status": "timed-out", "runner_exit_code": 124},
                                             bound, "/synthetic/lean")
        self.assertFalse(incomplete["complete_execution_record"])
        self.assertFalse(incomplete["complete_native_output"])
        self.assertFalse(incomplete["diagnostic_compile_success"])
        with self.assertRaises(D.C.Stop):
            D.profile_receipt_exact(pending, bodies[0], phase, bound, "/synthetic/lean")

    def test_16_profile_output_bound_and_interpreter_binding(self):
        stream = {"bytes": 0, "digest": D.hashlib.sha256()}
        sink = io.BytesIO()
        block = b"x" * 65536
        for _ in range(D.FILE_LIMIT // len(block)):
            kept, probe = D.profile_forward(block, stream, sink)
            self.assertEqual(kept, block); self.assertFalse(probe)
        self.assertEqual(len(sink.getvalue()), D.FILE_LIMIT)
        kept, probe = D.profile_forward(b"z", stream, sink)
        self.assertEqual(kept, b""); self.assertEqual(probe, b"z")
        self.assertEqual(stream["bytes"], D.FILE_LIMIT)
        self.assertEqual(stream["digest"].hexdigest(), D.identity(sink.getvalue())["sha256"])
        with self.assertRaises(D.C.Stop):
            D.profile_forward(b"x" * 65537, stream, sink)
        class ShortWriter:
            def write(self, body): return max(0, len(body) - 1)
            def flush(self): pass
        with self.assertRaises(D.C.Stop):
            D.profile_forward(b"abc", {"bytes": 0, "digest": D.hashlib.sha256()}, ShortWriter())
        expected = str(Path(sys.executable).resolve())
        with mock.patch.dict(os.environ, {"P196_PYTHON": expected}):
            self.assertEqual(D.profile_driver_argv(), [expected, "-I", "-B", str(HERE / "diagnostic.py"), "profile"])
        for wrong in ("python3", "/synthetic/nonexistent-python"):
            with mock.patch.dict(os.environ, {"P196_PYTHON": wrong}), self.assertRaises(D.C.Stop):
                D.profile_driver_argv()
        wrapper = D.P.compiler_wrapper_bytes(Path("/P196_SOURCE_BOUND_NATIVE_LEAN"))
        for token in (b"--profile", b"--stats", b"D|o|i|b|c|C|t|R|M|T|p|E|s", b' -j1 "$@"'):
            self.assertIn(token, wrapper)
        self.assertEqual(D.FIXED["profiler_flags"], ["--profile", "-Dprofiler.threshold=0", "--stats"])
        self.assertEqual(D.FILE_LIMIT, 16777216)
        self.assertEqual(D.C.EVIDENCE_LIMIT, 134217728)
        self.assertEqual(FORBIDDEN_ATTEMPTS, [])

if __name__ == "__main__":
    D.C.begin_limits(45)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(DiagnosticTests)
    names = [test.id() for test in suite]
    if len(names) != D.TEST_COUNT:
        raise SystemExit("exact diagnostic test count")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    value = {"schema": D.SCHEMA + ".tests.v1", "tests_run": result.testsRun,
             "successful": result.wasSuccessful() and result.testsRun == D.TEST_COUNT and not FORBIDDEN_ATTEMPTS,
             "failures": len(result.failures), "errors": len(result.errors), "skipped": len(result.skipped),
             "expected_failures": len(result.expectedFailures), "unexpected_successes": len(result.unexpectedSuccesses),
             "test_names": names, "forbidden_attempts": FORBIDDEN_ATTEMPTS,
             "fixture_boundary": "In-process audit hook; not an OS sandbox.",
             "native_invocations": 0, "network_requests": 0, "cache_requests": 0,
             "tested_sources": {n: D.identity((HERE / n).read_bytes()) for n in ("diagnostic.py", "test_diagnostic.py")}}
    D.write_new(Path(os.environ["RUNNER_TEMP"]) / D.OUTPUT_NAME, "tests.json", D.canonical(value))
    raise SystemExit(0 if value["successful"] and not result.skipped and not result.expectedFailures
                     and not result.unexpectedSuccesses else 1)
