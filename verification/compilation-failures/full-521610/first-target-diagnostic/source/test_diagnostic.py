#!/usr/bin/env python3
"""12 synthetic boundary tests; no native, Git, cache or HTTP invocation."""
import importlib.util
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

def inspector():
    pin = D.identity(b"synthetic")
    marker = {"bytes": D.FIXED["cache_marker"]["bytes"],
              "sha256": D.FIXED["cache_marker"]["sha256"], "git_blob": "a" * 40}
    return {"source_manifest": D.INSPECTOR_MANIFEST_PIN, "controller_commit": "b" * 40,
            "data_commit": "c" * 40, "data_tree": "d" * 40, "root_acceptance": pin,
            "independent_acceptance": pin, "marker": marker, "census": pin,
            "runtime_binding": D.FIXED["runtime_binding_identity"], "ledger": None}

def controls():
    manifest = D.identity(b"synthetic source manifest")
    pins = {name: D.identity(name.encode()) for name in D.PIN_FIELDS}
    admitted = inspector()
    subject = D.fixed_subject(manifest, pins["source"], admitted)
    docs = {
        "source": {"schema": D.SCHEMA + ".source-approval.v1", "status": "APPROVED_SOURCE_ONLY",
                   "issuer_agent": 301, "actual_complete_source_read": True,
                   "subject": {"source_manifest": manifest, "scope": D.FIXED["scope"]}},
        "input": {"schema": D.SCHEMA + ".input-approval.v1", "status": "APPROVED_EXACT_ONE_TARGET_DIAGNOSTIC_INPUT",
                  "issuer_agent": 301, "subject": subject, "accepted_current_inspector": admitted,
                  "safe_to_publish_complete_diagnostic_data": True},
        "authority": {"schema": D.SCHEMA + ".authority.v1", "status": "AUTHORIZED_SINGLE_DIAGNOSTIC_ATTEMPT",
                      "issuer_agent": 301, "assembly_fence": 18, "transport_fence": 20, "subject": subject,
                      "max_runs": 1, "max_attempt": 1, "max_project_commands": 1,
                      "source_approval": pins["source"], "input_approval": pins["input"],
                      "assembly_task": "synthetic-assembly", "transport_task": "synthetic-transport",
                      "issued_at": "2026-01-01T00:00:00Z", "expires_at": "2026-01-01T01:00:00Z"}}
    for name, original, fence, schema, task in (
            ("lease", "lease_original", 18, "p196.root.assembly-lease-evidence.v1", "assembly_task"),
            ("transport_lease", "transport_lease_original", 20, "p196.root.transport-lease-evidence.v1", "transport_task")):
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
        self.assertEqual(D.FIXED["argv"], ["lake", "build", "+P196.Prefixes.Decimal196.Prefix739.SevenColumnReview.ShortBoundary"])
        self.assertEqual(D.FIXED["phase_timeout_seconds"], 1230)
        self.assertIsNone(D.FIXED["expected_parent"])
        self.assertFalse(D.FIXED["full_native_acceptance"])

    def test_02_complete_current_inspector(self):
        value = inspector()
        self.assertEqual(D.accepted_inspector(value), value)
        value["ledger"] = D.identity(b"synthetic ledger")
        self.assertEqual(D.accepted_inspector(value), value)

    def test_03_null_or_incomplete_inspector_rejected(self):
        for value in (None, {}, {**inspector(), "census": None}, {**inspector(), "extra": True}):
            with self.assertRaises(D.C.Stop):
                D.accepted_inspector(value)

    def test_04_wrong_marker_runtime_or_source_rejected(self):
        for name in ("marker", "runtime_binding", "source_manifest"):
            value = inspector()
            value[name] = D.identity(b"wrong")
            with self.assertRaises(D.C.Stop):
                D.accepted_inspector(value)

    def test_05_old_donor_is_not_current_parent(self):
        value = inspector()
        value["controller_commit"] = "5a3d55c3edcbc1206d1c7baba533fd046d1df6b3"
        with self.assertRaises(D.C.Stop):
            D.accepted_inspector(value)

    def test_06_exact_context_and_rejected_transitions(self):
        env = {"GITHUB_ACTIONS": "true", "GITHUB_EVENT_NAME": "push", "GITHUB_REPOSITORY": D.FIXED["repository"],
               "GITHUB_REF": D.FIXED["ref"], "GITHUB_RUN_ATTEMPT": "1", "GITHUB_ACTOR_ID": D.FIXED["actor_id"],
               "GITHUB_RUN_ID": "999", "GITHUB_SHA": "c" * 40}
        event = {"ref": D.FIXED["ref"], "before": "b" * 40, "after": "c" * 40,
                 "created": False, "deleted": False, "forced": False}
        self.assertEqual(D.context(env, event, "b" * 40)["GITHUB_SHA"], "c" * 40)
        for key, value in (("created", True), ("forced", True), ("deleted", True), ("before", "e" * 40)):
            with self.assertRaises(D.C.Stop):
                D.context(env, {**event, key: value}, "b" * 40)
        with self.assertRaises(D.C.Stop):
            D.context({**env, "GITHUB_RUN_ATTEMPT": "2"}, event, "b" * 40)

    def test_07_complete_approval_fixture(self):
        docs, pins, manifest = controls()
        actual, _ = D.approvals(docs, pins, manifest, D.C.instant("2026-01-01T00:01:00Z"))
        self.assertEqual(actual, inspector())

    def test_08_stale_fences_and_multiple_commands_rejected(self):
        for key, value in (("assembly_fence", 17), ("transport_fence", 19), ("max_project_commands", 18), ("max_attempt", 2)):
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
                (evidence / "cache-admission.json").write_bytes(
                    D.canonical({"status": "EXACT_ACCEPTED_CACHE_RETAINED"}))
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
                     mock.patch.object(D, "prepared_compiler_matches", return_value=compiler):
                    returncode = D.compiler_setup(evidence, repo)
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
        phase = {"phase": D.FIXED["phase"], "argv": D.FIXED["argv"], "argv_exact": True,
                 "cwd": "/synthetic/lean", "timeout_seconds": 1230, "status": "failed", "runner_exit_code": 1,
                 "log": {"bytes": pin["bytes"], "sha256": pin["sha256"], "stream_bytes": pin["bytes"],
                         "stream_sha256": pin["sha256"], "file_fsync_succeeded": True, "finalization": "completed"}}
        self.assertEqual(D.diagnostic_phase_exact(phase, body, "/synthetic/lean"), pin)
        for changed in ({**phase, "argv": ["lake", "build"]}, {**phase, "timeout_seconds": 18480}):
            with self.assertRaises(D.C.Stop):
                D.diagnostic_phase_exact(changed, body, "/synthetic/lean")
        with self.assertRaises(D.C.Stop):
            D.diagnostic_phase_exact(phase, body[:-1], "/synthetic/lean")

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
