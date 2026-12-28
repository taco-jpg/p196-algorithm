#!/usr/bin/env python3
"""12 synthetic boundary tests; no native, Git, cache or HTTP invocation."""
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

def inspector():
    pin = D.identity(b"synthetic")
    marker = {"bytes": D.FIXED["cache_marker"]["bytes"],
              "sha256": D.FIXED["cache_marker"]["sha256"], "git_blob": "a" * 40}
    return {"source_manifest": D.INSPECTOR_MANIFEST_PIN, "controller_commit": D.FIXED["inspector_controller"],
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
                      "issuer_agent": 301, "assembly_fence": 19, "transport_fence": 21, "subject": subject,
                      "max_runs": 1, "max_attempt": 1, "max_project_commands": 1,
                      "source_approval": pins["source"], "input_approval": pins["input"],
                      "assembly_task": "synthetic-assembly", "transport_task": "synthetic-transport",
                      "issued_at": "2026-01-01T00:00:00Z", "expires_at": "2026-01-01T01:00:00Z"}}
    for name, original, fence, schema, task in (
            ("lease", "lease_original", 19, "p196.root.assembly-lease-evidence.v1", "assembly_task"),
            ("transport_lease", "transport_lease_original", 21, "p196.root.transport-lease-evidence.v1", "transport_task")):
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
        self.assertEqual(D.FIXED["expected_parent"], "2993b2191631d1441f06b840ccbdddd5ec7cfbe7")
        self.assertEqual(D.FIXED["inspector_controller"], "e198e3687e0afad47b595145356e8d732c9b95c6")
        self.assertFalse(D.FIXED["full_native_acceptance"])
        self.assertFalse(D.FIXED["git_source_read"]["preload_index"])
        self.assertEqual(D.FIXED["custody_branch"], "maintenance/full521610-shortboundary-diagnostic-data301-f19-f21-r4")

        # Actual controller files, not a pin copied from the helper under test.
        manifest_raw = (HERE / "source-manifest.json").read_bytes()
        manifest = json.loads(manifest_raw)
        actual = D.identity(raw)
        self.assertEqual(manifest["files"]["diagnostic-target.json"], actual)
        self.assertEqual(D.target_binding(HERE, manifest), actual)
        stale = {"bytes": 5251,
                 "sha256": "23e4756c6ac087de82981440fde068fba397dc643b54664bd4441c28bd2a26bb",
                 "git_blob": "96703972bae46e61c83f5d58eeba46aaf6ef4a15"}
        with mock.patch.object(D, "TARGET_PIN", stale), self.assertRaises(D.C.Stop):
            D.target_binding(HERE, manifest)
        wrong_manifest = clone(manifest)
        wrong_manifest["files"]["diagnostic-target.json"] = stale
        with self.assertRaises(D.C.Stop):
            D.target_binding(HERE, wrong_manifest)
        wrong_value = clone(D.FIXED)
        wrong_value["expected_parent"] = "e" * 40
        with mock.patch.object(D, "FIXED", wrong_value), self.assertRaises(D.C.Stop):
            D.target_binding(HERE, manifest)
        with tempfile.TemporaryDirectory() as name:
            copied = Path(name)
            (copied / "diagnostic-target.json").write_bytes(raw)
            self.assertEqual(D.target_binding(copied, manifest), actual)
            (copied / "diagnostic-target.json").write_bytes(raw + b"\n")
            with self.assertRaises(D.C.Stop):
                D.target_binding(copied, manifest)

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
        self.assertNotEqual(D.FIXED["expected_parent"], D.FIXED["inspector_controller"])
        for wrong in ("5a3d55c3edcbc1206d1c7baba533fd046d1df6b3",
                      "8bb5e801e3015b9b642e61f429f04084681c60e0",
                      "eba65adf85954991639e9c32663fa94085bc5bc4",
                      D.FIXED["expected_parent"], "b" * 40):
            value = inspector()
            value["controller_commit"] = wrong
            with self.assertRaises(D.C.Stop):
                D.accepted_inspector(value)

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

        for wrong in (D.FIXED["inspector_controller"],
                      "eba65adf85954991639e9c32663fa94085bc5bc4",
                      "8bb5e801e3015b9b642e61f429f04084681c60e0",
                      "5a3d55c3edcbc1206d1c7baba533fd046d1df6b3", "b" * 40):
            with self.assertRaises(D.C.Stop):
                D.context(env, {**event, "before": wrong}, wrong)

    def test_07_complete_approval_fixture(self):
        docs, pins, manifest = controls()
        actual, _ = D.approvals(docs, pins, manifest, D.C.instant("2026-01-01T00:01:00Z"))
        self.assertEqual(actual, inspector())

    def test_08_stale_fences_and_multiple_commands_rejected(self):
        for key, value in (("assembly_fence", 17), ("transport_fence", 19), ("assembly_fence", 18), ("transport_fence", 20), ("max_project_commands", 18), ("max_attempt", 2)):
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
                    exact.assert_called_once_with(b"synthetic target", D.FIXED["source_identity"])
            self.assertEqual(checked.call_args_list, expected_calls)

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
        git_logs = {"cache-guard.log", "diagnostic-admit.log", "diagnostic-after.log"}
        self.assertTrue(git_logs.issubset(set(D.LARGE_ROLES)))
        self.assertTrue(git_logs.isdisjoint(set(D.SMALL_ROLES)))
        self.assertTrue(set(D.LARGE_ROLES).isdisjoint(set(D.SMALL_ROLES)))
        self.assertEqual(len(D.LARGE_ROLES), 12)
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
            with (root / "cache-guard.log").open("wb") as handle:
                handle.truncate(D.FILE_LIMIT + 1)
            with self.assertRaises(D.C.Stop):
                D.publication_large_bodies(root)
        # Two whole POST/GET calls per body plus the six tree/commit/ref calls.
        self.assertEqual(2 * (len(D.LARGE_ROLES) + 2) + 6, 34)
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
        prefix = "P196_SINGLE_TARGET_AUTH_FAILURE_V1 "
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
