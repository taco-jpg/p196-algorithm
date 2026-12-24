#!/usr/bin/env python3
"""Synthetic CI helper tests. No Lean compiler or checker is executed."""
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

import prepare_runtime as runtime


HERE = Path(__file__).resolve().parent


class PhaseTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="p196-phase-test-")
        self.directory = Path(self.temporary.name)
        self.evidence = self.directory / "evidence"

    def tearDown(self):
        self.temporary.cleanup()

    def invoke(self, command, *, phase="sample", timeout=None, env=None):
        args = [sys.executable, str(HERE / "run_phase.py"), "--evidence-dir", str(self.evidence)]
        if timeout is not None:
            args += ["--timeout", str(timeout)]
        args += [phase, "--", *command]
        return subprocess.run(args, cwd=self.directory, capture_output=True,
                              env=env, timeout=10)

    def receipt(self, phase="sample"):
        return json.loads((self.evidence / (phase + ".json")).read_text())

    def test_raw_merged_bytes_and_forwarding(self):
        result = self.invoke([sys.executable, "-c", "import os; os.write(1,b'\\x00\\xffout\\n'); os.write(2,b'err\\n')"])
        self.assertEqual(result.returncode, 0, result.stderr)
        raw = (self.evidence / "sample.log").read_bytes()
        self.assertEqual(raw, b"\x00\xffout\nerr\n")
        self.assertEqual(result.stdout, raw)
        receipt = self.receipt()
        self.assertEqual(receipt["status"], "passed")
        self.assertEqual(receipt["log"]["sha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(receipt["log"]["bytes"], len(raw))
        self.assertEqual(receipt["native_acceptance"], "not-assessed")

    def test_original_nonzero_exit(self):
        result = self.invoke([sys.executable, "-c", "import sys; print('original failure'); sys.exit(7)"])
        self.assertEqual(result.returncode, 7)
        self.assertEqual(self.receipt()["returncode"], 7)
        self.assertEqual(self.receipt()["status"], "failed")

    def test_started_receipt_exists_before_child(self):
        code = "import json,sys; d=json.load(open(sys.argv[1])); assert d['status']=='running'; print('started first')"
        result = self.invoke([sys.executable, "-c", code, str(self.evidence / "sample.json")])
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_optional_wall_timeout_retains_raw_prefix(self):
        result = self.invoke([sys.executable, "-c", "import os,time; os.write(1,b'prefix\\n'); time.sleep(3)"], timeout=0.3)
        self.assertEqual(result.returncode, 124)
        self.assertEqual(self.receipt()["status"], "timed-out")
        self.assertEqual(self.receipt()["returncode"], -signal.SIGKILL)
        self.assertEqual((self.evidence / "sample.log").read_bytes(), b"prefix\n")

    def test_no_default_whole_gate_timeout(self):
        result = self.invoke([sys.executable, "-c", "import time; time.sleep(.1)"])
        self.assertEqual(result.returncode, 0)
        self.assertIsNone(self.receipt()["timeout_seconds"])

    def test_failed_executable_start_is_retained(self):
        result = self.invoke([str(self.directory / "does-not-exist")])
        self.assertEqual(result.returncode, 127)
        self.assertEqual(self.receipt()["status"], "failed-to-start")

    def test_prior_failure_is_never_overwritten(self):
        first = self.invoke([sys.executable, "-c", "raise SystemExit(9)"])
        self.assertEqual(first.returncode, 9)
        original = (self.evidence / "sample.json").read_bytes()
        second = self.invoke([sys.executable, "-c", "print('replacement')"])
        self.assertEqual(second.returncode, 64)
        self.assertEqual((self.evidence / "sample.json").read_bytes(), original)
        self.assertNotIn(b"replacement", (self.evidence / "sample.log").read_bytes())

    def test_secret_flag_rejects_before_execution(self):
        result = self.invoke([sys.executable, "--token", "private-token-value"])
        self.assertEqual(result.returncode, 64)
        receipt = self.receipt()
        self.assertEqual(receipt["status"], "rejected-secret-argv")
        self.assertNotIn("private-token-value", json.dumps(receipt))
        self.assertFalse((self.evidence / "sample.log").exists())

    def test_environment_secret_is_not_dumped(self):
        env = dict(os.environ, GITHUB_TOKEN="sample-private-value-12345", GITHUB_RUN_ID="123")
        result = self.invoke([sys.executable, "-c", "print('safe')"], env=env)
        self.assertEqual(result.returncode, 0)
        receipt = self.receipt()
        self.assertEqual(receipt["run"]["GITHUB_RUN_ID"], "123")
        self.assertNotIn("sample-private-value-12345", json.dumps(receipt))
        self.assertNotIn("GITHUB_TOKEN", json.dumps(receipt))

    def test_secret_environment_value_in_argv_is_rejected(self):
        env = dict(os.environ, GITHUB_TOKEN="sample-private-value-12345")
        result = self.invoke([sys.executable, "-c", "print('sample-private-value-12345')"], env=env)
        self.assertEqual(result.returncode, 64)
        self.assertNotIn("sample-private-value-12345", (self.evidence / "sample.json").read_text())

    def test_authorization_header_argument_is_rejected(self):
        result = self.invoke([sys.executable, "-H", "Authorization: Bearer private-value"])
        self.assertEqual(result.returncode, 64)
        self.assertNotIn("private-value", (self.evidence / "sample.json").read_text())

    def test_signal_never_becomes_pass(self):
        args = [sys.executable, str(HERE / "run_phase.py"), "--evidence-dir", str(self.evidence),
                "signal", "--", sys.executable, "-c", "import time; time.sleep(30)"]
        process = subprocess.Popen(args, cwd=self.directory, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        try:
            deadline = time.monotonic() + 3
            while time.monotonic() < deadline:
                path = self.evidence / "signal.json"
                if path.exists() and json.loads(path.read_text()).get("pid"):
                    break
                time.sleep(0.02)
            else:
                self.fail("Child did not start")
            process.send_signal(signal.SIGTERM)
            process.communicate(timeout=5)
            self.assertEqual(process.returncode, 143)
            self.assertEqual(self.receipt("signal")["status"], "interrupted")
        finally:
            if process.poll() is None:
                process.kill()
                process.communicate()

    def test_remaining_background_child_is_not_a_pass(self):
        code = "import subprocess,sys; subprocess.Popen([sys.executable,'-c','import time; time.sleep(30)'])"
        result = self.invoke([sys.executable, "-c", code])
        self.assertEqual(result.returncode, 70)
        self.assertEqual(self.receipt()["status"], "incomplete-descendants")

    def test_path_traversal_phase_is_rejected(self):
        result = self.invoke([sys.executable, "-c", "print('no')"], phase="../bad")
        self.assertEqual(result.returncode, 64)
        self.assertFalse((self.directory / "bad.json").exists())


class FakeTools:
    def __init__(self, directory):
        self.directory = directory
        self.repo = directory / "repo"
        (self.repo / "lean").mkdir(parents=True)
        (self.repo / "lean/lean-toolchain").write_text(runtime.TOOLCHAIN + "\n")
        (self.repo / "tools").mkdir()
        (self.repo / "tools/verify.py").write_bytes(b"synthetic verifier source; not executed\n")
        self.runner_temp = directory / "runner"
        self.runner_temp.mkdir()
        self.evidence = self.runner_temp / "evidence"
        self.elan_home = directory / "elan"
        self.compiler = self.elan_home / "toolchains/leanprover--lean4---v4.19.0/bin/lean"
        self.compiler.parent.mkdir(parents=True)
        self.native_bytes = b"\x7fELFsynthetic-native-placeholder-not-executed"
        self.compiler.write_bytes(self.native_bytes)
        self.compiler.chmod(0o755)
        self.env = {"GITHUB_ACTIONS": "true", "RUNNER_TEMP": str(self.runner_temp), "ELAN_HOME": str(self.elan_home)}
        self.calls = []
        self.wrong_lean_commit = False
        self.wrong_commit = False
        self.dirty = False
        self.tamper = False
        self.fail_build = False

    def run(self, argv, *, cwd, timeout, env):
        self.calls.append(argv)
        receipt = json.loads((self.evidence / "runtime-preparation.json").read_text())
        assert receipt["status"] == "preparing"
        assert receipt["commands"][-1]["status"] == "running"
        if argv[:3] == ["elan", "toolchain", "install"]:
            return b"synthetic installation\n"
        if argv[:2] == ["elan", "which"]:
            return (str(self.compiler) + "\n").encode()
        if argv[0] == str(self.compiler):
            if argv[1] == "--version":
                return ("Lean (version 4.19.0, synthetic, commit " + runtime.LEAN_COMMIT[:12] + ", Release)\n").encode()
            if argv[1] == "--githash":
                return (("0" * 40 if self.wrong_lean_commit else runtime.LEAN_COMMIT) + "\n").encode()
        if argv[:2] == ["git", "clone"]:
            self.checker = Path(argv[-1])
            self.checker.mkdir()
            (self.checker / "lean-toolchain").write_text(runtime.TOOLCHAIN + "\n")
            return b"synthetic clone\n"
        if argv[:2] == ["git", "rev-parse"]:
            return (("0" * 40 if self.wrong_commit else runtime.CHECKER_COMMIT) + "\n").encode()
        if argv[:2] == ["git", "status"]:
            return b" M Main.lean\n" if self.dirty else b""
        if argv[:2] == ["lake", "build"]:
            assert runtime.WRAPPER_MARKER.encode() in self.compiler.read_bytes()
            assert env["ELAN_TOOLCHAIN"] == runtime.TOOLCHAIN
            if self.fail_build:
                raise runtime.PreparationFailure("synthetic build failure", 7)
            if argv[2] == "lean4checker":
                binary = self.checker / ".lake/build/bin/lean4checker"
                binary.parent.mkdir(parents=True)
                binary.write_bytes(b"\x7fELFsynthetic-checker-placeholder-not-executed")
                binary.chmod(0o755)
                if self.tamper:
                    self.compiler.with_name("lean.p196-native-v419").write_bytes(b"tampered")
            return b"synthetic build\n"
        if argv[:2] == ["lake", "env"]:
            assert argv[-1] == "Init.Prelude"
            return b"synthetic Init.Prelude smoke test\n"
        raise AssertionError("Unexpected synthetic command: " + repr(argv))


class RuntimeTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="p196-runtime-test-")
        self.fake = FakeTools(Path(self.temporary.name))

    def tearDown(self):
        self.temporary.cleanup()

    def prepare(self, github_env=None):
        f = self.fake
        return runtime.prepare(f.repo, f.evidence, github_env, runner=f.run, environ=f.env)

    def test_preserves_native_bytes_and_exact_caps(self):
        receipt = self.prepare()
        f = self.fake
        self.assertEqual(f.compiler.with_name("lean.p196-native-v419").read_bytes(), f.native_bytes)
        wrapper = f.compiler.read_text()
        self.assertIn("timeout --signal=KILL 1200s", wrapper)
        self.assertIn("ulimit -v 8388608", wrapper)
        self.assertIn("ulimit -t 1200", wrapper)
        self.assertIn('"$@"', wrapper)
        self.assertEqual(receipt["lean"]["original"]["sha256"], receipt["lean"]["native"]["sha256"])
        self.assertEqual(receipt["status"], "tools-prepared")
        self.assertEqual(receipt["native_verification"], "not-run")
        self.assertEqual(receipt["lean_commit"], runtime.LEAN_COMMIT)
        self.assertEqual(receipt["lean"]["githash"], runtime.LEAN_COMMIT)
        self.assertEqual(receipt["checker_commit"], runtime.CHECKER_COMMIT)
        self.assertFalse(receipt["github_env_exported"])
        self.assertFalse(any("verify.py" in " ".join(call) for call in f.calls))

    def test_exports_only_when_explicit_and_preserves_existing_environment_file(self):
        env_file = self.fake.runner_temp / "github-env"
        env_file.write_text("EXISTING=value\n")
        receipt = self.prepare(env_file)
        text = env_file.read_text()
        self.assertTrue(text.startswith("EXISTING=value\n"))
        self.assertIn("LEAN4CHECKER=", text)
        self.assertIn("KERNEL_REPLAY_BATCH_SIZE=1\n", text)
        self.assertIn("KERNEL_REPLAY_CHUNK_SIZE=1\n", text)
        self.assertTrue(receipt["github_env_exported"])

    def test_unbound_replay_ledger_is_preserved_and_removed_from_acceptance(self):
        cache = self.fake.repo / "lean/.lake"
        cache.mkdir()
        ledger = cache / "kernel-replay-ok.json"
        original = b'{"P196.Example":"earlier-key"}\n'
        ledger.write_bytes(original)
        receipt = self.prepare()
        self.assertEqual(receipt["replay_cache"]["action"], "quarantined-unbound-ledger")
        self.assertFalse(ledger.exists())
        self.assertEqual((self.fake.evidence / "unbound-kernel-replay-ok.json").read_bytes(), original)
        self.assertFalse(receipt["replay_cache"]["canonical_ledger_entries_rewritten"])

    def test_exact_bound_ledger_is_retained_without_rewriting(self):
        receipt = self.prepare()
        cache = self.fake.repo / "lean/.lake"
        ledger = cache / "kernel-replay-ok.json"
        original = b'{"P196.NewModule":"genuine-canonical-key"}\n'
        ledger.write_bytes(original)
        evidence = self.fake.runner_temp / "repeat-cache-check"
        evidence.mkdir()
        result = runtime.bind_replay_cache(self.fake.repo, evidence, receipt)
        self.assertEqual(result["action"], "retained-exact-tool-bound-ledger")
        self.assertEqual(ledger.read_bytes(), original)

    def test_different_actual_checker_invalidates_cached_acceptance(self):
        receipt = self.prepare()
        cache = self.fake.repo / "lean/.lake"
        ledger = cache / "kernel-replay-ok.json"
        ledger.write_bytes(b'{"P196.NewModule":"earlier-key"}\n')
        receipt["checker_native"]["sha256"] = "0" * 64
        evidence = self.fake.runner_temp / "changed-checker"
        evidence.mkdir()
        result = runtime.bind_replay_cache(self.fake.repo, evidence, receipt)
        self.assertEqual(result["action"], "quarantined-unbound-ledger")
        self.assertFalse(ledger.exists())

    def test_malformed_binding_does_not_accept_the_old_ledger(self):
        cache = self.fake.repo / "lean/.lake"
        cache.mkdir()
        original = b"malformed binding evidence\n"
        (cache / "p196-runtime-binding.json").write_bytes(original)
        (cache / "kernel-replay-ok.json").write_bytes(b"{}\n")
        receipt = self.prepare()
        self.assertEqual(receipt["replay_cache"]["action"], "quarantined-unbound-ledger")
        self.assertEqual((self.fake.evidence / "previous-runtime-binding.json").read_bytes(), original)

    def test_replay_cache_symlink_is_rejected_before_export(self):
        cache = self.fake.repo / "lean/.lake"
        cache.symlink_to(self.fake.runner_temp, target_is_directory=True)
        env_file = self.fake.runner_temp / "github-env"
        with self.assertRaises(runtime.PreparationFailure):
            self.prepare(env_file)
        self.assertFalse(env_file.exists())

    def test_non_job_execution_refused_before_any_tool_command(self):
        self.fake.env["GITHUB_ACTIONS"] = "false"
        with self.assertRaises(runtime.PreparationFailure):
            self.prepare()
        self.assertEqual(self.fake.calls, [])
        self.assertEqual(self.fake.compiler.read_bytes(), self.fake.native_bytes)

    def test_wrong_toolchain_refused(self):
        (self.fake.repo / "lean/lean-toolchain").write_text("leanprover/lean4:nightly\n")
        with self.assertRaises(runtime.PreparationFailure):
            self.prepare()
        self.assertEqual(self.fake.calls, [])

    def test_wrong_lean_commit_is_not_wrapped_or_used(self):
        self.fake.wrong_lean_commit = True
        with self.assertRaises(runtime.PreparationFailure):
            self.prepare()
        self.assertEqual(self.fake.compiler.read_bytes(), self.fake.native_bytes)
        self.assertFalse(self.fake.compiler.with_name("lean.p196-native-v419").exists())
        self.assertFalse(any(call[:2] == ["git", "clone"] for call in self.fake.calls))
        receipt = json.loads((self.fake.evidence / "runtime-preparation.json").read_text())
        self.assertEqual(receipt["status"], "failed")
        self.assertEqual(receipt["lean_commit"], runtime.LEAN_COMMIT)

    def test_wrong_checker_commit_is_not_accepted(self):
        self.fake.wrong_commit = True
        with self.assertRaises(runtime.PreparationFailure):
            self.prepare()
        self.assertFalse(any(call[:2] == ["lake", "build"] for call in self.fake.calls))

    def test_dirty_checker_source_is_not_built(self):
        self.fake.dirty = True
        with self.assertRaises(runtime.PreparationFailure):
            self.prepare()
        self.assertFalse(any(call[:2] == ["lake", "build"] for call in self.fake.calls))

    def test_build_failure_code_and_receipt_are_preserved(self):
        self.fake.fail_build = True
        with self.assertRaises(runtime.PreparationFailure) as raised:
            self.prepare()
        self.assertEqual(raised.exception.returncode, 7)
        receipt = json.loads((self.fake.evidence / "runtime-preparation.json").read_text())
        self.assertEqual(receipt["status"], "failed")
        self.assertEqual(receipt["commands"][-1]["status"], "failed")
        self.assertEqual(receipt["native_verification"], "not-run")

    def test_native_tampering_is_detected_before_export(self):
        self.fake.tamper = True
        env_file = self.fake.runner_temp / "github-env"
        with self.assertRaises(runtime.PreparationFailure):
            self.prepare(env_file)
        self.assertFalse(env_file.exists())

    def test_unknown_backup_is_not_overwritten(self):
        native = self.fake.compiler.with_name("lean.p196-native-v419")
        native.write_bytes(b"previous unowned evidence")
        with self.assertRaises(runtime.PreparationFailure):
            self.prepare()
        self.assertEqual(native.read_bytes(), b"previous unowned evidence")
        self.assertEqual(self.fake.compiler.read_bytes(), self.fake.native_bytes)

    def test_exact_owned_wrapper_can_be_revalidated(self):
        first = runtime.install_lean_wrapper(self.fake.compiler)
        second = runtime.install_lean_wrapper(self.fake.compiler)
        self.assertEqual(first, second)

    def test_modified_owned_wrapper_is_rejected(self):
        runtime.install_lean_wrapper(self.fake.compiler)
        self.fake.compiler.write_text("#!/bin/sh\nexit 0\n")
        with self.assertRaises(runtime.PreparationFailure):
            runtime.install_lean_wrapper(self.fake.compiler)

    def test_evidence_inside_repo_is_rejected(self):
        self.fake.evidence = self.fake.repo / "evidence"
        with self.assertRaises(runtime.PreparationFailure):
            self.prepare()
        self.assertEqual(self.fake.calls, [])

    def test_inherited_toolchain_override_is_replaced_by_exact_pin(self):
        self.fake.env["ELAN_TOOLCHAIN"] = "leanprover/lean4:nightly"
        receipt = self.prepare()
        self.assertEqual(receipt["exports"]["ELAN_TOOLCHAIN"], runtime.TOOLCHAIN)

    def test_alternate_lean_selectors_are_removed_from_every_setup_command(self):
        for name in runtime.ALTERNATE_LEAN_SELECTORS:
            self.fake.env[name] = "/untrusted/alternate/compiler"
        original_runner = self.fake.run
        def guarded_runner(argv, **kwargs):
            self.assertTrue(all(name not in kwargs["env"] for name in runtime.ALTERNATE_LEAN_SELECTORS))
            return original_runner(argv, **kwargs)
        receipt = runtime.prepare(self.fake.repo, self.fake.evidence,
                                  runner=guarded_runner, environ=self.fake.env)
        self.assertEqual(receipt["alternate_lean_selectors"]["cleared_setup_names"],
                         list(runtime.ALTERNATE_LEAN_SELECTORS))
        self.assertNotIn("/untrusted/alternate/compiler", json.dumps(receipt))

    def test_wrapper_forwards_exact_args_to_a_synthetic_program(self):
        native = self.fake.runner_temp / "synthetic native with 'quote"
        native.write_text("#!/usr/bin/env python3\nimport json,sys\nprint(json.dumps(sys.argv[1:]))\n")
        native.chmod(0o755)
        wrapper = self.fake.runner_temp / "synthetic-wrapper"
        runtime.write_executable(wrapper, runtime.wrapper_bytes(native))
        arguments = ["a b", "dollar$(literal)", "line\nbreak", "--option=value"]
        result = subprocess.run([str(wrapper), *arguments], capture_output=True, timeout=5)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout), arguments)

    def test_wrapper_preserves_synthetic_program_failure(self):
        native = self.fake.runner_temp / "synthetic-failing-native"
        native.write_text("#!/usr/bin/env python3\nraise SystemExit(7)\n")
        native.chmod(0o755)
        wrapper = self.fake.runner_temp / "synthetic-wrapper"
        runtime.write_executable(wrapper, runtime.wrapper_bytes(native))
        result = subprocess.run([str(wrapper)], capture_output=True, timeout=5)
        self.assertEqual(result.returncode, 7)


if __name__ == "__main__":
    unittest.main()
