"""Cancellation/process-scope regressions using synthetic children, never Lean."""
import argparse
import copy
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
from unittest import mock

import archive_attempt_processes as processes
import archive_continuation as continuation
import archive_progress as progress

HERE = Path(__file__).resolve().parent
PACKAGE, FINGERPRINT = "K7C015", "a" * 64
SUPERVISOR = """
import json,os,sys
from pathlib import Path
from archive_attempt_processes import supervise
work,diagnostics=map(Path,sys.argv[1:3])
command=json.loads(sys.argv[3])
result=supervise(command,work,dict(os.environ),work,diagnostics,"K7C015","a"*64)
sys.exit(result.returncode)
"""
WRITER = """
import os,signal,sys,time
from pathlib import Path
signal.signal(signal.SIGTERM,signal.SIG_IGN)
signal.signal(signal.SIGINT,signal.SIG_IGN)
path=Path(sys.argv[1]);ready=Path(sys.argv[2])
with path.open("ab",buffering=0) as out:
    out.write(b"original-partial-cache\\x00\\xff")
    pending_ready = ready.with_suffix(".pending")
    pending_ready.write_text(str(os.getpid()))
    pending_ready.replace(ready)
    while True:
        out.write(b"x")
        time.sleep(0.005)
"""
PARENT = """
import subprocess,sys
child=subprocess.Popen([sys.executable,"-c",sys.argv[1],sys.argv[2],sys.argv[3]],start_new_session=True)
child.wait()
"""


def wait_for(predicate, timeout=6):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if predicate():
            return
        time.sleep(0.02)
    raise AssertionError("synthetic process did not reach its expected state")


class ProcessTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="p196-attempt-process-tests-")
        self.root = Path(self.temp.name)
        self.work, self.diagnostics = self.root / "work", self.root / "diagnostics"
        self.work.mkdir(); self.diagnostics.mkdir()
        self.cache = self.work / "lean/.lake"; self.cache.mkdir(parents=True)
        self.preparation = {"input_fingerprint": FINGERPRINT, "selected_packages": [PACKAGE]}
        (self.work / "archive-preparation.json").write_text(json.dumps(self.preparation))
        self.env = dict(os.environ, GITHUB_REPOSITORY=processes.REPOSITORY,
                        GITHUB_REF="refs/heads/maintenance/archive-parallel-20261223",
                        GITHUB_SHA="b" * 40, GITHUB_RUN_ID="123456", GITHUB_RUN_ATTEMPT="1",
                        GITHUB_JOB="retry", PYTHONPATH=str(HERE), SYNTHETIC_ENV="unchanged")
        self.environment = mock.patch.dict(os.environ, self.env, clear=True)
        self.environment.start()
        self.spawned = []

    def tearDown(self):
        for child in self.spawned:
            if child.poll() is None:
                child.send_signal(signal.SIGINT)
                try:
                    child.wait(timeout=6)
                except subprocess.TimeoutExpired:
                    child.kill(); child.wait(timeout=3)
            if child.stdout: child.stdout.close()
            if child.stderr: child.stderr.close()
        self.environment.stop()
        self.temp.cleanup()

    def launch(self, command):
        child = subprocess.Popen([sys.executable, "-c", SUPERVISOR,
                                  str(self.work), str(self.diagnostics), json.dumps(command)],
                                 env=self.env, cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.spawned.append(child)
        return child

    def record(self):
        return json.loads((self.diagnostics / processes.RECORD).read_bytes())

    def running(self):
        try:
            return self.record()["status"] == "running"
        except (FileNotFoundError, json.JSONDecodeError):
            return False

    def writer(self):
        ready = self.root / "writer-ready"
        command = [sys.executable, "-c", PARENT, WRITER, str(self.cache / "partial.olean"), str(ready)]
        child = self.launch(command)
        wait_for(lambda: ready.is_file() and self.running())
        return child, int(ready.read_text())

    def preserve(self):
        receipt = self.work / "receipt.json"
        receipt.write_text(json.dumps({"input_fingerprint": FINGERPRINT, "status": "incomplete",
                                       "return_code": None}))
        log = self.work / "verification.log"; log.write_bytes(b"original interrupted gate log\x00\xff\n")
        before = receipt.read_bytes(), log.read_bytes()
        args = argparse.Namespace(contract_root=self.root, work=self.work, package=PACKAGE,
                                  output=self.root / "retained", selection_dir=self.root,
                                  selection_sha256="c" * 64, diagnostics_dir=self.diagnostics,
                                  attempt_outcome="cancelled")
        prep = (self.work / "archive-preparation.json").read_bytes()
        stage = {"source_contract_commit": progress.CONTRACT, "input_fingerprint": FINGERPRINT,
                 "selected_packages": [PACKAGE], "preparation_sha256": progress.digest(prep)}
        output = self.root / "github-output"
        with mock.patch.dict(os.environ, GITHUB_OUTPUT=str(output)), \
             mock.patch.object(continuation, "read_selection",
                               return_value=(None, {"progress": None}, None,
                                             {"input_fingerprint": FINGERPRINT})), \
             mock.patch.object(progress, "validate_stage", return_value=(prep, stage)) as validate:
            result = continuation.preserve_attempt(args)
        self.assertEqual(validate.call_count, 3)
        self.assertEqual((receipt.read_bytes(), log.read_bytes()), before)
        self.assertIn("cache-safe=true", output.read_text())
        self.assertFalse(result["verification_claimed"])
        manifest = json.loads((args.output / "progress/progress-manifest.json").read_bytes())
        row = next(x for x in manifest["cache_files"] if x["path"] == "partial.olean")
        raw = (self.cache / "partial.olean").read_bytes()
        self.assertEqual(row["bytes"], len(raw))
        self.assertEqual(row["sha256"], hashlib.sha256(raw).hexdigest())
        self.assertTrue(manifest["provenance"]["process_quiescence"]["quiescent"])
        self.assertEqual(manifest["provenance"]["canonical_attempt"]["status"], "incomplete")
        return result

    def test_success_and_failure_preserve_binary_streams_argv_environment(self):
        for code in (0, 7):
            with self.subTest(code=code):
                if (self.diagnostics / processes.RECORD).exists():
                    (self.diagnostics / processes.RECORD).unlink()
                body = "import os,sys;os.write(1,b'\\x00\\xff'+sys.argv[1].encode());os.write(2,os.environ['SYNTHETIC_ENV'].encode());sys.exit(int(sys.argv[2]))"
                command = [sys.executable, "-c", body, "literal $() argument", str(code)]
                expected = subprocess.run(command, cwd=self.work, env=self.env, capture_output=True)
                child = self.launch(command); stdout, stderr = child.communicate(timeout=6)
                self.assertEqual((child.returncode, stdout, stderr),
                                 (expected.returncode, expected.stdout, expected.stderr))
                self.assertEqual(self.record()["status"], "completed-quiescent")
                self.assertTrue(processes.ensure_quiescent(self.work, self.diagnostics,
                                                           PACKAGE, FINGERPRINT)["quiescent"])

    def test_cancel_nested_session_writer_then_pack_without_touching_unrelated_process(self):
        other = subprocess.Popen([sys.executable, "-c", "import time;time.sleep(60)"],
                                 start_new_session=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.spawned.append(other)
        child, writer_pid = self.writer()
        writer_identity = processes.identity(writer_pid)
        self.assertNotEqual(writer_identity["session"], self.record()["child"]["session"])
        begin = time.monotonic(); child.send_signal(signal.SIGINT)
        stdout, stderr = child.communicate(timeout=7)
        self.assertEqual(child.returncode, 130, stderr)
        self.assertLess(time.monotonic() - begin, 6)
        self.assertEqual(self.record()["status"], "cancelled-quiescent")
        self.assertIsNone(other.poll())
        self.assertIn(writer_pid, [p["pid"] for p in self.record()["cleanup"]["stopped_processes"]])
        raw = (self.cache / "partial.olean").read_bytes(); time.sleep(0.08)
        self.assertEqual((self.cache / "partial.olean").read_bytes(), raw)
        self.preserve()

    def test_later_cancelled_step_can_stop_only_recorded_live_tree(self):
        child, _ = self.writer()
        child.send_signal(signal.SIGSTOP)
        result = processes.ensure_quiescent(self.work, self.diagnostics, PACKAGE, FINGERPRINT,
                                            cancelled=True)
        child.wait(timeout=6)
        self.assertEqual(child.returncode, -signal.SIGKILL)
        self.assertTrue(result["quiescent"])
        self.assertTrue(self.record()["preservation_step_completed_cleanup"])
        self.preserve()


    def test_foreign_attempt_source_host_or_helper_rejected_before_signalling(self):
        child, _ = self.writer()
        original = self.record()
        changes = [
            ("workflow", "GITHUB_RUN_ID", "999"),
            ("workflow", "GITHUB_RUN_ATTEMPT", "2"),
            ("workflow", "GITHUB_SHA", "c" * 40),
            ("workflow", "GITHUB_JOB", "other"),
            ("workflow", "GITHUB_REF", "refs/heads/other"),
            (None, "input_fingerprint", "d" * 64),
            (None, "package", "K7C017"), (None, "boot_id", "another-boot"),
            (None, "uid", os.getuid() + 1), (None, "helper_sha256", "e" * 64),
            (None, "work", str(self.root / "unrelated")),
            (None, "preparation_sha256", "f" * 64)]
        for parent, key, value in changes:
            with self.subTest(key=key):
                changed = copy.deepcopy(original)
                target = changed["binding"] if parent is None else changed["binding"][parent]
                target[key] = value
                processes.write(self.diagnostics / processes.RECORD, changed)
                with mock.patch.object(processes, "stop_tree") as stop:
                    with self.assertRaisesRegex(ValueError, "differs"):
                        processes.ensure_quiescent(self.work, self.diagnostics, PACKAGE, FINGERPRINT, True)
                    stop.assert_not_called()
                self.assertIsNone(child.poll())
        processes.write(self.diagnostics / processes.RECORD, original)

    def test_pid_reuse_guard_never_signals_new_process(self):
        child, _ = self.writer()
        original = self.record(); changed = copy.deepcopy(original)
        changed["supervisor"]["start_ticks"] += 1
        processes.write(self.diagnostics / processes.RECORD, changed)
        with mock.patch.object(signal, "pidfd_send_signal") as send:
            with self.assertRaisesRegex(ValueError, "PID was reused"):
                processes.ensure_quiescent(self.work, self.diagnostics, PACKAGE, FINGERPRINT, True)
            send.assert_not_called()
        self.assertIsNone(child.poll())
        processes.write(self.diagnostics / processes.RECORD, original)

    def test_no_implicit_cancellation_of_running_attempt(self):
        child, _ = self.writer()
        with mock.patch.object(processes, "stop_tree") as stop:
            with self.assertRaisesRegex(ValueError, "not explicitly cancelled"):
                processes.ensure_quiescent(self.work, self.diagnostics, PACKAGE, FINGERPRINT)
            stop.assert_not_called()
        self.assertIsNone(child.poll())

    def test_self_and_ancestor_are_rejected(self):
        for pid in (os.getpid(), os.getppid()):
            with self.subTest(pid=pid), mock.patch.object(signal, "pidfd_send_signal") as send:
                with self.assertRaisesRegex(ValueError, "caller or its ancestors"):
                    processes.stop_tree(processes.identity(pid), include_anchor=True)
                send.assert_not_called()

    def test_opened_identity_and_uid_cannot_change_signal_target(self):
        child = subprocess.Popen([sys.executable, "-c", "import time;time.sleep(60)"])
        self.spawned.append(child)
        exact = processes.identity(child.pid)
        for changed in (dict(exact, start_ticks=exact["start_ticks"] + 1),
                        dict(exact, uid=os.getuid() + 1)):
            with self.subTest(changed=changed), mock.patch.object(signal, "pidfd_send_signal") as send:
                with self.assertRaises(ValueError):
                    processes.open_owned(changed, processes.ancestors())
                send.assert_not_called()
        self.assertIsNone(child.poll())

    def test_missing_older_record_is_not_guessed(self):
        with mock.patch.object(signal, "pidfd_send_signal") as send:
            with self.assertRaisesRegex(ValueError, "older attempt"):
                processes.ensure_quiescent(self.work, self.diagnostics, PACKAGE, FINGERPRINT, True)
            send.assert_not_called()

    def test_dead_unfinished_supervisor_does_not_authorize_orphan_guessing(self):
        child = subprocess.Popen([sys.executable, "-c", "import time;time.sleep(0.2)"])
        exact = processes.identity(child.pid); child.wait(timeout=3)
        record = {"schema": 1, "binding": processes.binding(self.work, self.diagnostics, PACKAGE, FINGERPRINT),
                  "supervisor": exact, "subreaper": True, "status": "running", "quiescent": False}
        processes.write(self.diagnostics / processes.RECORD, record)
        with mock.patch.object(signal, "pidfd_send_signal") as send:
            with self.assertRaisesRegex(ValueError, "orphan ownership is unproved"):
                processes.ensure_quiescent(self.work, self.diagnostics, PACKAGE, FINGERPRINT, True)
            send.assert_not_called()

    def test_source_validation_precedes_any_cleanup_or_pack(self):
        args = argparse.Namespace(contract_root=self.root, work=self.work, package=PACKAGE,
                                  output=self.root / "retained", selection_dir=self.root,
                                  selection_sha256="c" * 64, diagnostics_dir=self.diagnostics,
                                  attempt_outcome="cancelled")
        with mock.patch.object(continuation, "read_selection",
                               return_value=(None, {"progress": None}, None,
                                             {"input_fingerprint": FINGERPRINT})), \
             mock.patch.object(progress, "validate_stage", side_effect=ValueError("changed original source")), \
             mock.patch.object(processes, "ensure_quiescent") as quiesce, \
             mock.patch.object(progress, "pack") as pack:
            with self.assertRaisesRegex(ValueError, "changed original source"):
                continuation.preserve_attempt(args)
            quiesce.assert_not_called(); pack.assert_not_called()
        outcome = json.loads((args.output / "preservation-outcome.json").read_bytes())
        self.assertEqual(outcome["status"], "metadata-only-progress-preservation-failed")
        self.assertFalse((args.output / "progress/lake-progress.tar.gz").exists())

    def test_source_preparation_tampering_invalidates_process_record(self):
        child, _ = self.writer()
        prep = self.work / "archive-preparation.json"; original = prep.read_bytes()
        prep.write_bytes(original + b" ")
        with mock.patch.object(signal, "pidfd_send_signal") as send:
            with self.assertRaisesRegex(ValueError, "differs"):
                processes.ensure_quiescent(self.work, self.diagnostics, PACKAGE, FINGERPRINT, True)
            send.assert_not_called()
        prep.write_bytes(original)
        self.assertIsNone(child.poll())

    def test_cleanup_deadline_is_bounded(self):
        with mock.patch.object(signal, "pidfd_send_signal") as send:
            for timeout in (0, -1, 11):
                with self.subTest(timeout=timeout), self.assertRaisesRegex(ValueError, "bounded range"):
                    processes.stop_tree(processes.identity(os.getpid()), timeout=timeout)
            send.assert_not_called()


    def test_changed_immediate_parent_is_rejected_without_signalling(self):
        child = subprocess.Popen([sys.executable, "-c", "import time;time.sleep(60)"],
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.spawned.append(child)
        with mock.patch.object(signal, "pidfd_send_signal") as send:
            with self.assertRaisesRegex(ValueError, "ownership changed"):
                processes.open_owned(processes.identity(child.pid), processes.ancestors(), parent=999999)
            send.assert_not_called()
        self.assertIsNone(child.poll())

    def test_preexisting_children_prevent_supervisor_claiming_an_unrelated_tree(self):
        child = subprocess.Popen([sys.executable, "-c", "import time;time.sleep(60)"],
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.spawned.append(child)
        with mock.patch.object(processes.subprocess, "Popen") as launch:
            with self.assertRaisesRegex(ValueError, "pre-existing children"):
                processes.supervise(["must-not-run"], self.work, self.env,
                                    self.work, self.diagnostics, PACKAGE, FINGERPRINT)
            launch.assert_not_called()
        self.assertIsNone(child.poll())

    def test_cache_mutation_guard_remains_active_after_successful_cleanup(self):
        child, _ = self.writer(); child.send_signal(signal.SIGINT)
        child.communicate(timeout=7)
        original = progress.inventory
        def changing(cache):
            result = original(cache)
            with (self.cache / "partial.olean").open("ab") as output:
                output.write(b"changed-after-inventory")
            return result
        with mock.patch.object(progress, "inventory", side_effect=changing):
            with self.assertRaisesRegex(ValueError, "cache changed before snapshot"):
                self.preserve()
        outcome = json.loads((self.root / "retained/preservation-outcome.json").read_bytes())
        self.assertEqual(outcome["status"], "metadata-only-progress-preservation-failed")
        self.assertFalse((self.root / "retained/progress/lake-progress.tar.gz").exists())
        output = self.root / "github-output"
        self.assertFalse(output.exists() and "cache-safe=true" in output.read_text())


if __name__ == "__main__":
    unittest.main(verbosity=2)
