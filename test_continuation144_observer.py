#!/usr/bin/env python3
"""Exercise the exact parent disk observer without running any wrapper fixture."""
from pathlib import Path
import argparse
import ast
import contextlib
import errno
import hashlib
import io
import json
import os
import resource
import shutil
import signal
import stat
import sys
import tempfile
import time
import traceback
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parent
RUNNER = ROOT / "run_continuation144_fixtures.py"
EXPECTED_RUNNER = {"bytes":19557,"sha256":"12f1a151640d47631ad16be875b992b6b0a4f6d4cf811255fb85d45de22f2f32","git_blob":"1e24c4db56d9cefe447c79e7a3b20a7f2f9af0bc"}
EXPECTED_METHODS = [
    "test01_counts_live_nested_regular_files",
    "test02_disappearing_file_preserves_other_counts",
    "test03_disappearing_parent_preserves_other_counts",
    "test04_symlinks_are_not_followed_or_counted",
    "test05_permission_error_is_not_suppressed",
    "test06_io_error_is_not_suppressed",
    "test07_wrong_parent_type_is_not_suppressed",
    "test08_enumeration_error_is_not_suppressed",
]
LOG_CAP = 1048576

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def inputs():
    answer = {}
    for name, path in (("runner", RUNNER), ("tests", Path(__file__).resolve())):
        state = path.lstat()
        if (not stat.S_ISREG(state.st_mode) or state.st_nlink != 1
                or state.st_mode & 0o111 or not 0 < state.st_size <= LOG_CAP):
            raise ValueError("Bounded ordinary nonexecutable observer inputs required")
        answer[name] = pin(path.read_bytes())
    if answer["runner"] != EXPECTED_RUNNER:
        raise ValueError("Exact repaired observer source required")
    return answer

def observer(source, root):
    module = ast.parse(source, filename=str(RUNNER))
    selected = [node for node in module.body
                if isinstance(node, ast.FunctionDef) and node.name == "disk_bytes"]
    if (len(selected) != 1 or selected[0].decorator_list
            or selected[0].args.args or selected[0].args.posonlyargs
            or selected[0].args.kwonlyargs or selected[0].args.vararg
            or selected[0].args.kwarg):
        raise ValueError("One literal zero-argument disk_bytes function required")
    unit = ast.Module(body=selected, type_ignores=[])
    namespace = {"REPORT": root, "stat": stat}
    exec(compile(unit, str(RUNNER), "exec"), namespace)
    return namespace["disk_bytes"]

class ObserverTests(unittest.TestCase):
    source = None
    evidence = None

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="observer-", dir=self.evidence)
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        self.root = self.base / "watched"
        self.root.mkdir(mode=0o700)
        self.count = observer(self.source, self.root)

    def file(self, name, data):
        path = self.root / name
        path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        path.write_bytes(data)
        return path

    def test01_counts_live_nested_regular_files(self):
        self.file("empty", b"")
        self.file("one", b"123")
        self.file("nested/two", b"45678")
        (self.root / "empty-directory").mkdir()
        self.assertEqual(self.count(), 8)

    def test02_disappearing_file_preserves_other_counts(self):
        first = self.file("first", b"123")
        gone = self.file("temporary/tree-proof.json", b"discarded")
        last = self.file("last", b"45678")
        def enumerate_entries(path, pattern):
            self.assertEqual(path, self.root)
            self.assertEqual(pattern, "*")
            yield first
            gone.unlink()
            yield gone
            yield last
        with mock.patch.object(Path, "rglob", enumerate_entries):
            self.assertEqual(self.count(), 8)
        self.assertFalse(gone.exists())

    def test03_disappearing_parent_preserves_other_counts(self):
        first = self.file("first", b"1234")
        gone = self.file("temporary/nested/tree-proof.json", b"discarded")
        last = self.file("last", b"567890")
        def enumerate_entries(path, pattern):
            self.assertEqual(path, self.root)
            self.assertEqual(pattern, "*")
            yield first
            shutil.rmtree(self.root / "temporary")
            yield gone
            yield last
        with mock.patch.object(Path, "rglob", enumerate_entries):
            self.assertEqual(self.count(), 10)
        self.assertFalse(gone.parent.exists())

    def test04_symlinks_are_not_followed_or_counted(self):
        self.file("live", b"1234567")
        outside = self.base / "outside"
        outside.mkdir()
        (outside / "payload").write_bytes(b"not included")
        (self.root / "file-link").symlink_to(outside / "payload")
        (self.root / "directory-link").symlink_to(outside, target_is_directory=True)
        (self.root / "missing-link").symlink_to(outside / "missing")
        self.assertEqual(self.count(), 7)

    def assert_lstat_error(self, failure):
        selected = self.file("live", b"123")
        original = Path.lstat
        def observed(path):
            if path == selected:
                raise failure
            return original(path)
        with mock.patch.object(Path, "lstat", observed):
            with self.assertRaises(type(failure)) as caught:
                self.count()
        self.assertIs(caught.exception, failure)

    def test05_permission_error_is_not_suppressed(self):
        self.assert_lstat_error(PermissionError(errno.EACCES, "owned refusal"))

    def test06_io_error_is_not_suppressed(self):
        self.assert_lstat_error(OSError(errno.EIO, "owned refusal"))

    def test07_wrong_parent_type_is_not_suppressed(self):
        self.assert_lstat_error(NotADirectoryError(errno.ENOTDIR, "owned refusal"))

    def test08_enumeration_error_is_not_suppressed(self):
        live = self.file("live", b"123")
        failure = FileNotFoundError(errno.ENOENT, "enumeration refusal")
        def enumerate_entries(path, pattern):
            yield live
            raise failure
        with mock.patch.object(Path, "rglob", enumerate_entries):
            with self.assertRaises(FileNotFoundError) as caught:
                self.count()
        self.assertIs(caught.exception, failure)

class ExactResult(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.started_ids = []
        self.passed_ids = []
    def startTest(self, test):
        self.started_ids.append(test.id())
        super().startTest(test)
    def addSuccess(self, test):
        self.passed_ids.append(test.id())
        super().addSuccess(test)

def limits():
    for kind, bound in (
            (resource.RLIMIT_AS, 536870912),
            (resource.RLIMIT_CPU, 30),
            (resource.RLIMIT_STACK, 67108864),
            (resource.RLIMIT_NOFILE, 64),
            (resource.RLIMIT_FSIZE, LOG_CAP),
            (resource.RLIMIT_CORE, 0)):
        _soft, hard = resource.getrlimit(kind)
        if hard != resource.RLIM_INFINITY and hard < bound:
            raise ValueError("Host observer test limit is insufficient")
        resource.setrlimit(kind, (bound, bound))

def timeout(_signal, _frame):
    raise TimeoutError("Observer test wall-time bound exceeded")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--evidence", required=True)
    args = parser.parse_args()
    evidence = Path(args.evidence).resolve()
    runner_temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    if (evidence == runner_temp or not evidence.is_relative_to(runner_temp)
            or evidence.is_relative_to(ROOT)):
        raise ValueError("Fresh external RUNNER_TEMP evidence required")
    evidence.mkdir(mode=0o700, parents=False, exist_ok=False)
    report = {"schema": "p196.continuation144.disk-observer-cases.v1",
              "status": "FAILED", "expected": 8, "started": [], "passed": [],
              "original_wrapper_cases_executed": 0, "native_calls": 0,
              "original_endpoint_requests": 0}
    log_path = evidence / "observer-tests.log"
    started = time.monotonic()
    outcome = None
    with log_path.open("x", encoding="utf-8") as stream:
        with contextlib.redirect_stdout(stream), contextlib.redirect_stderr(stream):
            try:
                limits()
                signal.signal(signal.SIGALRM, timeout)
                signal.setitimer(signal.ITIMER_REAL, 30)
                report["inputs_before"] = inputs()
                ObserverTests.source = RUNNER.read_bytes()
                ObserverTests.evidence = evidence
                names = unittest.TestLoader().getTestCaseNames(ObserverTests)
                if names != EXPECTED_METHODS:
                    raise ValueError("Exact eight observer methods required")
                suite = unittest.defaultTestLoader.loadTestsFromTestCase(ObserverTests)
                expected_ids = [__name__ + ".ObserverTests." + name for name in names]
                outcome = unittest.TextTestRunner(stream=stream, verbosity=2,
                    resultclass=ExactResult).run(suite)
                report.update(started=outcome.started_ids, passed=outcome.passed_ids,
                    count=outcome.testsRun, failures=len(outcome.failures),
                    errors=len(outcome.errors), skips=len(outcome.skipped),
                    expected_failures=len(outcome.expectedFailures),
                    unexpected_successes=len(outcome.unexpectedSuccesses))
                if (outcome.testsRun != 8 or outcome.started_ids != expected_ids
                        or outcome.passed_ids != expected_ids or not outcome.wasSuccessful()
                        or outcome.failures or outcome.errors or outcome.skipped
                        or outcome.expectedFailures or outcome.unexpectedSuccesses):
                    raise ValueError("Complete exact eight observer passes required")
                report["inputs_after"] = inputs()
                if report["inputs_before"] != report["inputs_after"]:
                    raise ValueError("Observer inputs changed")
                if any(path.is_dir() for path in evidence.iterdir()):
                    raise ValueError("Observer temporary cleanup incomplete")
                report["status"] = "PASS_OBSERVER_ONLY"
            except BaseException as exc:
                report["failure"] = {"type": type(exc).__name__, "message": str(exc),
                                     "traceback": traceback.format_exc()}
                traceback.print_exc(file=stream)
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
                stream.flush()
                os.fsync(stream.fileno())
    raw_log = log_path.read_bytes()
    if len(raw_log) > LOG_CAP:
        raise ValueError("Observer diagnostic cap exceeded")
    report["complete_log"] = pin(raw_log)
    report["elapsed_seconds"] = round(time.monotonic() - started, 6)
    raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if len(raw) > LOG_CAP:
        raise ValueError("Observer report cap exceeded")
    report_path = evidence / "observer-tests.json"
    with report_path.open("xb") as output:
        output.write(raw)
        output.flush()
        os.fsync(output.fileno())
    if report_path.read_bytes() != raw:
        raise ValueError("Whole observer report readback failed")
    print(raw_log.decode("utf-8"), end="")
    print(json.dumps(report, sort_keys=True), flush=True)
    return 0 if report["status"] == "PASS_OBSERVER_ONLY" else 1

if __name__ == "__main__":
    raise SystemExit(main())
