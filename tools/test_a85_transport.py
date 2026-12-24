"""Isolated transport/receipt tests; every Git invocation is mocked."""
from __future__ import annotations
import ast
import contextlib
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
REL = Path("calculation/direct196_odd_overflow_5c8c/publication/publish_checked_catalog.py")
SOURCE = ROOT / REL
PLAN_PATH = ROOT / REL.parent / "lease_publication_plan.json"
SOURCE_BYTES = SOURCE.read_bytes()
EXPECTED_MAIN, COMMIT = "1" * 40, "2" * 40
OBSERVATIONS = []
spec = importlib.util.spec_from_file_location("a85_transport_candidate", SOURCE)
publication = importlib.util.module_from_spec(spec)
spec.loader.exec_module(publication)


class SimulatedOuterTermination(BaseException):
    pass


def transport_code():
    tree = ast.parse(SOURCE_BYTES, filename=str(SOURCE))
    main = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "main")
    save = next(n for n in main.body if isinstance(n, ast.FunctionDef) and n.name == "save")
    start = next(i for i, n in enumerate(main.body) if isinstance(n, ast.Assign)
                 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == "push_log_path")
    function = ast.FunctionDef(name="exercise_transport",
        args=ast.arguments(posonlyargs=[], args=[], kwonlyargs=[], kw_defaults=[], defaults=[]),
        body=[copy.deepcopy(save), *copy.deepcopy(main.body[start:])], decorator_list=[])
    module = ast.fix_missing_locations(ast.Module(body=[function], type_ignores=[]))
    return compile(module, str(SOURCE), "exec")


CODE = transport_code()


def exercise_case(name, push_kind, readback_kind="different", prior_log=False):
    with tempfile.TemporaryDirectory(prefix="a85-transport-") as temporary:
        root = Path(temporary)
        out = root / "result.json"
        receipt = {"status": "EXACT_LEASE_READY", "publication_commit": COMMIT,
                   "expected_main": EXPECTED_MAIN, "main_updates": 0}
        publication.atomic_save_receipt(out, receipt)
        if prior_log:
            (root / "main-push.original.log").write_bytes(b"prior evidence\n")
        calls, durable_before, streamed = [], [], []

        def run(arguments, **kwargs):
            calls.append(list(arguments))
            durable_before.append(json.loads(out.read_text()))
            stream = kwargs["stdout"]
            assert hasattr(stream, "write")
            assert kwargs["stderr"] == subprocess.STDOUT
            assert kwargs["timeout"] == 45
            if arguments[1] == "push":
                stream.write(b"original push output before completion\n")
                stream.flush()
                streamed.append(Path(stream.name).read_bytes().decode())
                if push_kind == "timeout":
                    raise subprocess.TimeoutExpired(arguments, 45, output=b"captured timeout detail\n")
                if push_kind == "oserror":
                    raise OSError(5, "fixture transport I/O error")
                if push_kind == "interrupt":
                    raise SimulatedOuterTermination()
                return subprocess.CompletedProcess(arguments, 0 if push_kind == "success" else 1)
            assert arguments[1] == "ls-remote", "unexpected subprocess"
            if readback_kind in ("timeout", "interrupt"):
                stream.write(b"partial readback diagnostic\n")
                stream.flush()
                if readback_kind == "interrupt":
                    raise SimulatedOuterTermination()
                raise subprocess.TimeoutExpired(arguments, 45, output=b"captured readback detail\n")
            if readback_kind == "error":
                stream.write(b"original readback failure\n")
                stream.flush()
                return subprocess.CompletedProcess(arguments, 128)
            head = COMMIT if readback_kind == "exact" else EXPECTED_MAIN
            stream.write((head + "\trefs/heads/main\n").encode())
            stream.flush()
            return subprocess.CompletedProcess(arguments, 0)

        fake = SimpleNamespace(run=run, STDOUT=subprocess.STDOUT,
                               TimeoutExpired=subprocess.TimeoutExpired,
                               SubprocessError=subprocess.SubprocessError)
        with patch.object(publication, "ROOT", root), patch.object(publication, "subprocess", fake):
            namespace = dict(vars(publication))
            namespace.update(args=SimpleNamespace(out=out), receipt=receipt,
                             commit=COMMIT, expected_main=EXPECTED_MAIN,
                             remote="https://example.invalid/review-only.git", environment={})
            exec(CODE, namespace)
            error = None
            with contextlib.redirect_stdout(io.StringIO()):
                try:
                    namespace["exercise_transport"]()
                except BaseException as caught:
                    error = caught
        record = {"case": name, "receipt": json.loads(out.read_text()),
                  "exception_type": type(error).__name__ if error else None,
                  "calls": calls, "durable_before_calls": durable_before,
                  "streamed_while_running": streamed,
                  "logs": {p.name: p.read_text() for p in root.glob("*.log")}}
        OBSERVATIONS.append(copy.deepcopy(record))
        return record


class TransportTests(unittest.TestCase):
    def one_push(self, result):
        pushes = [c for c in result["calls"] if c[1] == "push"]
        self.assertEqual(len(pushes), 1)
        self.assertIn("--force-with-lease=refs/heads/main:" + EXPECTED_MAIN, pushes[0])
        self.assertEqual(pushes[0][-1], COMMIT + ":refs/heads/main")
        self.assertLessEqual(sum(c[1] == "ls-remote" for c in result["calls"]), 1)

    def test_timeout_bytes_and_metadata_survive_confirmed_readback(self):
        r = exercise_case("timeout_then_exact", "timeout", "exact")
        self.one_push(r)
        self.assertEqual(r["receipt"]["status"], "PUBLISHED_CONFIRMED_AFTER_TRANSPORT_ERROR")
        self.assertEqual(r["receipt"]["main_updates"], 1)
        self.assertEqual(r["logs"]["main-push.original.log"], "original push output before completion\n")
        self.assertEqual(r["logs"]["main-push.exception.stdout.original.log"], "captured timeout detail\n")
        before = r["durable_before_calls"][1]
        self.assertEqual(before["push_error_type"], "TimeoutExpired")
        self.assertTrue(before["push_timed_out"])
        self.assertIsNone(before["push_returncode"])
        self.assertIsNone(before["main_updates"])

    def test_timeout_different_head_stays_unknown_without_retry(self):
        r = exercise_case("timeout_then_different", "timeout")
        self.one_push(r)
        self.assertEqual(r["receipt"]["status"], "PUSH_OUTCOME_UNCONFIRMED")
        self.assertIsNone(r["receipt"]["main_updates"])
        self.assertEqual(r["exception_type"], "ValueError")

    def test_oserror_metadata_precedes_failed_readback(self):
        r = exercise_case("oserror_then_readback_failure", "oserror", "error")
        self.one_push(r)
        self.assertEqual(r["durable_before_calls"][1]["push_error_type"], "OSError")
        self.assertEqual(r["durable_before_calls"][1]["push_errno"], 5)
        self.assertIsNone(r["durable_before_calls"][1]["push_returncode"])
        self.assertEqual(r["receipt"]["readback_returncode"], 128)
        self.assertEqual(r["receipt"]["readback_error_type"], "CalledProcessError")
        self.assertEqual(r["logs"]["main-readback.original.log"], "original readback failure\n")
        self.assertIsNone(r["receipt"]["main_updates"])

    def test_nonzero_return_and_readback_timeout_bytes_are_preserved(self):
        r = exercise_case("nonzero_then_readback_timeout", "error", "timeout")
        self.one_push(r)
        self.assertEqual(r["durable_before_calls"][1]["push_returncode"], 1)
        self.assertEqual(r["receipt"]["readback_error_type"], "TimeoutExpired")
        self.assertTrue(r["receipt"]["readback_timed_out"])
        self.assertEqual(r["logs"]["main-readback.original.log"], "partial readback diagnostic\n")
        self.assertEqual(r["logs"]["main-readback.exception.stdout.original.log"], "captured readback detail\n")
        self.assertIsNone(r["receipt"]["main_updates"])

    def test_outer_interruption_during_push_keeps_stream_and_unknown_receipt(self):
        r = exercise_case("modeled_push_interruption", "interrupt")
        self.one_push(r)
        self.assertEqual(r["exception_type"], "SimulatedOuterTermination")
        self.assertEqual(len(r["calls"]), 1)
        self.assertEqual(r["receipt"]["status"], "PUSH_OUTCOME_UNCONFIRMED")
        self.assertIsNone(r["receipt"]["main_updates"])
        self.assertEqual(r["streamed_while_running"], ["original push output before completion\n"])
        self.assertEqual(r["logs"]["main-push.original.log"], "original push output before completion\n")

    def test_nonzero_is_durable_before_outer_interruption_in_readback(self):
        r = exercise_case("modeled_readback_interruption", "error", "interrupt")
        self.one_push(r)
        self.assertEqual(r["exception_type"], "SimulatedOuterTermination")
        self.assertEqual(r["receipt"]["push_returncode"], 1)
        self.assertEqual(r["receipt"]["status"], "PUSH_OUTCOME_UNCONFIRMED")
        self.assertIsNone(r["receipt"]["main_updates"])
        self.assertEqual(r["logs"]["main-readback.original.log"], "partial readback diagnostic\n")
        self.assertEqual(r["durable_before_calls"][1]["push_returncode"], 1)

    def test_success_has_one_write_and_no_readback(self):
        r = exercise_case("success", "success")
        self.one_push(r)
        self.assertEqual(len(r["calls"]), 1)
        self.assertEqual(r["receipt"]["status"], "PUBLISHED_EXACT_FAST_FORWARD_LEASE")
        self.assertEqual(r["receipt"]["main_updates"], 1)

    def test_prior_log_is_not_overwritten_and_blocks_write(self):
        r = exercise_case("prior_evidence", "success", prior_log=True)
        self.assertEqual(r["calls"], [])
        self.assertEqual(r["exception_type"], "FileExistsError")
        self.assertEqual(r["logs"]["main-push.original.log"], "prior evidence\n")


class AtomicTests(unittest.TestCase):
    def test_atomic_replace_sees_complete_old_and_new_json(self):
        with tempfile.TemporaryDirectory(prefix="a85-atomic-") as temporary:
            path = Path(temporary) / "result.json"
            old, new = {"status": "PUSH_OUTCOME_UNCONFIRMED"}, {"status": "PUBLISHED"}
            path.write_text(json.dumps(old))
            real_replace = publication.os.replace
            seen = []
            def replace(source, target):
                seen.append((json.loads(path.read_text()), json.loads(Path(source).read_text())))
                real_replace(source, target)
            with patch.object(publication.os, "replace", replace):
                publication.atomic_save_receipt(path, new)
            self.assertEqual(seen, [(old, new)])
            self.assertEqual(json.loads(path.read_text()), new)

    def test_fsync_failure_keeps_prior_receipt(self):
        with tempfile.TemporaryDirectory(prefix="a85-atomic-") as temporary:
            path = Path(temporary) / "result.json"
            old = b'{"status":"PUSH_OUTCOME_UNCONFIRMED"}\n'
            path.write_bytes(old)
            with patch.object(publication.os, "fsync", side_effect=OSError(28, "fixture full filesystem")):
                with self.assertRaises(OSError):
                    publication.atomic_save_receipt(path, {"status": "PUBLISHED"})
            self.assertEqual(path.read_bytes(), old)
            self.assertEqual(list(Path(temporary).glob("*.tmp")), [])

    def test_interruption_before_replace_keeps_prior_json(self):
        with tempfile.TemporaryDirectory(prefix="a85-atomic-") as temporary:
            path = Path(temporary) / "result.json"
            old = b'{"status":"PUSH_OUTCOME_UNCONFIRMED"}\n'
            path.write_bytes(old)
            with patch.object(publication.os, "replace", side_effect=SimulatedOuterTermination()):
                with self.assertRaises(SimulatedOuterTermination):
                    publication.atomic_save_receipt(path, {"status": "PUBLISHED"})
            self.assertEqual(path.read_bytes(), old)


class ScopeTests(unittest.TestCase):
    def test_plan_binds_publisher_and_distinct_lean_identities(self):
        plan = json.loads(PLAN_PATH.read_bytes())
        actual = SOURCE.read_bytes()
        self.assertEqual(actual, SOURCE_BYTES)
        self.assertEqual(plan["checked_input_sha256"][REL.as_posix()],
                         hashlib.sha256(actual).hexdigest())
        self.assertEqual(plan["accepted_lean_tree"],
                         publication.HISTORICAL_ACCEPTED_LEAN_TREE)
        self.assertEqual(plan["publication_lean_tree"], publication.LEAN_TREE)
        self.assertNotEqual(plan["accepted_lean_tree"], plan["publication_lean_tree"])
        test_path = Path(__file__).resolve()
        test_key = test_path.relative_to(ROOT).as_posix()
        self.assertIn(test_key, plan["owned_paths"])
        self.assertEqual(plan["checked_input_sha256"][test_key],
                         hashlib.sha256(test_path.read_bytes()).hexdigest())


if __name__ == "__main__":
    unittest.main(verbosity=2)
