#!/usr/bin/env python3
"""Twelve synthetic methods; no selected source body, real Git, process, or network invocation."""
from __future__ import annotations
import base64
import copy
import datetime
import importlib.util
import io
import json
import os
from pathlib import Path
import resource
import signal
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("fixed_hash_worker", HERE / "worker.py")
W = importlib.util.module_from_spec(spec)
spec.loader.exec_module(W)
FORBIDDEN = []

def audit(event, args):
    if event.startswith(("subprocess.", "socket.")) or event in {
            "os.system", "os.fork", "os.forkpty", "os.exec", "os.posix_spawn"}:
        FORBIDDEN.append(event)
        raise AssertionError("synthetic tests forbid real process/network invocation: " + event)

sys.addaudithook(audit)

def fake_pin(seed="a"):
    return {"bytes": 100, "sha256": seed * 64, "git_blob": seed * 40}

def owned_file(root, body, name="fixture.bin"):
    rel = W.FIXED["source_root"] + name
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(body)
    path.chmod(0o644)
    row = {"git_blob": W.identity(body)["git_blob"], "mode": "100644",
           "bytes": len(body), "sha256": None, "source_paths": [rel]}
    return path, row

def expected_result(row, index):
    return {"index": index, "git_blob": row["git_blob"], "mode": row["mode"],
            "expected_bytes": row["bytes"], "source_path": row["source_paths"][0],
            "alias_count": len(row["source_paths"]), "bytes_read": row["bytes"],
            "sha256": "0" * 64, "actual_git_blob": row["git_blob"], "stable": True,
            "status": "MATCHED_TYPED_GIT_OBJECT", "error": None}

class WorkerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (HERE / "typed-input.json").read_bytes()
        cls.manifest = W.manifest_value(cls.raw)

    def test_01_exact_typed_manifest(self):
        value = W.manifest_value(self.raw)
        self.assertEqual(W.identity(self.raw), W.FIXED["typed_input"])
        self.assertEqual(len(value["rows"]), 838)
        self.assertEqual(sum(len(row["source_paths"]) for row in value["rows"]), 959)
        self.assertEqual(sum(row["bytes"] for row in value["rows"]), 284116281)
        self.assertEqual(max(row["bytes"] for row in value["rows"]), 9766461)
        with self.assertRaises(W.Stop):
            W.manifest_value(self.raw + b" ")
        with self.assertRaises(W.Stop):
            W.parse(b'{"duplicate":1,"duplicate":2}')

    def test_02_manifest_semantic_rejections_with_explicit_identity_stub(self):
        # This fixture bypasses only the whole-input identity to reach semantic negative predicates.
        variants = []
        value = copy.deepcopy(self.manifest); value["rows"][1]["git_blob"] = value["rows"][0]["git_blob"]; variants.append(value)
        value = copy.deepcopy(self.manifest); value["rows"][1]["source_paths"] = value["rows"][0]["source_paths"]; variants.append(value)
        value = copy.deepcopy(self.manifest); value["rows"][0]["mode"] = "100755"; variants.append(value)
        value = copy.deepcopy(self.manifest); value["rows"][0]["sha256"] = "0" * 64; variants.append(value)
        value = copy.deepcopy(self.manifest); value["rows"] = value["rows"][:-1]; variants.append(value)
        value = copy.deepcopy(self.manifest); value["rows"][0]["bytes"] = W.FIXED["maximum_bytes"] + 1; variants.append(value)
        value = copy.deepcopy(self.manifest); value["source_commit"] = "0" * 40; variants.append(value)
        value = copy.deepcopy(self.manifest); value["totals"]["bytes"] += 1; variants.append(value)
        with mock.patch.object(W, "identity", return_value=W.FIXED["typed_input"]):
            for value in variants:
                with self.subTest(case=len(value["rows"])), self.assertRaises(W.Stop):
                    W.manifest_value(W.canonical(value))

    def test_03_path_canonical_boundaries(self):
        valid = self.manifest["rows"][0]["source_paths"][0]
        W.validate_path(valid)
        bad = ["/" + valid, valid + "/../x", valid.replace("/", "//", 1),
               valid + "\0x", valid + "\nx", valid.replace("/", "\\", 1),
               W.FIXED["source_root"] + "\N{SNOWMAN}",
               W.FIXED["source_root"] + "x" * 200, "outside/" + valid,
               W.FIXED["source_root"] + "./x", valid + "/"]
        for value in bad:
            with self.subTest(path=repr(value)), self.assertRaises(W.Stop):
                W.validate_path(value)

    def test_04_complete_typed_tree_memberships(self):
        rows = self.manifest["rows"]
        entries = sorted((path, row) for row in rows for path in row["source_paths"])
        raw = b"".join((row["mode"] + " blob " + row["git_blob"] + " " +
                        str(row["bytes"]).rjust(7) + "\t" + path + "\0").encode("ascii")
                       for path, row in entries)
        self.assertEqual(len(W.parse_tree(raw, rows)), 959)
        first = raw.split(b"\0", 1)[0] + b"\0"
        variants = [raw[:-1], raw[len(first):], raw + first,
                    raw.replace(b"100644 blob ", b"100755 blob ", 1),
                    raw.replace(b"100644 blob ", b"100644 tree ", 1),
                    raw.replace(entries[0][0].encode(), b"outside/not-selected", 1)]
        for value in variants:
            with self.assertRaises((W.Stop, ValueError)):
                W.parse_tree(value, rows)

    def test_05_streaming_binary_identity(self):
        self.assertEqual(W.identity(b"abc"), {"bytes":3,"sha256":"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","git_blob":"f2ba8f84ab5c1bce84a7b441cb1959cfc7093b7f"})
        body = bytes(range(256)) * 8192 + b"seventeen-bytes!!"
        with tempfile.TemporaryDirectory() as name:
            root = Path(name); path, row = owned_file(root, body)
            fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
            calls, original = [], os.read
            def bounded_read(file_fd, size):
                calls.append(size)
                return original(file_fd, size)
            try:
                with mock.patch.object(W.os, "read", side_effect=bounded_read):
                    actual = W.hash_member(fd, row, 0)
                self.assertEqual(actual["status"], "MATCHED_TYPED_GIT_OBJECT")
                self.assertEqual(actual["sha256"], W.identity(body)["sha256"])
                self.assertEqual(actual["actual_git_blob"], row["git_blob"])
                self.assertEqual(actual["bytes_read"], len(body))
                self.assertGreater(len(calls), 2)
                self.assertLessEqual(max(calls), 1048576)
            finally:
                os.close(fd)

    def test_06_short_growing_and_unstable_files_rejected(self):
        original = os.read
        for mutation in ("short", "grow", "rewrite"):
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as name:
                root = Path(name); body = b"x" * (1048576 + 19)
                path, row = owned_file(root, body)
                fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
                state = {"changed": False}
                def changing_read(file_fd, size):
                    data = original(file_fd, size)
                    if not state["changed"]:
                        state["changed"] = True
                        if mutation == "short":
                            path.write_bytes(b"x")
                        elif mutation == "grow":
                            with path.open("ab") as out:
                                out.write(b"x")
                        else:
                            path.write_bytes(b"y" * len(body))
                    return data
                try:
                    with mock.patch.object(W.os, "read", side_effect=changing_read):
                        actual = W.hash_member(fd, row, 0)
                    self.assertEqual(actual["status"], "FAILED")
                    self.assertIsNotNone(actual["error"])
                finally:
                    os.close(fd)

    def test_07_symlink_hardlink_and_executable_rejections(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name); path, row = owned_file(root, b"fixture")
            fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
            try:
                path.chmod(0o755)
                with self.assertRaises(W.Stop):
                    W.source_stats(fd, row, row["source_paths"][0])
                path.chmod(0o644)
                hard = path.with_name("hard.bin"); os.link(path, hard)
                with self.assertRaises(W.Stop):
                    W.source_stats(fd, row, row["source_paths"][0])
                hard.unlink()
                link = path.with_name("link.bin"); link.symlink_to(path)
                with self.assertRaises((W.Stop, OSError)):
                    W.open_member(fd, str(link.relative_to(root)))
                directory_link = path.parent / "linked"; directory_link.symlink_to(path.parent, target_is_directory=True)
                with self.assertRaises((W.Stop, OSError)):
                    W.open_member(fd, str(directory_link.relative_to(root)) + "/fixture.bin")
            finally:
                os.close(fd)

    def test_08_first_push_and_sole_parent(self):
        env = {"GITHUB_ACTIONS": "true", "GITHUB_EVENT_NAME": "push", "GITHUB_REPOSITORY": W.FIXED["repository"],
               "GITHUB_REF": W.FIXED["ref"], "GITHUB_ACTOR_ID": W.FIXED["actor_id"],
               "GITHUB_RUN_ATTEMPT": "1", "GITHUB_RUN_ID": "123456", "GITHUB_SHA": "b" * 40}
        event = {"ref": W.FIXED["ref"], "before": "0" * 40, "after": "b" * 40,
                 "created": True, "deleted": False, "forced": False}
        context = W.current_context(env, event)
        for key, value in (("GITHUB_RUN_ATTEMPT", "2"), ("GITHUB_ACTOR_ID", "1"), ("GITHUB_EVENT_NAME", "workflow_dispatch"), ("GITHUB_RUN_ID", "9" * 21)):
            with self.assertRaises(W.Stop):
                W.current_context({**env, key: value}, event)
        for key, value in (("created", False), ("forced", True), ("deleted", True), ("before", "a" * 40)):
            with self.assertRaises(W.Stop):
                W.current_context(env, {**event, key: value})
        for parents, good in (([W.FIXED["controller_parent"]], True),
                              ([], False), (["a" * 40], False),
                              ([W.FIXED["controller_parent"], "a" * 40], False)):
            with tempfile.TemporaryDirectory() as name:
                commit = ("tree " + "c" * 40 + "\n" + "".join("parent " + p + "\n" for p in parents) + "author fixture \u00e9 <fixture@example.invalid> 0 +0000\n\nfixture\n").encode()
                with mock.patch.object(W, "controls", return_value={"context": context}), \
                     mock.patch.object(W, "git_read", side_effect=[b"b" * 40 + b"\n", commit]), \
                     mock.patch.object(W, "COMMANDS", []):
                    if good:
                        self.assertEqual(W.authorize(Path(name), Path(name)), 0)
                    else:
                        with self.assertRaises(W.Stop):
                            W.authorize(Path(name), Path(name))

        workflow_path = HERE.parent / ".github/workflows/hash-existing-inputs.yml"
        workflow = W.checked(workflow_path, W.SMALL).decode("utf-8")
        assignment = '          P196_EVIDENCE="${RUNNER_TEMP}/p196-fixed11277-sha256"\n'
        exclusive = '          test ! -e "$P196_EVIDENCE"\n'
        mkdir = '          mkdir -m 700 "$P196_EVIDENCE"\n'
        publish = '          printf \'P196_EVIDENCE=%s\\n\' "$P196_EVIDENCE" >> "$GITHUB_ENV"\n'
        first_step = "      - name: Initialize exclusive bounded evidence directory\n"

        def step_local_evidence(text):
            if "\njobs:\n" not in text or first_step not in text:
                return False
            top = text.split("\njobs:\n", 1)[0]
            start = text.index(first_step)
            end = text.find("\n      - name:", start + len(first_step))
            setup = text[start:end if end >= 0 else len(text)]
            required = (assignment, exclusive, mkdir, publish)
            return ("runner." not in top and "  P196_EVIDENCE:" not in top
                    and all(setup.count(item) == 1 for item in required)
                    and [setup.index(item) for item in required]
                    == sorted(setup.index(item) for item in required))

        self.assertTrue(step_local_evidence(workflow))
        invalid_top = "env:\n  P196_EVIDENCE: '${{ runner.temp }}/p196-fixed11277-sha256'\n"
        self.assertFalse(step_local_evidence(workflow.replace("env:\n", invalid_top, 1)))
        self.assertFalse(step_local_evidence(workflow.replace(publish, "", 1)))
        self.assertFalse(step_local_evidence(workflow.replace(assignment, "", 1)))
        self.assertFalse(step_local_evidence(workflow.replace(mkdir + publish, publish + mkdir, 1)))

    def test_09_exact_authority_and_lease_boundaries(self):
        mp = fake_pin("a")
        pins = {name: fake_pin("b") for name in W.PIN_FIELDS}
        issued = "2026-12-28T01:00:00+00:00"; expires = "2026-12-28T02:00:00+00:00"
        expected = W.subject(mp, pins["source"])
        source = {"schema": W.SCHEMA + ".source-approval.v1", "status": "APPROVED_SOURCE_ONLY",
                  "issuer_agent": 301, "actual_complete_source_read": True,
                  "subject": {"source_manifest": mp, "scope": W.FIXED["scope"]}}
        inp = {"schema": W.SCHEMA + ".input-approval.v1", "status": "APPROVED_EXACT_EXISTING_FILE_HASH_INPUT",
               "issuer_agent": 301, "subject": expected}
        auth = {"schema": W.SCHEMA + ".authority.v1", "status": "AUTHORIZED_SINGLE_READ_ONLY_HASH_ATTEMPT",
                "issuer_agent": 301, "subject": expected, "assembly_fence": W.FIXED["assembly_fence"],
                "transport_fence": W.FIXED["transport_fence"], "max_runs": 1, "max_attempt": 1,
                "max_objects": 838, "max_unique_bytes": 284116281, "source_approval": pins["source"],
                "input_approval": pins["input"], "issued_at": issued, "expires_at": expires,
                "assembly_task": "assembly-fixture", "transport_task": "transport-fixture"}
        docs = {"source": source, "input": inp, "authority": auth}
        for key, original, fence, schema, task in (
                ("lease", "lease_original", W.FIXED["assembly_fence"], "p196.root.assembly-lease-evidence.v1", "assembly-fixture"),
                ("transport_lease", "transport_lease_original", W.FIXED["transport_fence"], "p196.root.transport-lease-evidence.v1", "transport-fixture")):
            auth[key] = pins[key]; auth[original] = pins[original]
            docs[key] = {"schema": schema, "agent_id": 301, "fence": fence, "task": task,
                         "original_evidence": pins[original], "observed_at": "2026-12-28T00:59:00+00:00",
                         "expires_at": "2026-12-28T01:14:00+00:00"}
            docs[original] = {"explicitly_synthetic": True}
        now = W.instant(issued) + 1
        self.assertEqual(W.approve(docs, pins, mp, now, 270), expected)
        for key, value in (("assembly_fence", 18), ("transport_fence", 20), ("max_runs", 2),
                           ("max_objects", 837), ("max_unique_bytes", 284116282), ("source_approval", None)):
            bad = copy.deepcopy(docs); bad["authority"][key] = value
            with self.assertRaises(W.Stop):
                W.approve(bad, pins, mp, now, 270)
        with self.assertRaises(W.Stop):
            W.approve(docs, pins, mp, W.instant(expires), 0)
        with self.assertRaises(W.Stop):
            W.approve(docs, pins, mp, W.instant(expires) - 1, 270)
        bad = copy.deepcopy(docs); bad["input"]["status"] = None
        with self.assertRaises(W.Stop):
            W.approve(bad, pins, mp, now)
        bad = copy.deepcopy(docs); bad["lease"]["expires_at"] = issued
        with self.assertRaises(W.Stop):
            W.approve(bad, pins, mp, now)

    def test_10_bounded_git_receipts_without_processes(self):
        class Process:
            def __init__(self, stdout, stderr, payload, err, rc, timeout):
                stdout.write(payload); stderr.write(err)
                self.returncode = rc; self.timeout = timeout; self.waits = 0
            def wait(self, timeout):
                self.waits += 1
                if self.timeout and self.waits == 1:
                    raise W.subprocess.TimeoutExpired("explicit synthetic Git fixture", timeout)
                return self.returncode
            def kill(self):
                self.returncode = -9
            def poll(self):
                return self.returncode
        cases = [(b"a" * 40 + b"\n", b"", 0, False, True),
                 (b"", b"fatal: unable to create threaded lstat: Resource temporarily unavailable\n", 128, False, False),
                 (b"", b"", 0, True, False), (b"x" * 129, b"", 0, False, False)]
        for payload, err, rc, timeout, good in cases:
            with tempfile.TemporaryDirectory() as name, mock.patch.object(W, "COMMANDS", []):
                root = Path(name)
                def popen(argv, stdout, stderr, env):
                    self.assertIn("core.preloadIndex=false", argv)
                    self.assertEqual(env["GIT_OPTIONAL_LOCKS"], "0")
                    return Process(stdout, stderr, payload, err, rc, timeout)
                with mock.patch.object(W.subprocess, "Popen", side_effect=popen):
                    if good:
                        self.assertEqual(W.git_read(root, ["rev-parse", "HEAD"], "fixture", root, 128), payload)
                    else:
                        with self.assertRaises(W.Stop):
                            W.git_read(root, ["rev-parse", "HEAD"], "fixture", root, 128)
                self.assertEqual(len(W.COMMANDS), 1)
                self.assertEqual((root / "git-fixture.stdout").read_bytes(), payload)
                self.assertEqual((root / "git-fixture.stderr").read_bytes(), err)
                receipt = W.parse((root / "git-fixture.json").read_bytes())
                self.assertEqual(base64.b64decode(receipt["stderr"]["body"]), err)
        with tempfile.TemporaryDirectory() as name, mock.patch.object(W, "COMMANDS", []), self.assertRaises(W.Stop):
            W.git_read(Path(name), ["fetch", "origin"], "forbidden", Path(name), 128)

    def test_11_complete_terminal_frame_and_absences(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            report = {"rows": [], "complete": False, "native_acceptance": False}
            (root / "results.json").write_bytes(W.canonical(report))
            (root / "hash-rows.jsonl").write_bytes(b"")
            env = {"P196_SOURCE_MANIFEST": json.dumps(fake_pin("a")), "P196_BINDING": json.dumps(fake_pin("b"))}
            with mock.patch.dict(os.environ, env):
                value, raw = W.terminal_value(root)
                self.assertIn("tests.json", value["absent"])
                self.assertEqual(value["row_journal_exact_reconstruction"]["identity"], W.identity(b""))
                self.assertNotIn("hash-rows.jsonl", value["records"])
                capture = type("Capture", (), {"buffer": io.BytesIO()})()
                with mock.patch.object(W.sys, "stdout", capture):
                    self.assertEqual(W.emit(root), 0)
                output = capture.buffer.getvalue()
                lines = output.splitlines()
                begin, end = b"P196_11277_SHA256_BEGIN_V1 ", b"P196_11277_SHA256_END_V1 "
                self.assertTrue(lines[0].startswith(begin) and lines[-1].startswith(end))
                envelope = W.parse(lines[0][len(begin):])
                self.assertEqual(W.parse(lines[-1][len(end):]), envelope)
                prefix = b"P196_11277_SHA256_PART_V1 "
                parts = [W.parse(line[len(prefix):]) for line in lines[1:-1] if line.startswith(prefix)]
                self.assertEqual([part["index"] for part in parts], list(range(envelope["parts"])))
                self.assertTrue(all(len(part["body"]) <= 49152 for part in parts))
                encoded = "".join(part["body"] for part in parts)
                self.assertEqual(len(encoded), envelope["encoded_bytes"])
                decoded = base64.b64decode(encoded, validate=True)
                self.assertEqual(W.identity(decoded), envelope["identity"])
                self.assertEqual(decoded, raw)
                self.assertLessEqual(len(output), W.FIXED["terminal_frame_bytes"])
                (root / "hash-rows.jsonl").write_bytes(b"unmatched retained prefix\n")
                value, _ = W.terminal_value(root)
                self.assertIn("hash-rows.jsonl", value["records"])
                self.assertIsNone(value["row_journal_exact_reconstruction"])
                (root / "tests.stderr").write_bytes(b"x" * (W.FIXED["auxiliary_terminal_bytes"] + 1))
                with self.assertRaises(W.Stop):
                    W.terminal_value(root)
                self.assertTrue((root / "tests.stderr").is_file())

    def test_12_all838_result_requirement_explicit_identity_model(self):
        # Synthetic acceptance-predicate model only: zero SHA strings do not claim body hashing.
        rows = self.manifest["rows"]
        model = [expected_result(row, index) for index, row in enumerate(rows)]
        W.validate_results(model, rows)
        with self.assertRaises(W.Stop):
            W.validate_results(model[:-1], rows)
        changes = {"index": 1, "bytes_read": model[0]["bytes_read"] + 1, "sha256": None,
                   "actual_git_blob": "0" * 40, "mode": "100755", "status": "FAILED",
                   "stable": False, "error": {"message": "synthetic failure"}, "alias_count": 0}
        for key, value in changes.items():
            bad = copy.deepcopy(model); bad[0][key] = value
            with self.subTest(field=key), self.assertRaises(W.Stop):
                W.validate_results(bad, rows)

if __name__ == "__main__":
    W.limits(45)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(WorkerTests)
    if suite.countTestCases() != 12:
        raise SystemExit("exact twelve-method fixture required")
    started = time.monotonic()
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    record = {"schema": W.SCHEMA + ".tests.v1", "tests_run": result.testsRun,
              "successful": result.wasSuccessful() and result.testsRun == 12 and not FORBIDDEN,
              "failures": len(result.failures), "errors": len(result.errors),
              "skipped": len(result.skipped), "expected_failures": len(result.expectedFailures),
              "unexpected_successes": len(result.unexpectedSuccesses), "forbidden_attempts": FORBIDDEN,
              "elapsed_seconds": round(time.monotonic() - started, 6),
              "tested_sources": {name: W.identity((HERE / name).read_bytes()) for name in ("worker.py", "test_worker.py")},
              "fixture_scope": "owned synthetic files and metadata; no real Git/process/network/selected body access",
              "explicit_models": ["manifest identity stub for semantic rejections", "synthetic result identities"],
              "native_acceptance": False}
    W.write_new(Path(os.environ["P196_EVIDENCE"]), "tests.json", W.canonical(record))
    raise SystemExit(0 if record["successful"] else 1)
