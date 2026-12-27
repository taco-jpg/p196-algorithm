#!/usr/bin/env python3
"""Finite synthetic checks; no provider, compiler, carrier evaluation or original calls."""
import base64
import importlib.util
import io
import os
from pathlib import Path
import tempfile
import time
import unittest
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("exact_carrier", HERE / "assembler.py")
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)
class Response:
    def __init__(self, body, status=200):
        self.body, self.status = io.BytesIO(body), status
        self.headers = {}
    def read(self, count):
        return self.body.read(count)
    def close(self):
        self.body.close()
class Opener:
    def __init__(self, response=None, error=None):
        self.response, self.error, self.calls = response, error, 0
    def open(self, request, timeout):
        self.calls += 1
        if self.error:
            raise self.error
        return self.response
def blob(raw):
    pin = A.identity(raw)
    return {"sha": pin["git_blob"], "size": len(raw), "encoding": "base64",
            "content": base64.b64encode(raw).decode("ascii")}, pin
def context():
    env = {"GITHUB_REPOSITORY": A.FIXED["repository"], "GITHUB_EVENT_NAME": "push",
           "GITHUB_REF": "refs/heads/" + A.FIXED["workflow_branch"], "GITHUB_RUN_ATTEMPT": "1",
           "GITHUB_RUN_ID": "123456", "GITHUB_SHA": "a" * 40}
    event = {"ref": env["GITHUB_REF"], "after": env["GITHUB_SHA"], "before": "0" * 40,
             "created": True, "forced": False, "deleted": False}
    return env, event
def approvals():
    mp = A.identity(b"manifest")
    pins = {k: A.identity(k.encode()) for k in ("source", "input", "authority", "lease")}
    subject = A.fixed_subject(mp, pins["source"])
    docs = {
        "source": {"schema": "p196.archive139.carrier-assembler.source-approval.v1",
                   "status": "APPROVED_SOURCE_ONLY", "issuer_agent": 301,
                   "subject": {"source_manifest": mp, "scope": "EXACT_DATA_ONLY_GIT_OBJECT_ASSEMBLY"}},
        "input": {"schema": "p196.archive139.carrier-assembler.input-approval.v1",
                  "status": "APPROVED_EXACT_DATA_ASSEMBLY_INPUT", "issuer_agent": 301,
                  "subject": subject, "github_actor_id": "123"},
        "authority": {"schema": "p196.archive139.carrier-assembler.authority.v1",
                      "status": "AUTHORIZED_SINGLE_ATTEMPT", "issuer_agent": 301, "transport_fence": 18,
                      "source_approval": pins["source"], "input_approval": pins["input"], "lease": pins["lease"],
                      "subject": subject, "max_runs": 1, "max_attempt": 1, "transport_task": "synthetic",
                      "issued_at": "2026-01-01T00:00:00Z", "expires_at": "2026-01-01T01:00:00Z"},
        "lease": {"schema": "p196.root.transport-lease-evidence.v1", "agent_id": 301, "fence": 18,
                  "task": "synthetic", "observed_at": "2025-12-31T23:59:00Z",
                  "expires_at": "2026-01-01T00:14:00Z", "original_evidence": A.identity(b"synthetic-lease")}
    }
    return docs, pins, mp
class ExactCarrierTests(unittest.TestCase):
    def setUp(self):
        A.DEADLINE = time.monotonic() + 100
        A.INTERRUPTED = None
    def test_01_known_hash_vector(self):
        pin = A.identity(b"abc")
        self.assertTrue(pin["bytes"] == 3)
        self.assertTrue(pin["sha256"] == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
        self.assertTrue(pin["git_blob"] == "f2ba8f84ab5c1bce84a7b441cb1959cfc7093b7f")
    def test_02_duplicate_json_rejected(self):
        with self.assertRaises(A.Stop):
            A.parse_json(b'{"a":1,"a":2}')
    def test_03_exact_index_and_offsets(self):
        raw = (HERE / "parts-index.json").read_bytes()
        A.exact_identity(raw, A.INDEX_PIN)
        parts = A.fixed_index(A.parse_json(raw))
        self.assertTrue(len(parts) == 12 and sum(p["identity"]["bytes"] for p in parts) == 15698823)
    def test_04_offset_gap_rejected(self):
        value = A.parse_json((HERE / "parts-index.json").read_bytes())
        value["parts"][1]["byte_offset"] += 1
        with self.assertRaises(A.Stop):
            A.fixed_index(value)
    def test_05_reordered_parts_rejected(self):
        value = A.parse_json((HERE / "parts-index.json").read_bytes())
        value["parts"][0], value["parts"][1] = value["parts"][1], value["parts"][0]
        with self.assertRaises(A.Stop):
            A.fixed_index(value)
    def test_06_changed_whole_rejected(self):
        value = A.parse_json((HERE / "parts-index.json").read_bytes())
        value["whole"]["sha256"] = "0" * 64
        with self.assertRaises(A.Stop):
            A.fixed_index(value)
    def test_07_complete_base64_roundtrip(self):
        response, pin = blob(b"\x00example\n\xff")
        response["content"] = response["content"][:4] + "\r\n" + response["content"][4:]
        self.assertTrue(A.decode_blob(response, pin, 64) == b"\x00example\n\xff")
    def test_08_malformed_base64_rejected(self):
        response, pin = blob(b"abc")
        response["content"] = "!!!!"
        with self.assertRaises(A.Stop):
            A.decode_blob(response, pin, 64)
    def test_09_wrong_blob_digest_rejected(self):
        response, pin = blob(b"abc")
        response["sha"] = "0" * 40
        with self.assertRaises(A.Stop):
            A.decode_blob(response, pin, 64)
    def test_10_decoded_limit_rejected(self):
        response, pin = blob(b"abc")
        with self.assertRaises(A.Stop):
            A.decode_blob(response, pin, 2)
    def test_11_exact_first_push(self):
        env, event = context()
        self.assertTrue(A.validate_context(env, event)["GITHUB_SHA"] == "a" * 40)
    def test_12_nonfirst_push_rejected(self):
        env, event = context()
        event["before"] = "b" * 40
        with self.assertRaises(A.Stop):
            A.validate_context(env, event)
    def test_13_second_attempt_rejected(self):
        env, event = context()
        env["GITHUB_RUN_ATTEMPT"] = "2"
        with self.assertRaises(A.Stop):
            A.validate_context(env, event)
    def test_14_forced_deleted_or_wrong_branch_rejected(self):
        for change in ("forced", "deleted", "ref"):
            env, event = context()
            event[change] = "refs/heads/main" if change == "ref" else True
            with self.assertRaises(A.Stop):
                A.validate_context(env, event)
    def test_15_exact_root_approval_shape(self):
        docs, pins, mp = approvals()
        result = A.validate_approvals(docs, pins, mp, "123", A.instant("2026-01-01T00:01:00Z"))
        self.assertTrue(result["authority"] == pins["authority"])
    def test_16_expired_authority_rejected(self):
        docs, pins, mp = approvals()
        with self.assertRaises(A.Stop):
            A.validate_approvals(docs, pins, mp, "123", A.instant("2026-01-01T01:00:00Z"))
    def test_17_wrong_fence_rejected(self):
        docs, pins, mp = approvals()
        docs["authority"]["transport_fence"] = 17
        with self.assertRaises(A.Stop):
            A.validate_approvals(docs, pins, mp, "123", A.instant("2026-01-01T00:01:00Z"))
    def test_18_generic_pass_is_not_input_approval(self):
        docs, pins, mp = approvals()
        docs["input"]["status"] = "PASS"
        with self.assertRaises(A.Stop):
            A.validate_approvals(docs, pins, mp, "123", A.instant("2026-01-01T00:01:00Z"))
    def test_19_symlink_read_rejected(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            (root / "real").write_bytes(b"x")
            (root / "link").symlink_to(root / "real")
            with self.assertRaises(A.Stop):
                A.read_file(root / "link", 32)
    def test_20_oversized_read_is_not_truncated_success(self):
        with tempfile.TemporaryDirectory() as name:
            target = Path(name) / "x"
            target.write_bytes(b"12345")
            with self.assertRaises(A.Stop):
                A.read_file(target, 4)
    def test_21_redirect_handler_never_follows(self):
        self.assertIsNone(A.NoRedirect().redirect_request(None, None, 302, "redirect", {}, "https://example.invalid"))
    def test_22_http_overflow_retains_only_cap_plus_one(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            opener = Opener(Response(b"x" * 100))
            api = A.API(root, "synthetic-token", lambda: None, opener)
            with self.assertRaises(A.Stop):
                api.request("overflow", "GET", "/git/blobs/" + "a" * 40, cap=8)
            self.assertTrue(len((root / "http-01-overflow.json").read_bytes()) == 9)
            ledger = A.parse_json((root / "http-ledger.jsonl").read_bytes())
            self.assertFalse(ledger["response_complete"])
            self.assertTrue(opener.calls == 1)
    def test_23_http_status_failure_retains_complete_body(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            opener = Opener(Response(b'{"message":"redirect"}', 302))
            api = A.API(root, "synthetic-token", lambda: None, opener)
            with self.assertRaises(A.Stop):
                api.request("redirect", "GET", "/git/blobs/" + "a" * 40)
            self.assertTrue((root / "http-01-redirect.json").read_bytes() == b'{"message":"redirect"}')
            self.assertTrue(opener.calls == 1)
    def test_24_no_retry_or_credential_serialization(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            opener = Opener(error=OSError("synthetic transport error"))
            api = A.API(root, "synthetic-token", lambda: None, opener)
            with self.assertRaises(OSError):
                api.request("failed", "GET", "/git/blobs/" + "a" * 40)
            self.assertTrue(opener.calls == 1)
            self.assertTrue(all(b"synthetic-token" not in p.read_bytes() for p in root.iterdir() if p.is_file()))
    def test_25_bad_first_part_cannot_reach_post(self):
        calls = []
        class FakeAPI:
            def __init__(self, *args, **kwargs):
                pass
            def request(self, role, method, *args, **kwargs):
                calls.append(method)
                return blob(b"wrong first part")[0]
        old_api, old_tests = A.API, A.tests_passed
        old_token = os.environ.get("GITHUB_TOKEN")
        try:
            A.API, A.tests_passed = FakeAPI, lambda root: None
            os.environ["GITHUB_TOKEN"] = "synthetic-token"
            with tempfile.TemporaryDirectory() as name:
                root = Path(name)
                rc = A.assemble(root, root, {"binding": {}})
                self.assertTrue(rc == 1 and calls == ["GET"])
                self.assertTrue(A.parse_json((root / "assembly.json").read_bytes())["status"] == "FAILED")
        finally:
            A.API, A.tests_passed = old_api, old_tests
            if old_token is None:
                os.environ.pop("GITHUB_TOKEN", None)
            else:
                os.environ["GITHUB_TOKEN"] = old_token
    def test_26_failed_test_exit_blocks_publication(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            A.write_new(root, "tests.json", A.canonical({"schema": "p196.archive139.carrier-assembler.tests.v1",
                "tests_run": A.TEST_COUNT, "successful": True, "failures": 0, "errors": 0, "skipped": 0,
                "test_names": ["case" + str(i) for i in range(A.TEST_COUNT)]}))
            A.write_new(root, "test-exit.json", A.canonical({"command": "tests", "returncode": 1}))
            with self.assertRaises(A.Stop):
                A.tests_passed(root)
if __name__ == "__main__":
    A.begin_limits(45)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(ExactCarrierTests)
    names = [test.id() for test in suite]
    if len(names) != A.TEST_COUNT:
        raise SystemExit("unexpected synthetic-test count")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    summary = {"schema": "p196.archive139.carrier-assembler.tests.v1", "tests_run": result.testsRun,
               "successful": result.wasSuccessful() and result.testsRun == A.TEST_COUNT,
               "failures": len(result.failures), "errors": len(result.errors), "skipped": len(result.skipped),
               "test_names": names, "compiler_invocations": 0, "network_requests": 0,
               "assembler_source": A.identity((HERE / "assembler.py").read_bytes()),
               "test_source": A.identity(Path(__file__).read_bytes())}
    root = Path(os.environ["RUNNER_TEMP"]) / A.OUTPUT_NAME
    A.write_new(root, "tests.json", A.canonical(summary))
    raise SystemExit(0 if summary["successful"] and not result.skipped else 1)
