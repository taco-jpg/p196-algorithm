#!/usr/bin/env python3
"""Owned in-memory HTTP fixtures only. No API constructor may reach a socket."""
import copy
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
FORBIDDEN = []
def audit(event, args):
    if event.startswith(("socket.", "subprocess.", "os.exec", "os.spawn", "os.posix_spawn")) or event in ("os.system", "os.fork"):
        FORBIDDEN.append(event)
        raise RuntimeError("forbidden external operation in fixture")
sys.addaudithook(audit)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
manifest = json.loads((HERE / "source-manifest.json").read_text(encoding="utf-8"))
for name in ("repair.py", "test_repair.py", "input.json"):
    raw = (HERE / name).read_bytes()
    if pin(raw) != manifest["files"][name]:
        raise RuntimeError("fixture source identity mismatch: " + name)
    if name.endswith(".py"):
        compile(raw, str(HERE / name), "exec")
spec = importlib.util.spec_from_file_location("fixed_repair", HERE / "repair.py")
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)
SUBJECT = R.validate_input(R.parse((HERE / "input.json").read_bytes()))

def tree_response(node, before=False):
    key = "before" if before else "after"
    return R.encode({"sha": node[key], "truncated": False, "tree": node[key + "_entries"]})

class FakeAPI:
    def __init__(self, missing=(), bad_post=False, bad_read=False, denied=False):
        self.missing = set(missing)
        self.created = set()
        self.calls = []
        self.bad_post, self.bad_read, self.denied = bad_post, bad_read, denied
    def request(self, method, path, raw=b"", subject=None):
        self.calls.append((method, path, raw, subject))
        if method == "POST":
            node = next(n for n in SUBJECT["nodes"] if n["after"] == subject)
            if raw != R.encode({"tree": R.entries(node["after_entries"])}):
                raise AssertionError("changed POST body")
            self.created.add(subject)
            return (500 if self.bad_post else 201), R.encode({"sha": subject})
        sha = path.rsplit("/", 1)[1]
        for node in SUBJECT["nodes"]:
            if sha == node["before"]:
                return 200, tree_response(node, True)
            if sha == node["after"]:
                if self.denied:
                    return 403, b'{"message":"denied"}'
                if sha in self.missing and sha not in self.created:
                    return 404, b'{"message":"not found"}'
                if self.bad_read and sha in self.created:
                    return 404, b'{"message":"still absent"}'
                return 200, tree_response(node)
        raise AssertionError("unexpected fixture endpoint")

class Response:
    def __init__(self, status, raw, encoding="identity"):
        self.status, self.raw, self.offset, self.encoding = status, raw, 0, encoding
    def getheader(self, name, default=None):
        return {"Content-Length": str(len(self.raw)), "Content-Encoding": self.encoding}.get(name, default)
    def getheaders(self):
        return [("Content-Length", str(len(self.raw))), ("Content-Type", "application/json"), ("X-GitHub-Request-Id", "fixture")]
    def read(self, count):
        result = self.raw[self.offset:self.offset + count]
        self.offset += len(result)
        return result
class Connection:
    def __init__(self, response):
        self.response, self.sent, self.closed = response, [], False
    def request(self, *args, **kwargs):
        self.sent.append((args, kwargs))
    def getresponse(self):
        return self.response
    def close(self):
        self.closed = True

class Tests(unittest.TestCase):
    def test_01_actual_fixed_input_and_six_hashes(self):
        self.assertEqual(R.identity((HERE / "input.json").read_bytes()), R.INPUT_PIN)
        self.assertEqual(R.tree_identity([]), "4b825dc642cb6eb9a060e54bf8d69288fbee4904")
        for node in SUBJECT["nodes"]:
            for side in ("before", "after"):
                self.assertEqual(R.tree_identity(node[side + "_entries"]), node[side])
        self.assertEqual([len(n["after_entries"]) for n in SUBJECT["nodes"]], [11, 10, 13])

    def test_02_reject_changed_input_and_duplicate_names(self):
        broken = copy.deepcopy(SUBJECT)
        broken["nodes"][0]["after_entries"][0]["sha"] = "0" * 40
        with self.assertRaises(R.Stop):
            R.validate_input(broken)
        with self.assertRaises(R.Stop):
            R.entries(SUBJECT["nodes"][0]["after_entries"] * 2)
        with self.assertRaises(R.Stop):
            R.parse(b'{"sha":1,"sha":2}')

    def test_03_all_existing_has_zero_posts(self):
        api = FakeAPI()
        result = R.repair(SUBJECT, api)
        self.assertEqual(len(api.calls), 6)
        self.assertEqual(len(result["skipped"]), 3)
        self.assertEqual(result["created"], [])
        self.assertTrue(all(call[0] == "GET" for call in api.calls))

    def test_04_only_research_missing_has_one_exact_post(self):
        subject = SUBJECT["nodes"][1]["after"]
        api = FakeAPI([subject])
        result = R.repair(SUBJECT, api)
        self.assertEqual(len(api.calls), 8)
        posts = [c for c in api.calls if c[0] == "POST"]
        self.assertEqual(len(posts), 1)
        self.assertEqual(posts[0][3], subject)
        self.assertEqual(result["created"], [subject])
        self.assertEqual(len(result["after"]), 3)

    def test_05_all_missing_stays_at_twelve_and_three(self):
        api = FakeAPI(n["after"] for n in SUBJECT["nodes"])
        result = R.repair(SUBJECT, api)
        self.assertEqual(len(api.calls), R.MAX_REQUESTS)
        self.assertEqual(len(result["created"]), R.MAX_POSTS)
        self.assertEqual([c[3] for c in api.calls if c[0] == "POST"], [n["after"] for n in SUBJECT["nodes"]])

    def test_06_denial_post_error_and_failed_get_never_retry(self):
        for api in (FakeAPI(denied=True), FakeAPI([SUBJECT["nodes"][0]["after"]], bad_post=True),
                    FakeAPI([SUBJECT["nodes"][0]["after"]], bad_read=True)):
            with self.assertRaises(R.Stop):
                R.repair(SUBJECT, api)
            self.assertLessEqual(sum(c[0] == "POST" for c in api.calls), 1)
            if api.denied:
                self.assertEqual(sum(c[0] == "POST" for c in api.calls), 0)

    def test_07_complete_raw_get_and_token_not_recorded(self):
        raw = tree_response(SUBJECT["nodes"][0])
        response, token = Response(200, raw), "owned-fixture-token"
        connection = Connection(response)
        with tempfile.TemporaryDirectory() as tmp:
            evidence = R.Evidence(Path(tmp))
            api = R.API(token, evidence, time.time() + 600, SUBJECT)
            with mock.patch.object(R.http.client, "HTTPSConnection", return_value=connection):
                status, actual = api.request("GET", R.PREFIX + "/" + SUBJECT["nodes"][0]["after"])
            self.assertEqual((status, actual), (200, raw))
            self.assertEqual((Path(tmp) / "http-01.response.bin").read_bytes(), raw)
            self.assertTrue(api.calls[0]["complete"])
            self.assertTrue(connection.closed)
            for path in Path(tmp).iterdir():
                self.assertNotIn(token.encode(), path.read_bytes())

    def test_08_overflow_retains_prefix_and_rejects(self):
        raw = b"x" * (R.MAX_RESPONSE + 20)
        connection = Connection(Response(200, raw))
        with tempfile.TemporaryDirectory() as tmp:
            api = R.API("fixture-token", R.Evidence(Path(tmp)), time.time() + 600, SUBJECT)
            with mock.patch.object(R.http.client, "HTTPSConnection", return_value=connection):
                with self.assertRaises(R.Stop):
                    api.request("GET", R.PREFIX + "/" + SUBJECT["nodes"][0]["after"])
            retained = (Path(tmp) / "http-01.response.bin").read_bytes()
            self.assertEqual(retained, raw[:R.MAX_RESPONSE + 1])
            self.assertTrue(api.calls[0]["overflow"])
            self.assertFalse(api.calls[0]["complete"])
            self.assertEqual(len(connection.sent), 1)

    def test_09_redirect_and_full_error_body(self):
        for status in (302, 403, 422, 500):
            raw = R.encode({"message": "owned error fixture", "status": status})
            connection = Connection(Response(status, raw))
            with tempfile.TemporaryDirectory() as tmp:
                api = R.API("fixture-token", R.Evidence(Path(tmp)), time.time() + 600, SUBJECT)
                with mock.patch.object(R.http.client, "HTTPSConnection", return_value=connection):
                    if status == 302:
                        with self.assertRaises(R.Stop):
                            api.request("GET", R.PREFIX + "/" + SUBJECT["nodes"][0]["after"])
                    else:
                        self.assertEqual(api.request("GET", R.PREFIX + "/" + SUBJECT["nodes"][0]["after"]), (status, raw))
                self.assertEqual((Path(tmp) / "http-01.response.bin").read_bytes(), raw)
                self.assertEqual(len(connection.sent), 1)
                self.assertTrue(connection.closed)

        token = "owned-echo-token"
        connection = Connection(Response(200, token.encode()))
        with tempfile.TemporaryDirectory() as tmp:
            api = R.API(token, R.Evidence(Path(tmp)), time.time() + 600, SUBJECT)
            with mock.patch.object(R.http.client, "HTTPSConnection", return_value=connection):
                with self.assertRaises(R.Stop):
                    api.request("GET", R.PREFIX + "/" + SUBJECT["nodes"][0]["after"])
            self.assertEqual((Path(tmp) / "http-01.response.bin").read_bytes(), b"")
            self.assertFalse(api.calls[0]["complete"])
            self.assertIn("response_withheld", api.calls[0])
            for path in Path(tmp).iterdir():
                self.assertNotIn(token.encode(), path.read_bytes())

    def test_10_exact_endpoint_body_and_single_post_fences(self):
        with tempfile.TemporaryDirectory() as tmp:
            api = R.API("fixture-token", R.Evidence(Path(tmp)), time.time() + 600, SUBJECT)
            for method, path, raw, subject in (
                ("PATCH", "/repos/" + R.REPOSITORY + "/git/refs/heads/main", b"", None),
                ("GET", "https://other.invalid/", b"", None),
                ("POST", R.PREFIX, b"{}", SUBJECT["nodes"][0]["after"]),
                ("POST", R.PREFIX, b"{}", "0" * 40)):
                with self.assertRaises(R.Stop):
                    api.request(method, path, raw, subject)
            self.assertEqual(api.calls, [])
            node = SUBJECT["nodes"][0]
            api.posts.add(node["after"])
            with self.assertRaises(R.Stop):
                api.request("POST", R.PREFIX, R.encode({"tree": R.entries(node["after_entries"])}), node["after"])
            self.assertEqual(api.calls, [])

    def test_11_truncation_response_sha_and_tree_mismatch(self):
        node = SUBJECT["nodes"][0]
        for key, value in (("truncated", True), ("sha", "0" * 40), ("tree", [])):
            response = R.parse(tree_response(node))
            response[key] = value
            with self.assertRaises(R.Stop):
                R.verify_response(R.encode(response), node["after"], node["after_entries"])

    def test_12_file_hash_evidence_no_overwrite_and_deadline(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "value.json"
            path.write_bytes(b"{}\n")
            self.assertEqual(R.checked_file(path, R.identity(b"{}\n")), b"{}\n")
            with self.assertRaises(R.Stop):
                R.checked_file(path, R.identity(b"[]\n"))
            evidence = R.Evidence(Path(tmp) / "evidence")
            evidence.write("once.json", b"{}\n")
            with self.assertRaises(R.Stop):
                evidence.write("once.json", b"{}\n")
            api = R.API("fixture-token", evidence, time.time() - 1, SUBJECT)
            with self.assertRaises(R.Stop):
                api.request("GET", R.PREFIX + "/" + SUBJECT["nodes"][0]["after"])
            self.assertEqual(api.calls, [])

if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Tests)
    if suite.countTestCases() != 12:
        raise RuntimeError("expected exactly twelve methods")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    passed = (result.wasSuccessful() and result.testsRun == 12 and not result.skipped
              and not result.expectedFailures and not result.unexpectedSuccesses and not FORBIDDEN)
    print(json.dumps({"schema": "p196.zero-gap426.fixed-tree-repair.tests.v1", "tests": result.testsRun,
                      "failures": len(result.failures), "errors": len(result.errors), "skips": len(result.skipped),
                      "expected_failures": len(result.expectedFailures), "unexpected_successes": len(result.unexpectedSuccesses),
                      "forbidden_attempts": FORBIDDEN, "complete": passed}), flush=True)
    sys.exit(0 if passed else 1)
