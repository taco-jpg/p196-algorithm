"""Owned, network-free regression cases for the fixed evidence transfer."""
import argparse
import base64
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock
import urllib.error

M = None
BASE = None
TOKEN = "owned-synthetic-job-token-123456789"


class Response:
    def __init__(self, code, raw=b"", headers=None):
        self.code = code
        self.headers = dict(headers or {})
        self.headers.setdefault("Content-Length", str(len(raw)))
        self.stream = io.BytesIO(raw)
        self.closed = False

    def read(self, n):
        return self.stream.read(n)

    def close(self):
        self.closed = True


def run_metadata():
    return {"id": M.TARGET["run_id"], "run_attempt": 1, "head_sha": M.TARGET["head"],
            "head_branch": "main", "event": "push", "status": "completed", "conclusion": "failure",
            "path": M.TARGET["workflow_path"], "repository": {"id": M.REPOSITORY_ID},
            "head_repository": {"id": M.REPOSITORY_ID}}


def artifact_metadata():
    return {"id": M.TARGET["artifact_id"], "name": M.TARGET["artifact_name"],
            "size_in_bytes": M.TARGET["archive"]["bytes"], "expired": False,
            "digest": "sha256:" + M.TARGET["archive"]["sha256"],
            "url": M.ARTIFACT_URL, "archive_download_url": M.ZIP_URL,
            "workflow_run": {"id": M.TARGET["run_id"], "head_sha": M.TARGET["head"],
                             "head_branch": "main", "repository_id": M.REPOSITORY_ID,
                             "head_repository_id": M.REPOSITORY_ID}}


class Network:
    """Every response is an owned byte string; no socket is opened."""
    location = "https://owned.blob.core.windows.net/owned?sig=synthetic-only"

    def __init__(self, raw):
        self.raw = raw
        self.calls = []
        self.responses = []
        self.posts = 0
        self.fail_post = None
        self.delivery_code = 200
        self.run = None
        self.artifact = None

    def open(self, request, timeout):
        method, url = request.get_method(), request.full_url
        self.calls.append((method, url, dict(request.header_items()), timeout))
        if method == "GET" and url == M.RUN_URL:
            response = Response(200, M.encode(self.run or run_metadata()))
        elif method == "GET" and url == M.ARTIFACT_URL:
            response = Response(200, M.encode(self.artifact or artifact_metadata()))
        elif method == "GET" and url == M.ZIP_URL:
            response = Response(302, b"", {"Location": self.location})
        elif method == "GET" and url == self.location:
            assert not any(k.lower() == "authorization" for k in dict(request.header_items()))
            response = Response(self.delivery_code, self.raw)
        elif method == "POST" and url == M.BLOB_URL:
            self.posts += 1
            if self.posts == self.fail_post:
                raise urllib.error.URLError("owned error containing " + TOKEN)
            value = M.parse(request.data)
            assert value["encoding"] == "utf-8"
            body = value["content"].encode("ascii")
            response = Response(201, M.encode({"sha": M.identity(body)["git_blob"]}))
        else:
            raise AssertionError("unselected owned request")
        self.responses.append(response)
        return response


def target_for(raw):
    target = copy.deepcopy(M.TARGET)
    target["archive"] = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
    return target


def selected():
    value = copy.deepcopy(BASE)
    value["main_before"] = {"commit": "a" * 40, "tree": "b" * 40}
    value["source_review"] = M.identity(b"owned synthetic review\n")
    return value


def event_and_env():
    env = {
        "GITHUB_REPOSITORY": M.REPOSITORY, "GITHUB_REPOSITORY_ID": str(M.REPOSITORY_ID),
        "GITHUB_ACTOR_ID": str(M.ACTOR_ID), "GITHUB_RUN_ATTEMPT": "1",
        "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/main",
        "GITHUB_SHA": "c" * 40, "GITHUB_WORKFLOW_SHA": "c" * 40,
        "GITHUB_RUN_ID": "999999", "GITHUB_WORKFLOW_REF":
            M.REPOSITORY + "/" + M.WORKFLOW_PATH + "@refs/heads/main",
    }
    event = {"created": False, "deleted": False, "forced": False, "ref": "refs/heads/main",
             "before": "a" * 40, "after": "c" * 40,
             "repository": {"id": M.REPOSITORY_ID, "full_name": M.REPOSITORY},
             "sender": {"id": M.ACTOR_ID}}
    return event, env


class TransferTests(unittest.TestCase):
    def test_01_partition_reassembly_and_all_identities(self):
        raw = bytes(range(256)) * 4096 + b"last"
        with mock.patch.object(M, "TARGET", target_for(raw)):
            rows = list(M.chunks(raw))
            self.assertEqual(len(rows), 3)
            decoded = [M.parse(body) for body, _ in rows]
            rebuilt = b"".join(base64.b64decode(x["content"], validate=True) for x in decoded)
            self.assertEqual(rebuilt, raw)
            for i, ((body, row), value) in enumerate(zip(rows, decoded)):
                self.assertEqual(row["index"], i)
                self.assertEqual(row["offset"], i * 524288)
                self.assertEqual(M.identity(body), row["text_identity"])
                self.assertEqual(M.identity(base64.b64decode(value["content"])), row["raw_identity"])
                self.assertLessEqual(row["raw_identity"]["bytes"], 524288)
                self.assertLessEqual(len(body), M.LIMITS["encoded_chunk_bytes"])

    def test_02_fixed_targets_endpoints_and_delivery_hosts(self):
        value = selected()
        M.validate_selection(value)
        for field in ("artifact_id", "run_id", "head"):
            wrong = copy.deepcopy(value)
            wrong["target"][field] = "wrong"
            with self.assertRaises(M.Stop):
                M.validate_selection(wrong)
        for url in ("http://owned.blob.core.windows.net/a", "https://api.github.com/a",
                    "https://owned.blob.core.windows.net.attacker.invalid/a",
                    "https://user:pass@owned.blob.core.windows.net/a",
                    "https://owned.blob.core.windows.net:8443/a",
                    "https://owned.blob.core.windows.net/a#fragment"):
            with self.assertRaises((M.Stop, ValueError)):
                M.delivery_url(url)
        self.assertEqual(M.delivery_url(Network.location), Network.location)
        relay = M.Relay(TOKEN, {}, opener=Network(b""), clock=lambda: 0)
        for method, url, category in (("PATCH", M.BLOB_URL, "blob_posts"),
                                     ("POST", M.API + "/git/refs", "blob_posts"),
                                     ("GET", M.ZIP_URL, "metadata_gets"),
                                     ("GET", M.API + "/actions/jobs/1/logs", "metadata_gets")):
            with self.assertRaises(M.Stop):
                relay.once(method, url, category, b"{}" if method != "GET" else None)
        self.assertEqual(relay.counts["requests"], 0)

    def test_03_metadata_failures_precede_archive_request(self):
        for field, wrong in (("run_attempt", 2), ("head_sha", "d" * 40),
                             ("conclusion", "success"), ("status", "in_progress")):
            network = Network(b"")
            network.run = run_metadata()
            network.run[field] = wrong
            relay = M.Relay(TOKEN, {}, opener=network, clock=lambda: 0)
            with self.assertRaises(M.Stop):
                relay.execute()
            self.assertEqual(relay.counts["archive_gets"], 0)
            self.assertEqual(relay.counts["blob_posts"], 0)
        value = artifact_metadata()
        for field, wrong in (("id", 1), ("expired", True), ("digest", "sha256:" + "0" * 64),
                             ("size_in_bytes", M.TARGET["archive"]["bytes"] + 1)):
            bad = copy.deepcopy(value)
            bad[field] = wrong
            with self.assertRaises(M.Stop):
                M.verify_artifact(bad)

    def test_04_exact_push_context_and_missing_bindings(self):
        value = selected()
        event, env = event_and_env()
        self.assertEqual(M.event_binding(value, event, env)["run_id"], 999999)
        for field, wrong in (("created", True), ("forced", True), ("deleted", True),
                             ("before", "0" * 40), ("after", "a" * 40)):
            bad = dict(event, **{field: wrong})
            with self.assertRaises(M.Stop):
                M.event_binding(value, bad, env)
        for field, wrong in (("GITHUB_RUN_ATTEMPT", "2"), ("GITHUB_REF", "refs/heads/other"),
                             ("GITHUB_ACTOR_ID", "1"), ("GITHUB_REPOSITORY_ID", "1"),
                             ("GITHUB_WORKFLOW_SHA", "d" * 40)):
            with self.assertRaises(M.Stop):
                M.event_binding(value, event, dict(env, **{field: wrong}))
        for field in ("source_review", "main_before"):
            bad = copy.deepcopy(value)
            bad[field] = None
            with self.assertRaises(M.Stop):
                M.event_binding(bad, event, env)

    def test_05_positive_owned_pipeline_and_authentication_boundary(self):
        raw = b"owned bytes\x00" * 60000
        with mock.patch.object(M, "TARGET", target_for(raw)):
            network = Network(raw)
            plans = []
            relay = M.Relay(TOKEN, {"owned_model": True}, opener=network, clock=lambda: 0,
                            publication_ready=lambda value: plans.append(copy.deepcopy(value)))
            relay.execute()
            self.assertEqual(len(plans), 1)
            self.assertFalse(plans[0]["complete"])
            self.assertEqual(plans[0]["counts"]["blob_posts"], 0)
            self.assertEqual(len(plans[0]["chunks"]), 2)
            self.assertEqual(plans[0]["archive_identity"], M.identity(raw))
            self.assertTrue(relay.complete)
            self.assertEqual(relay.archive_identity, M.identity(raw))
            self.assertEqual(relay.counts["metadata_gets"], 2)
            self.assertEqual(relay.counts["archive_gets"], 1)
            self.assertEqual(relay.counts["signed_delivery_gets"], 1)
            self.assertEqual(relay.counts["blob_posts"], 2)
            self.assertEqual(relay.counts["requests"], 6)
            self.assertTrue(all(x.closed for x in network.responses))
            for method, url, headers, timeout in network.calls:
                auth = next((v for k, v in headers.items() if k.lower() == "authorization"), None)
                self.assertEqual(auth, None if url == network.location else "Bearer " + TOKEN)
                self.assertLessEqual(timeout, 20)
            self.assertNotIn(TOKEN.encode(), M.encode(relay.manifest()))
            self.assertNotIn(b"sig=", M.encode(relay.receipt()))

    def test_06_wrong_archive_bytes_or_overflow_never_publish(self):
        expected = b"owned source bytes"
        for actual in (expected[:-1], expected + b"x", b"X" * len(expected)):
            with mock.patch.object(M, "TARGET", target_for(expected)):
                network = Network(actual)
                relay = M.Relay(TOKEN, {}, opener=network, clock=lambda: 0)
                with self.assertRaises(M.Stop):
                    relay.execute()
                self.assertEqual(relay.counts["blob_posts"], 0)
                self.assertFalse(relay.complete)
                self.assertIsNone(relay.archive_identity)

    def test_07_delivery_rejection_does_not_follow_or_retry(self):
        raw = b"owned"
        with mock.patch.object(M, "TARGET", target_for(raw)):
            network = Network(raw)
            network.delivery_code = 302
            relay = M.Relay(TOKEN, {}, opener=network, clock=lambda: 0)
            with self.assertRaises(M.Stop):
                relay.execute()
            self.assertEqual(relay.counts["signed_delivery_gets"], 1)
            self.assertEqual(relay.counts["blob_posts"], 0)
            self.assertEqual(len(network.calls), 4)
            self.assertTrue(all(x.closed for x in network.responses))

    def test_08_partial_post_failure_has_exact_unknown_counter(self):
        raw = b"z" * (524288 * 2 + 1)
        with mock.patch.object(M, "TARGET", target_for(raw)):
            network = Network(raw)
            network.fail_post = 2
            relay = M.Relay(TOKEN, {}, opener=network, clock=lambda: 0)
            with self.assertRaises(urllib.error.URLError) as found:
                relay.execute()
            relay.failure = M.safe_error(found.exception)
            self.assertEqual(relay.failure, "TRANSPORT_FAILURE")
            self.assertEqual(len(relay.planned), 3)
            self.assertEqual(len(relay.publications), 2)
            self.assertTrue(relay.publications[0]["acknowledged"])
            self.assertFalse(relay.publications[1]["acknowledged"])
            self.assertEqual(relay.publications[1]["outcome"], "REQUEST_OUTCOME_UNKNOWN")
            self.assertEqual(relay.counts["blob_posts"], 2)
            self.assertFalse(relay.complete)
            self.assertNotIn(TOKEN.encode(), M.encode(relay.manifest()))
            self.assertNotIn(TOKEN.encode(), M.encode(relay.receipt()))

    def test_09_deadline_and_request_caps_fail_before_extra_request(self):
        clock = [0]
        network = Network(b"")
        relay = M.Relay(TOKEN, {}, opener=network, clock=lambda: clock[0])
        clock[0] = 300
        with self.assertRaises(M.Stop):
            relay.once("GET", M.RUN_URL, "metadata_gets")
        self.assertEqual(len(network.calls), 0)
        relay = M.Relay(TOKEN, {}, opener=network, clock=lambda: 0)
        relay.counts["archive_gets"] = 1
        with self.assertRaises(M.Stop):
            relay.once("GET", M.ZIP_URL, "archive_gets")
        self.assertEqual(len(network.calls), 0)
        self.assertEqual(M.LIMITS["requests"], 47)
        self.assertEqual(M.LIMITS["blob_posts"], 43)
        self.assertEqual(M.LIMITS["address_space_bytes"], 256 * 1024 * 1024)

    def test_10_response_json_limits_and_redacted_terminal_records(self):
        for raw in (b'{"a":1,"a":2}', b'{"a":NaN}'):
            with self.assertRaises((M.Stop, ValueError)):
                M.parse(raw)
        for response in (Response(200, b"12345"), Response(200, b"123", {"Content-Length": "4"}),
                         Response(200, b"x", {"Content-Encoding": "gzip"})):
            relay = M.Relay(TOKEN, {}, opener=Network(b""), clock=lambda: 0)
            with self.assertRaises(M.Stop):
                relay.body(response, {}, 4)
        self.assertEqual(M.safe_error(RuntimeError(TOKEN)), "UNEXPECTED_FAILURE")
        response = Response(403, TOKEN.encode())
        relay = M.Relay(TOKEN, {}, opener=Network(b""), clock=lambda: 0)
        record = {}
        with self.assertRaises(M.Stop):
            relay.expect(response, record, 200, 65536)
        self.assertNotIn(TOKEN.encode(), M.encode(record))
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "receipt.json"
            with mock.patch("builtins.print"):
                M.emit(path, "OWNED ", {"complete": False}, 1024, TOKEN)
            self.assertEqual(path.read_bytes(), M.encode({"complete": False}))
            with self.assertRaises(FileExistsError), mock.patch("builtins.print"):
                M.emit(path, "OWNED ", {"complete": False}, 1024, TOKEN)
            with self.assertRaises(M.Stop), mock.patch("builtins.print"):
                M.emit(Path(directory) / "private.json", "OWNED ", {"secret": TOKEN}, 1024, TOKEN)

    def test_11_current_archive_size_and_complete_43_post_fit(self):
        size = 22394040
        self.assertEqual(M.TARGET["archive"]["bytes"], size)
        self.assertEqual(M.LIMITS["raw_chunk_bytes"], 524288)
        self.assertEqual(M.LIMITS["chunks"], 43)
        raw = (bytes(range(256)) * ((size + 255) // 256))[:size]
        event, env = event_and_env()
        context = M.event_binding(selected(), event, env)

        class MaxHeadersNetwork(Network):
            def open(self, request, timeout):
                response = super().open(request, timeout)
                for key in ("X-RateLimit-Limit", "X-RateLimit-Remaining", "X-RateLimit-Used",
                            "X-RateLimit-Reset", "Retry-After"):
                    response.headers[key] = "9" * 20
                response.headers["X-GitHub-Request-Id"] = "A" * 128
                return response

        with mock.patch.object(M, "TARGET", target_for(raw)):
            network, plans = MaxHeadersNetwork(raw), []
            relay = M.Relay(TOKEN, context, opener=network, clock=lambda: 0,
                            publication_ready=lambda value: plans.append(copy.deepcopy(value)))
            relay.execute()
            self.assertTrue(relay.complete)
            self.assertEqual(relay.archive_identity, M.identity(raw))
            self.assertEqual(len(relay.planned), 43)
            self.assertEqual(relay.planned[-1]["offset"], 42 * 524288)
            self.assertEqual(relay.planned[-1]["raw_identity"]["bytes"], 373944)
            self.assertEqual(relay.counts["requests"], 47)
            self.assertEqual(relay.counts["blob_posts"], 43)
            self.assertEqual(relay.counts["metadata_gets"], 2)
            self.assertEqual(relay.counts["archive_gets"], 1)
            self.assertEqual(relay.counts["signed_delivery_gets"], 1)
            self.assertLessEqual(relay.counts["sent_bytes"], M.LIMITS["sent_bytes"])
            self.assertLessEqual(relay.counts["received_bytes"], M.LIMITS["received_bytes"])
            self.assertLessEqual(len(M.encode(plans[0])), M.LIMITS["manifest_bytes"])
            self.assertLessEqual(len(M.encode(relay.manifest())), M.LIMITS["manifest_bytes"])
            self.assertLessEqual(len(M.encode(relay.receipt())), M.LIMITS["receipt_bytes"])
            self.assertTrue(all(r.closed for r in network.responses))
            self.assertNotIn(TOKEN.encode(), M.encode(relay.manifest()))
            self.assertNotIn(b"sig=", M.encode(relay.receipt()))
            calls = len(network.calls)
            with self.assertRaises(M.Stop):
                relay.once("POST", M.BLOB_URL, "blob_posts", b"{}")
            self.assertEqual(len(network.calls), calls)
        overflow = raw + b"x" * (43 * 524288 + 1 - len(raw))
        with mock.patch.object(M, "TARGET", target_for(overflow)):
            with self.assertRaises(M.Stop):
                list(M.chunks(overflow))


def main():
    global M, BASE
    parser = argparse.ArgumentParser()
    parser.add_argument("--relay", required=True)
    parser.add_argument("--selection", required=True)
    args, rest = parser.parse_known_args()
    raw = Path(args.selection).read_bytes()
    BASE = json.loads(raw)
    relay_raw = Path(args.relay).read_bytes()
    pin = {"bytes": len(relay_raw), "sha256": hashlib.sha256(relay_raw).hexdigest(),
           "git_blob": hashlib.sha1(b"blob " + str(len(relay_raw)).encode() + b"\0" + relay_raw).hexdigest()}
    if pin != BASE["programs"]["relay.py"]:
        raise SystemExit("owned relay pin mismatch")
    spec = importlib.util.spec_from_file_location("owned_fixed_evidence_transfer", args.relay)
    M = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(M)
    unittest.main(argv=[sys.argv[0], *rest])


if __name__ == "__main__":
    main()
