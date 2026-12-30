#!/usr/bin/env python3
"""Network-free functional fixtures for the exact Core26 downloader successor.

Only fixed benign bytes are encoded and decoded. No historical payload, proof,
repository endpoint or original workflow is read or invoked by these fixtures.
Actual execution is reserved for the fresh Core26 workflow before hydration.
"""
import base64
import contextlib
import email.message
import hashlib
import io
import json
import pathlib
import stat
import sys
import types
import unittest
import urllib.error
import urllib.request
from unittest import mock

EXPECTED_HELPER = {
    "blob": "ece92ad849a660d0550ff9a92fd66fb0af1dbc69",
    "sha256": "61d797754ff78ac19cccefce23777998f514bd526cb576b0c6b041a5a3404571",
    "bytes": 534638,
}
FIXTURE = b"Core26 fixed benign downloader fixture.\n"
SYNTHETIC_TOKEN = "core26-fixture-token-not-a-credential"


def fixed_pin(body):
    return {
        "blob": hashlib.sha1(b"blob " + str(len(body)).encode("ascii") + b"\0" + body).hexdigest(),
        "sha256": hashlib.sha256(body).hexdigest(),
        "bytes": len(body),
    }


def envelope(pin, body=FIXTURE, **overrides):
    value = {"sha": pin["blob"], "size": pin["bytes"], "encoding": "base64",
             "content": base64.b64encode(body).decode("ascii")}
    value.update(overrides)
    return json.dumps(value, separators=(",", ":")).encode("utf-8")


def headers(values=()):
    result = email.message.Message()
    for key, value in values:
        result[key] = str(value)
    return result


class FakeClock:
    def __init__(self):
        self.elapsed = 0.0
        self.sleeps = []

    def monotonic(self):
        return 1000.0 + self.elapsed

    def time(self):
        return 1700000000.0 + self.elapsed

    def sleep(self, seconds):
        assert 0.0 <= seconds <= 1.0
        self.sleeps.append(seconds)
        self.elapsed += seconds


class FakeResponse:
    status = 200

    def __init__(self, wire, url, fragments=(), header_values=()):
        self.wire = wire
        self.url = url
        self.fragments = tuple(fragments)
        self.headers = headers(header_values)
        self.position = 0
        self.reads = []
        self.closed = False

    def geturl(self):
        return self.url

    def read(self, count):
        assert 0 < count <= 65536
        self.reads.append(count)
        width = count
        if self.fragments:
            width = min(width, self.fragments[(len(self.reads) - 1) % len(self.fragments)])
        piece = self.wire[self.position:self.position + width]
        self.position += len(piece)
        return piece

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, tb):
        self.closed = True
        return False


class FakeOpener:
    def __init__(self, events, expected_url):
        self.events = list(events)
        self.expected_url = expected_url
        self.requests = []
        self.timeouts = []

    def open(self, request, timeout):
        assert request.full_url == self.expected_url
        assert request.get_method() == "GET"
        assert request.get_header("Authorization") == "Bearer " + SYNTHETIC_TOKEN
        assert 0.0 < timeout <= 60.0
        if self.requests:
            assert request is self.requests[0]
        self.requests.append(request)
        self.timeouts.append(timeout)
        if not self.events:
            raise AssertionError("Unexpected additional request")
        event = self.events.pop(0)
        if isinstance(event, BaseException):
            raise event
        return event


def run_tests(hydrator):
    """Exercise the actual supplied module; all external transport is stubbed."""
    class DownloaderTests(unittest.TestCase):
        def setUp(self):
            self.pin = fixed_pin(FIXTURE)
            self.url = "https://api.github.com/repos/" + hydrator.REPOSITORY + "/git/blobs/" + self.pin["blob"]

        def response(self, wire=None, fragments=(), header_values=()):
            return FakeResponse(envelope(self.pin) if wire is None else wire,
                                self.url, fragments, header_values)

        def http_error(self, status, message, header_values=()):
            body = json.dumps({"message": message}).encode("utf-8")
            return urllib.error.HTTPError(self.url, status, "synthetic fixture",
                                          headers(header_values), io.BytesIO(body))

        def invoke(self, events, retry_count=0, elapsed_budget=None):
            clock = FakeClock()
            opener = FakeOpener(events, self.url)
            transport = {"retry_deadline": None if elapsed_budget is None else clock.monotonic() + elapsed_budget,
                         "retry_count": retry_count, "diagnostics": []}
            def build_opener(handler):
                self.assertIsInstance(handler, hydrator.SameEndpointOnly)
                return opener
            urllib_stub = types.SimpleNamespace(
                request=types.SimpleNamespace(Request=urllib.request.Request, build_opener=build_opener),
                error=types.SimpleNamespace(HTTPError=urllib.error.HTTPError))
            captured = io.StringIO()
            body = None
            error = None
            with mock.patch.object(hydrator, "urllib", urllib_stub), \
                 mock.patch.object(hydrator, "time", clock), \
                 mock.patch.object(hydrator, "os", types.SimpleNamespace(environ={"GH_TOKEN": SYNTHETIC_TOKEN})), \
                 contextlib.redirect_stderr(captured):
                try:
                    body = hydrator.fetch_blob(self.pin, transport)
                except Exception as exc:
                    error = exc
            self.assertLessEqual(transport["retry_count"], 3)
            self.assertLessEqual(len(transport["diagnostics"]), 4)
            self.assertNotIn(SYNTHETIC_TOKEN, json.dumps(transport["diagnostics"]))
            self.assertNotIn(SYNTHETIC_TOKEN, captured.getvalue())
            self.assertIsNot(hydrator.urllib, urllib_stub)
            self.assertIsNot(hydrator.time, clock)
            return body, error, transport, opener, clock

        def test_partial_reads_continue_to_eof(self):
            response = self.response(fragments=(1, 2, 3, 5, 8))
            body, error, transport, opener, clock = self.invoke([response])
            self.assertIsNone(error)
            self.assertEqual(body, FIXTURE)
            self.assertGreater(len(response.reads), 10)
            self.assertEqual(response.position, len(response.wire))
            self.assertTrue(response.closed)
            self.assertEqual(transport["retry_count"], 0)
            self.assertEqual(len(opener.requests), 1)
            self.assertEqual(clock.elapsed, 0.0)

        def test_oversize_stops_at_cap_plus_one(self):
            limit = 2 * self.pin["bytes"] + 65536
            response = self.response(b" " * (limit + 20))
            body, error, transport, opener, clock = self.invoke([response])
            self.assertIsNone(body)
            self.assertIsInstance(error, RuntimeError)
            self.assertIn("successful_envelope_size_limit_exceeded", str(error))
            self.assertEqual(response.position, limit + 1)
            self.assertEqual(len(opener.requests), 1)
            self.assertEqual(transport["retry_count"], 0)

        def test_malformed_then_valid_retries_same_request_once(self):
            response = self.response(b'{"sha":"unterminated')
            body, error, transport, opener, clock = self.invoke([response, self.response()])
            self.assertIsNone(error)
            self.assertEqual(body, FIXTURE)
            self.assertEqual(len(opener.requests), 2)
            self.assertEqual(transport["retry_count"], 1)
            self.assertEqual(clock.elapsed, 1.0)
            diagnostic = transport["diagnostics"][0]
            self.assertEqual(diagnostic["parse_error_type"], "JSONDecodeError")
            self.assertIsInstance(diagnostic["parse_character_offset"], int)
            self.assertNotIn("message", diagnostic)
            self.assertNotIn("body", diagnostic)

        def test_short_content_length_is_diagnostic_only(self):
            response = self.response(b'{"sha":', header_values=(("Content-Length", 500),))
            body, error, transport, opener, clock = self.invoke([response, self.response()])
            self.assertIsNone(error)
            self.assertEqual(body, FIXTURE)
            diagnostic = transport["diagnostics"][0]
            self.assertEqual(diagnostic["classification"], "short_successful_json_envelope")
            self.assertEqual(diagnostic["wire_bytes"], 7)
            self.assertEqual(diagnostic["content_length"], 500)
            self.assertTrue(diagnostic["read_to_eof"])

        def test_persistent_malformed_stops_after_one_retry(self):
            body, error, transport, opener, clock = self.invoke([
                self.response(b'{"sha":'), self.response(b'{"sha":')])
            self.assertIsNone(body)
            self.assertIsInstance(error, RuntimeError)
            self.assertIn("malformed_success_retry_count_exhausted", str(error))
            self.assertEqual(len(opener.requests), 2)
            self.assertEqual(transport["retry_count"], 1)
            self.assertEqual(len(transport["diagnostics"]), 2)

        def test_valid_pin_mismatch_never_retries(self):
            wrong = envelope(self.pin, sha="0" * 40)
            response = self.response(wrong, header_values=(("Content-Length", len(wrong) + 100),))
            body, error, transport, opener, clock = self.invoke([response])
            self.assertIsNone(body)
            self.assertIsInstance(error, AssertionError)
            self.assertEqual(len(opener.requests), 1)
            self.assertEqual(transport["retry_count"], 0)
            self.assertEqual(transport["diagnostics"], [])

        def test_valid_decoded_hash_mismatch_never_retries(self):
            response = self.response(envelope(self.pin, b"x" * len(FIXTURE)))
            body, error, transport, opener, clock = self.invoke([response])
            self.assertIsNone(body)
            self.assertIsInstance(error, AssertionError)
            self.assertEqual(len(opener.requests), 1)
            self.assertEqual(transport["retry_count"], 0)

        def test_authorization_denial_never_retries(self):
            event = self.http_error(403, "Bad credentials " + SYNTHETIC_TOKEN)
            body, error, transport, opener, clock = self.invoke([event])
            self.assertIsNone(body)
            self.assertIsInstance(error, RuntimeError)
            self.assertEqual(len(opener.requests), 1)
            self.assertEqual(transport["retry_count"], 0)
            self.assertEqual(transport["diagnostics"][0]["classification"], "authorization_or_permission_denial")

        def test_identified_primary_rate_limit_keeps_old_delay(self):
            event = self.http_error(403, "API rate limit exceeded",
                (("X-RateLimit-Remaining", "0"), ("X-RateLimit-Reset", "1700000005")))
            body, error, transport, opener, clock = self.invoke([event, self.response()])
            self.assertIsNone(error)
            self.assertEqual(body, FIXTURE)
            self.assertEqual(len(opener.requests), 2)
            self.assertEqual(transport["retry_count"], 1)
            self.assertEqual(clock.elapsed, 6.0)
            self.assertEqual(transport["diagnostics"][0]["classification"], "primary_rate_limit")

        def test_rate_limit_and_malformed_share_retry_budget(self):
            event = self.http_error(429, "synthetic rate limit", (("Retry-After", "2"),))
            body, error, transport, opener, clock = self.invoke([
                event, self.response(b'{"sha":'), self.response()])
            self.assertIsNone(error)
            self.assertEqual(body, FIXTURE)
            self.assertEqual(len(opener.requests), 3)
            self.assertEqual(transport["retry_count"], 2)
            self.assertEqual(clock.elapsed, 61.0)

        def test_shared_retry_budget_exhaustion(self):
            body, error, transport, opener, clock = self.invoke([self.response(b'{"sha":')], retry_count=3)
            self.assertIsNone(body)
            self.assertIsInstance(error, RuntimeError)
            self.assertIn("shared_transport_retry_count_exhausted", str(error))
            self.assertEqual(len(opener.requests), 1)
            self.assertEqual(transport["retry_count"], 3)
            self.assertEqual(clock.elapsed, 0.0)

        def test_existing_deadline_is_not_extended(self):
            body, error, transport, opener, clock = self.invoke(
                [self.response(b'{"sha":')], elapsed_budget=1.0)
            self.assertIsNone(body)
            self.assertIsInstance(error, RuntimeError)
            self.assertIn("malformed_success_elapsed_budget_exhausted", str(error))
            self.assertEqual(transport["retry_deadline"], 1001.0)
            self.assertEqual(transport["retry_count"], 0)
            self.assertEqual(clock.elapsed, 0.0)

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(DownloaderTests)
    stream = io.StringIO()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    report = {
        "schema": "p196.core26.downloader-functional-mock-result.v1",
        "status": "PASS" if result.wasSuccessful() else "FAIL",
        "actual_helper": EXPECTED_HELPER,
        "tests_run": result.testsRun,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "skipped": len(result.skipped),
        "network_requests": 0,
        "historical_payload_reads": 0,
        "proof_invocations": 0,
        "accepted_proof_rebuilds": 0,
        "fixture_only": True,
    }
    if not result.wasSuccessful():
        raise AssertionError(stream.getvalue())
    assert result.testsRun == 12 and not result.skipped
    return report


def load_exact_helper(path):
    path = pathlib.Path(path)
    info = path.lstat()
    assert stat.S_ISREG(info.st_mode) and not path.is_symlink()
    assert stat.S_IMODE(info.st_mode) == 0o444
    with path.open("rb") as source:
        body = source.read(EXPECTED_HELPER["bytes"] + 1)
    assert fixed_pin(body) == EXPECTED_HELPER
    module = types.ModuleType("core26_exact_downloader_under_test")
    module.__file__ = str(path)
    exec(compile(body, str(path), "exec"), module.__dict__)
    return module


def main():
    assert len(sys.argv) == 2
    helper = load_exact_helper(sys.argv[1])
    print(json.dumps(run_tests(helper), sort_keys=True))


if __name__ == "__main__":
    main()
