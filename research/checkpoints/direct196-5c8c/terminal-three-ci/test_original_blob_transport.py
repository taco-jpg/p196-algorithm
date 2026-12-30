#!/usr/bin/env python3
"""Pure deterministic tests; no network, credentials, POST or native action."""
import base64
import io
from http import HTTPStatus
import json
from pathlib import Path
import time
import unittest
from unittest.mock import patch
import stage_one_exact_blob as subject

class Response:
    def __init__(self, raw, *, status=422, length=None, encoding="identity"):
        self.status = status
        self.reason = "UNTRUSTED_SERVER_REASON_DO_NOT_RETAIN"
        self.stream = io.BytesIO(raw)
        self.reads = 0
        self.headers = {"Content-Encoding": encoding}
        if length is not None:
            self.headers["Content-Length"] = str(length)
    def getheader(self, name, default=None):
        return self.headers.get(name, default)
    def read(self, count):
        self.reads += 1
        return self.stream.read(count)

class Connection:
    sock = None

def diagnostic(value, **options):
    raw = json.dumps(value).encode("utf-8")
    response = Response(raw, **options)
    return subject.safe_blob_error(
        response, Connection(), time.monotonic() + 10), response

class ExactRequestTests(unittest.TestCase):
    def test_independent_utf8_wire_fixtures(self):
        rows = json.loads((Path(__file__).with_name("UTF8_REQUEST_FIXTURES.json")).read_bytes())
        for row in rows:
            with self.subTest(pin=row["expected_wire_pin"]["sha256"]):
                raw = base64.b64decode(row["raw_base64"], validate=True)
                expected = base64.b64decode(row["expected_wire_base64"], validate=True)
                self.assertEqual(subject.identity(expected), row["expected_wire_pin"])
                with patch.object(subject, "POST_REQUEST", row["expected_wire_pin"]):
                    self.assertEqual(subject.exact_utf8_request(raw), expected)
                self.assertEqual(json.loads(expected)["content"].encode("utf-8"), raw)
    def test_invalid_utf8_fails_before_any_transport(self):
        with self.assertRaises(UnicodeDecodeError):
            subject.exact_utf8_request(b"\xff")
    def test_valid_but_wrong_request_identity_fails_closed(self):
        with self.assertRaises(subject.StageError):
            subject.exact_utf8_request(b"not the fixed original member")
    def test_declared_safe_validation_fields(self):
        result, _ = diagnostic({"message":"Validation Failed","errors":[
            {"resource":"Blob","field":"content","code":"too_large"}]})
        self.assertEqual(result["github_message"], "Validation Failed")
        self.assertEqual(result["errors"], [
            {"resource":"Blob","field":"content","code":"too_large"}])
        self.assertEqual(result["canonical_http_reason"], HTTPStatus(422).phrase)
    def test_unknown_message_and_arbitrary_fields_never_escape(self):
        sentinel = "DO_NOT_RETAIN_REQUEST_OR_CREDENTIAL"
        result, _ = diagnostic({"message":sentinel, "content":sentinel,
            "authorization":sentinel, "documentation_url":"https://invalid/"+sentinel,
            "errors":[{"resource":sentinel, "field":sentinel, "code":sentinel,
                       "message":sentinel, "value":sentinel}]})
        self.assertNotIn(sentinel, json.dumps(result))
        self.assertNotIn("UNTRUSTED_SERVER_REASON", json.dumps(result))
        self.assertEqual(result["errors"], [{}])
        self.assertEqual(result["github_message_status"],
                         "ABSENT_OR_UNRECOGNIZED_VALUE_OMITTED")
    def test_oversized_body_is_not_read(self):
        result, response = diagnostic({}, length=subject.JSON_RESPONSE_MAX+1)
        self.assertEqual(response.reads, 0)
        self.assertEqual(result["response_body_status"], "OVERSIZE_NOT_READ")
    def test_unexpected_content_encoding_is_not_read(self):
        result, response = diagnostic({}, encoding="gzip")
        self.assertEqual(response.reads, 0)
        self.assertEqual(result["response_body_status"], "UNEXPECTED_ENCODING_NOT_READ")
    def test_error_array_has_fixed_eight_item_cap(self):
        result, _ = diagnostic({"errors":[{"resource":"Blob","field":"content",
                                         "code":"invalid","value":"UNTRUSTED_ERROR_VALUE_3F260AC2_MUST_NOT_ESCAPE"}]*20})
        self.assertEqual(len(result["errors"]), 8)
        self.assertEqual(result["error_items_omitted"], 12)
        self.assertNotIn("UNTRUSTED_ERROR_VALUE_3F260AC2_MUST_NOT_ESCAPE", json.dumps(result))
    def test_non_json_body_is_not_retained(self):
        response = Response(b"RAW_BODY_MUST_NOT_ESCAPE")
        result = subject.safe_blob_error(response, Connection(), time.monotonic()+10)
        self.assertEqual(result["response_body_status"], "BOUNDED_DIAGNOSTIC_INCOMPLETE")
        self.assertNotIn("RAW_BODY_MUST_NOT_ESCAPE", json.dumps(result))

if __name__ == "__main__":
    unittest.main()
