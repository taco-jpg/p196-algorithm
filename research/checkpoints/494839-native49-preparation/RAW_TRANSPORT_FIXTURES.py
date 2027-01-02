"""Synthetic checks of the exact Native49 raw-media helper; no network calls."""
import ast
import base64
import hashlib
import json
from types import SimpleNamespace

def raw_transport_identity(raw):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }

def verify_native49_raw_transport_fixtures(helper_bytes, helper_pin):
    assert raw_transport_identity(helper_bytes) == helper_pin
    tree = ast.parse(helper_bytes.decode("utf-8", errors="strict"), mode="exec")
    assert len(tree.body) == 1 and isinstance(tree.body[0], ast.FunctionDef)
    assert tree.body[0].name == "fetch_exact_native49_controller_raw"
    code = compile(tree, helper_pin["git_blob"], "exec")
    records = []

    def case(name, body, pin, should_pass, expected_requests):
        requests = []
        reads = []

        class SyntheticRequest:
            def __init__(self, url, headers):
                self.url = url
                self.headers = dict(headers)

        class SyntheticResponse:
            def __enter__(self):
                return self
            def __exit__(self, exc_type, exc, traceback):
                return False
            def read(self, limit):
                reads.append(limit)
                return body[:limit]

        def synthetic_open(request, timeout):
            requests.append({
                "url": request.url,
                "headers": request.headers,
                "timeout": timeout,
            })
            return SyntheticResponse()

        namespace = {
            "urllib": SimpleNamespace(request=SimpleNamespace(
                Request=SyntheticRequest, urlopen=synthetic_open)),
            "hashlib": hashlib,
            "os": SimpleNamespace(environ={"GITHUB_TOKEN": "synthetic-data49-token"}),
        }
        exec(code, namespace)
        returned = None
        rejected = False
        try:
            returned = namespace["fetch_exact_native49_controller_raw"](dict(pin))
        except AssertionError:
            rejected = True
        assert rejected == (not should_pass), name + ": exact acceptance"
        assert len(requests) == expected_requests, name + ": request count"
        assert reads == ([3145729] if expected_requests else []), name + ": bounded read"
        for request in requests:
            assert request == {
                "url": "https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/" + pin["git_blob"],
                "headers": {
                    "Authorization": "Bearer synthetic-data49-token",
                    "Accept": "application/vnd.github.raw+json",
                    "User-Agent": "p196-finite196-native49-bootstrap",
                },
                "timeout": 60,
            }, name + ": exact request"
        if should_pass:
            assert returned == (body, pin), name + ": exact returned bytes and identity"
        records.append({
            "name": name,
            "expected_acceptance": should_pass,
            "actual_acceptance": not rejected,
            "synthetic_requests": len(requests),
            "read_limits": reads,
            "passed": True,
        })

    body = b"native49 raw-media fixture\n"
    pin = raw_transport_identity(body)
    case("exact_raw_response", body, pin, True, 1)
    bad_digest = dict(pin)
    bad_digest["sha256"] = "0" * 64
    case("wrong_full_digest", body, bad_digest, False, 1)
    case("truncated_response", body[:-1], pin, False, 1)
    encoded = json.dumps({
        "sha": pin["git_blob"], "size": pin["bytes"], "encoding": "base64",
        "content": base64.b64encode(body).decode("ascii"),
    }).encode("utf-8")
    case("json_base64_response_rejected", encoded, pin, False, 1)
    too_large_pin = dict(pin)
    too_large_pin["bytes"] = 3145729
    case("oversized_expected_pin_before_request", body, too_large_pin, False, 0)
    cap_body = b"x" * 3145728
    case("oversized_actual_response", cap_body + b"x",
         raw_transport_identity(cap_body), False, 1)

    return {
        "schema": "P196_NATIVE49_RAW_TRANSPORT_SYNTHETIC_RESULT_V1",
        "status": "PASS_EXACT_RAW_HELPER_BOUNDARIES",
        "helper": helper_pin,
        "cases": records,
        "case_count": len(records),
        "actual_network_calls": 0,
        "native_controller_calls": 0,
        "source_compiler_calls": 0,
        "findings": [],
    }
