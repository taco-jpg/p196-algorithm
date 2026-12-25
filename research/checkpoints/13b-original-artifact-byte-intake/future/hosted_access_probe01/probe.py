"""One read-only hosted GitHub access observation. No mutation or retry."""
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import time
import urllib.error
import urllib.request

HERE = Path(__file__).resolve().parent


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def dump(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def utc_now():
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def parse_utc(value):
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def save_new(path, raw):
    with open(path, "xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
    fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


raw_intent = (HERE / "INTENT.json").read_bytes()
assert sha(raw_intent) == os.environ["EXPECTED_INTENT_SHA256"]
C = json.loads(raw_intent)
assert C["schema"] == "p196-one-get-hosted-access-observation-intent-v1"
assert C["repository"] == os.environ["GITHUB_REPOSITORY"] == "taco-jpg/p196-algorithm"
assert C["source_sha256"] == sha(Path(__file__).read_bytes())
assert C["branch"] == "maintenance/13b-hosted-access-probe-20261223-01"
assert os.environ["GITHUB_REF"] == "refs/heads/" + C["branch"]
assert os.environ["GITHUB_EVENT_NAME"] == "push"
assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
assert event.get("created") is True
assert C["method"] == "GET" and C["maximum_requests"] == 1
assert C["redirects"] == 0 and C["retries"] == 0
assert C["mutations"] == 0 and C["artifact_requests"] == 0
assert C["expected_blob"] == {
    "git_blob_sha1": "cd61c423636e73a8602463818516bcb8748a1eaf",
    "sha256": "0df0c51383289c4e0182adc10f000c7deed8e7fb91c326be579579154973b943",
    "bytes": 8992
}
assert C["api_path"] == "/git/blobs/" + C["expected_blob"]["git_blob_sha1"]
assert C["not_before_utc"] == "2026-12-25T15:54:54Z"
assert C["failure_reference_utc_rounded_to_second"] == "2026-12-25T15:44:54Z"
assert (parse_utc(C["not_before_utc"]) -
        parse_utc(C["failure_reference_utc_rounded_to_second"])).total_seconds() == 600
assert C["maximum_wait_seconds"] == 600 and C["request_timeout_seconds"] == 120
assert C["maximum_response_bytes"] == 65536
assert C["failure_manifest"]["local_path"] == "FAILURE_MANIFEST.json"
failure_raw = (HERE / C["failure_manifest"]["local_path"]).read_bytes()
assert len(failure_raw) == C["failure_manifest"]["bytes"]
assert sha(failure_raw) == C["failure_manifest"]["sha256"]

OUT = Path(os.environ["RUNNER_TEMP"]) / "13b-hosted-access-probe01"
OUT.mkdir(exist_ok=False)
save_new(OUT / "INTENT.json", raw_intent)
record = {
    "schema": "p196-one-get-hosted-access-observation-v1",
    "status": "PREPARED_NO_REQUEST",
    "repository": C["repository"],
    "branch": C["branch"],
    "source_commit": os.environ["GITHUB_SHA"],
    "source_sha256": C["source_sha256"],
    "intent_sha256": sha(raw_intent),
    "failure_manifest": C["failure_manifest"],
    "run_id": int(os.environ["GITHUB_RUN_ID"]),
    "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
    "prepared_at_utc": utc_now(),
    "not_before_utc": C["not_before_utc"],
    "expected_blob": C["expected_blob"],
    "request": {"method": "GET", "path": C["api_path"]},
    "same_normal_github_actions_token_profile": True,
    "transport_or_credentials_changed": False,
    "request_count": 0,
    "http_status": None,
    "response_headers": {},
    "sanitized_error": None,
    "known_blob_verified": False,
    "read_access_observed": False,
    "mutation_access_observed": False,
    "access_hold_cleared_automatically": False,
    "original_artifact_requests": 0,
    "mutation_requests": 0,
    "redirects_followed": 0,
    "retries": 0,
    "model_invocations": 0,
    "compiler_invocations": 0,
    "project_math_source_evaluations": 0
}
save_new(OUT / "PREPARED.json", dump(record))

deadline = time.monotonic() + C["maximum_wait_seconds"]
while True:
    remaining = (parse_utc(C["not_before_utc"]) - datetime.now(timezone.utc)).total_seconds()
    if remaining <= 0:
        break
    assert 0 < remaining <= C["maximum_wait_seconds"]
    assert time.monotonic() + remaining <= deadline + 1
    time.sleep(min(remaining, 30))

TOKEN = os.environ["GITHUB_TOKEN"]
assert TOKEN


def sanitized(value, limit=1000):
    value = str(value).replace(TOKEN, "[REDACTED]")
    value = re.sub(r"[\x00-\x1f\x7f]", " ", value)
    return value[:limit]


HEADER_NAMES = (
    "date", "x-ratelimit-limit", "x-ratelimit-remaining",
    "x-ratelimit-used", "x-ratelimit-reset", "x-ratelimit-resource",
    "retry-after", "x-github-request-id", "content-type"
)


def selected_headers(headers):
    return {name: sanitized(headers.get(name), 256)
            for name in HEADER_NAMES if headers.get(name) is not None}


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None


request = urllib.request.Request(
    "https://api.github.com/repos/" + C["repository"] + C["api_path"],
    method="GET",
    headers={"Authorization": "Bearer " + TOKEN,
             "Accept": "application/vnd.github+json",
             "X-GitHub-Api-Version": "2022-11-28"})
record["status"] = "ONE_GET_DISPATCH_INTENT"
record["dispatch_intent_at_utc"] = utc_now()
save_new(OUT / "DISPATCH_INTENT.json", dump(record))
record["request_count"] = 1
try:
    with urllib.request.build_opener(NoRedirect).open(
            request, timeout=C["request_timeout_seconds"]) as response:
        record["http_status"] = response.status
        record["response_headers"] = selected_headers(response.headers)
        raw = response.read(C["maximum_response_bytes"] + 1)
    record["response_bytes"] = len(raw)
    record["response_sha256"] = sha(raw)
    assert len(raw) <= C["maximum_response_bytes"], "Response exceeds fixed bound"
    assert record["http_status"] == 200, "Expected HTTP200"
    value = json.loads(raw)
    assert value["encoding"] == "base64" and value["sha"] == C["expected_blob"]["git_blob_sha1"]
    data = base64.b64decode("".join(value["content"].split()), validate=True)
    assert len(data) == value["size"] == C["expected_blob"]["bytes"]
    assert sha(data) == C["expected_blob"]["sha256"]
    assert git_blob(data) == C["expected_blob"]["git_blob_sha1"]
    record["known_blob_verified"] = True
    record["read_access_observed"] = True
    record["status"] = "EXACT_KNOWN_IMMUTABLE_BLOB_GET_SUCCESS"
except urllib.error.HTTPError as error:
    record["http_status"] = error.code
    record["response_headers"] = selected_headers(error.headers)
    record["status"] = "HTTP_ERROR_STOPPED_NO_RETRY"
    try:
        raw = error.read(C["maximum_response_bytes"] + 1)
        record["response_bytes"] = len(raw)
        record["response_sha256"] = sha(raw)
        if len(raw) <= C["maximum_response_bytes"]:
            value = json.loads(raw)
            record["sanitized_error"] = sanitized(value.get("message", str(error)))
        else:
            record["sanitized_error"] = "HTTP error body exceeds fixed bound"
    except Exception:
        record["sanitized_error"] = sanitized(str(error))
except Exception as error:
    record["status"] = "OBSERVATION_FAILED_STOPPED_NO_RETRY"
    record["sanitized_error"] = {
        "type": type(error).__name__, "message": sanitized(str(error))
    }
finally:
    record["completed_at_utc"] = utc_now()
    save_new(OUT / "RESULT.json", dump(record))
    print("P196_ONE_GET_ACCESS_OBSERVATION " +
          json.dumps(record, sort_keys=True, separators=(",", ":")), flush=True)
raise SystemExit(0 if record["known_blob_verified"] else 1)
