"""Transfer one fixed, already-produced Python evidence ZIP as immutable Git blobs.

This program never extracts or executes archive members, invokes a child process,
changes a ref/tree/commit/tag, reads a job LOG, or reruns a workflow.
"""
import argparse
import base64
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import signal
import ssl
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
REPOSITORY_ID = 1417407400
ACTOR_ID = 128518157
API = "https://api.github.com/repos/" + REPOSITORY
WORKFLOW_PATH = ".github/workflows/verify-outercatalog-failure-evidence-transfer.yml"
TARGET = {
    "run_id": 52724487810,
    "run_attempt": 1,
    "job_id": 163178228990,
    "head": "fdc10eddf14ad41538fb5c06fd9fc6f72df9dfda",
    "workflow_path": ".github/workflows/verify-outercatalog-hosted-diagnostic.yml",
    "artifact_id": 18229851454,
    "artifact_name": "hosted-outercatalog-52724487810-1",
    "archive": {
        "bytes": 22394040,
        "sha256": "fcaac98a5e4c1252c8780db54a24b8aa05a51941ca6ce321ae62a45a4b37e346"
    }
}
LIMITS = {
    "wall_seconds": 300,
    "request_seconds": 20,
    "cpu_seconds": 120,
    "address_space_bytes": 268435456,
    "file_bytes": 16777216,
    "event_bytes": 1048576,
    "metadata_response_bytes": 65536,
    "blob_response_bytes": 8192,
    "error_response_bytes": 4096,
    "redirect_response_bytes": 4096,
    "raw_chunk_bytes": 524288,
    "encoded_chunk_bytes": 704512,
    "blob_request_bytes": 716800,
    "chunks": 43,
    "metadata_gets": 2,
    "archive_gets": 1,
    "signed_delivery_gets": 1,
    "blob_posts": 43,
    "requests": 47,
    "received_bytes": 25165824,
    "sent_bytes": 30822400,
    "manifest_bytes": 65536,
    "receipt_bytes": 65536
}
RUN_URL = API + "/actions/runs/" + str(TARGET["run_id"])
ARTIFACT_URL = API + "/actions/artifacts/" + str(TARGET["artifact_id"])
ZIP_URL = ARTIFACT_URL + "/zip"
BLOB_URL = API + "/git/blobs"
DOWNLOAD_SUFFIXES = (".blob.core.windows.net", ".actions.githubusercontent.com")


class Stop(Exception):
    pass


def need(value, code):
    if not value:
        raise Stop(code)


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("ascii")


def parse(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "DUPLICATE_JSON_KEY")
            result[key] = value
        return result
    def constant(_):
        raise Stop("NONFINITE_JSON")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=constant)


def pin(value):
    return (isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}
            and type(value["bytes"]) is int and 0 < value["bytes"] <= 1048576
            and isinstance(value["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
            and isinstance(value["git_blob"], str) and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]))


def regular_bytes(path, maximum):
    path = Path(path)
    st = path.lstat()
    need(stat.S_ISREG(st.st_mode) and st.st_nlink == 1 and st.st_size <= maximum, "INPUT_FILE_SCOPE")
    with path.open("rb") as stream:
        raw = stream.read(maximum + 1)
    after = path.lstat()
    need((st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns) ==
         (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns), "INPUT_FILE_CHANGED")
    need(len(raw) == st.st_size and len(raw) <= maximum, "INPUT_FILE_LIMIT")
    return raw


def validate_selection(selected):
    need(set(selected) == {"schema", "repository", "repository_id", "actor_id", "branch",
                          "workflow_path", "target", "limits", "programs", "main_before",
                          "source_review", "permission_scope", "execution"}, "SELECTION_FIELDS")
    need(selected["schema"] == "p196-fixed-python-evidence-transfer-selection-v1"
         and selected["repository"] == REPOSITORY and selected["repository_id"] == REPOSITORY_ID
         and selected["actor_id"] == ACTOR_ID and selected["branch"] == "main"
         and selected["workflow_path"] == WORKFLOW_PATH, "SELECTION_SCOPE")
    need(selected["target"] == TARGET and selected["limits"] == LIMITS, "FIXED_TARGET_OR_LIMITS")
    need(selected["permission_scope"] == {
        "actions": "read", "contents": "write", "write_endpoint": BLOB_URL,
        "write_method": "POST", "ref_tree_commit_tag_writes": False,
        "archive_execution": False, "workflow_rerun": False, "native_execution": False,
    }, "PERMISSION_SCOPE")
    need(selected["execution"] is None and pin(selected["source_review"]), "CURRENT_ROOT_REVIEW_REQUIRED")
    before = selected["main_before"]
    need(isinstance(before, dict) and set(before) == {"commit", "tree"}
         and all(isinstance(before[k], str) and re.fullmatch(r"[0-9a-f]{40}", before[k])
                 and before[k] != "0" * 40 for k in before), "CURRENT_MAIN_BEFORE_REQUIRED")
    need(set(selected["programs"]) == {"relay.py", "test_relay.py"}
         and all(pin(x) for x in selected["programs"].values()), "PROGRAM_PINS")


def event_binding(selected, event, env):
    validate_selection(selected)
    head = env.get("GITHUB_SHA", "")
    before = selected["main_before"]["commit"]
    need(re.fullmatch(r"[0-9a-f]{40}", head) is not None and head not in (before, "0" * 40),
         "EVENT_HEAD")
    need(env.get("GITHUB_REPOSITORY") == REPOSITORY
         and env.get("GITHUB_REPOSITORY_ID") == str(REPOSITORY_ID)
         and env.get("GITHUB_ACTOR_ID") == str(ACTOR_ID)
         and env.get("GITHUB_RUN_ATTEMPT") == "1"
         and env.get("GITHUB_EVENT_NAME") == "push"
         and env.get("GITHUB_REF") == "refs/heads/main"
         and env.get("GITHUB_WORKFLOW_REF") == REPOSITORY + "/" + WORKFLOW_PATH + "@refs/heads/main"
         and env.get("GITHUB_WORKFLOW_SHA") == head, "EXACT_WORKFLOW_ENVIRONMENT")
    run_id = env.get("GITHUB_RUN_ID", "")
    need(run_id.isdigit() and int(run_id) > 0 and int(run_id) != TARGET["run_id"], "TRANSFER_RUN")
    need(event.get("created") is False and event.get("deleted") is False
         and event.get("forced") is False and event.get("ref") == "refs/heads/main"
         and event.get("before") == before and event.get("after") == head
         and event.get("repository", {}).get("id") == REPOSITORY_ID
         and event.get("repository", {}).get("full_name") == REPOSITORY
         and event.get("sender", {}).get("id") == ACTOR_ID, "EXACT_PUSH_EVENT")
    return {"run_id": int(run_id), "attempt": 1, "head": head, "before": before,
            "source_review": selected["source_review"]}


def delivery_url(url):
    need(isinstance(url, str) and 0 < len(url) <= 16384, "DELIVERY_LOCATION_LENGTH")
    p = urllib.parse.urlsplit(url)
    need(p.scheme == "https" and p.port in (None, 443) and p.username is None
         and p.password is None and not p.fragment and p.hostname is not None
         and re.fullmatch(r"[a-z0-9.-]+", p.hostname) is not None
         and any(p.hostname.endswith(suffix) for suffix in DOWNLOAD_SUFFIXES)
         and not any(ord(c) < 32 or ord(c) == 127 for c in url), "DELIVERY_URL_SCOPE")
    return url


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None


def safe_error(exc):
    if isinstance(exc, Stop) and re.fullmatch(r"[A-Z0-9_]{1,96}", str(exc)):
        return str(exc)
    if isinstance(exc, (TimeoutError, urllib.error.URLError)):
        return "TRANSPORT_FAILURE"
    if isinstance(exc, MemoryError):
        return "MEMORY_FAILURE"
    if isinstance(exc, (OSError, ValueError, TypeError, KeyError)):
        return "LOCAL_OR_RESPONSE_FAILURE"
    return "UNEXPECTED_FAILURE"


def response_headers(response):
    result = {}
    for name in ("X-RateLimit-Limit", "X-RateLimit-Remaining", "X-RateLimit-Used",
                 "X-RateLimit-Reset", "Retry-After"):
        value = response.headers.get(name)
        if value is not None and re.fullmatch(r"[0-9]{1,20}", value):
            result[name.lower()] = int(value)
    request_id = response.headers.get("X-GitHub-Request-Id")
    if request_id is not None and re.fullmatch(r"[A-Za-z0-9:._-]{1,128}", request_id):
        result["request_id"] = request_id
    return result


def verify_run(value):
    need(value.get("id") == TARGET["run_id"] and value.get("run_attempt") == TARGET["run_attempt"]
         and value.get("head_sha") == TARGET["head"] and value.get("head_branch") == "main"
         and value.get("event") == "push" and value.get("status") == "completed"
         and value.get("conclusion") == "failure" and value.get("path") == TARGET["workflow_path"]
         and value.get("repository", {}).get("id") == REPOSITORY_ID
         and value.get("head_repository", {}).get("id") == REPOSITORY_ID,
         "SOURCE_RUN_METADATA")


def verify_artifact(value):
    run = value.get("workflow_run", {})
    need(value.get("id") == TARGET["artifact_id"] and value.get("name") == TARGET["artifact_name"]
         and value.get("size_in_bytes") == TARGET["archive"]["bytes"] and value.get("expired") is False
         and value.get("digest") == "sha256:" + TARGET["archive"]["sha256"]
         and value.get("url") == ARTIFACT_URL and value.get("archive_download_url") == ZIP_URL
         and run.get("id") == TARGET["run_id"] and run.get("head_sha") == TARGET["head"]
         and run.get("head_branch") == "main" and run.get("repository_id") == REPOSITORY_ID
         and run.get("head_repository_id") == REPOSITORY_ID, "SOURCE_ARTIFACT_METADATA")


def chunks(raw):
    need(len(raw) == TARGET["archive"]["bytes"]
         and hashlib.sha256(raw).hexdigest() == TARGET["archive"]["sha256"], "WHOLE_ARCHIVE_IDENTITY")
    count = (len(raw) + LIMITS["raw_chunk_bytes"] - 1) // LIMITS["raw_chunk_bytes"]
    need(0 < count <= LIMITS["chunks"], "CHUNK_COUNT")
    for index in range(count):
        offset = index * LIMITS["raw_chunk_bytes"]
        piece = raw[offset:offset + LIMITS["raw_chunk_bytes"]]
        value = {"schema": "p196-python-evidence-archive-chunk-v1",
                 "artifact_id": TARGET["artifact_id"], "source_run": TARGET["run_id"],
                 "source_attempt": TARGET["run_attempt"], "source_head": TARGET["head"],
                 "archive": TARGET["archive"], "index": index, "count": count,
                 "offset": offset, "raw_identity": identity(piece), "encoding": "base64",
                 "content": base64.b64encode(piece).decode("ascii")}
        body = encode(value)
        need(len(body) <= LIMITS["encoded_chunk_bytes"], "ENCODED_CHUNK_LIMIT")
        yield body, {"index": index, "count": count, "offset": offset,
                     "raw_identity": value["raw_identity"], "text_identity": identity(body)}


class Relay:
    def __init__(self, token, context, opener=None, clock=time.monotonic, publication_ready=None):
        need(isinstance(token, str) and 20 <= len(token) <= 4096
             and token.isascii() and not any(ord(c) < 33 or ord(c) == 127 for c in token),
             "JOB_TOKEN")
        self.token, self.context, self.clock = token, context, clock
        self.publication_ready = publication_ready
        self.deadline = clock() + LIMITS["wall_seconds"]
        self.opener = opener or urllib.request.build_opener(
            urllib.request.ProxyHandler({}), NoRedirect(),
            urllib.request.HTTPSHandler(context=ssl.create_default_context()))
        self.counts = dict(metadata_gets=0, archive_gets=0, signed_delivery_gets=0,
                           blob_posts=0, requests=0, received_bytes=0, sent_bytes=0)
        self.http, self.metadata, self.planned, self.publications = [], [], [], []
        self.archive_identity = None
        self.complete = False
        self.stage = "before_metadata"
        self.failure = None

    def remaining(self):
        value = self.deadline - self.clock()
        need(value > 0, "WALL_DEADLINE")
        return value

    def once(self, method, url, category, data=None):
        self.remaining()
        authenticated = category != "signed_delivery_gets"
        expected = {
            "metadata_gets": method == "GET" and url in (RUN_URL, ARTIFACT_URL) and data is None,
            "archive_gets": method == "GET" and url == ZIP_URL and data is None,
            "signed_delivery_gets": method == "GET" and data is None,
            "blob_posts": method == "POST" and url == BLOB_URL and isinstance(data, bytes),
        }
        need(category in expected and expected[category], "REQUEST_SCOPE")
        if not authenticated:
            delivery_url(url)
        need(self.counts[category] < LIMITS[category]
             and self.counts["requests"] < LIMITS["requests"], "REQUEST_COUNT")
        if data is not None:
            need(len(data) <= LIMITS["blob_request_bytes"]
                 and self.counts["sent_bytes"] + len(data) <= LIMITS["sent_bytes"], "REQUEST_BYTES")
        headers = {"User-Agent": "p196-fixed-python-evidence-transfer-v1", "Accept-Encoding": "identity"}
        if authenticated:
            headers.update({"Authorization": "Bearer " + self.token,
                            "Accept": "application/vnd.github+json",
                            "X-GitHub-Api-Version": "2026-03-10"})
        if data is not None:
            headers["Content-Type"] = "application/json"
        self.counts[category] += 1
        self.counts["requests"] += 1
        self.counts["sent_bytes"] += len(data) if data is not None else 0
        record = {"sequence": self.counts["requests"], "category": category,
                  "method": method, "authenticated": authenticated,
                  "status": None, "outcome": "REQUEST_SENT_RESPONSE_UNKNOWN"}
        self.http.append(record)
        request = urllib.request.Request(url, data=data, headers=headers, method=method)
        try:
            response = self.opener.open(request, timeout=min(LIMITS["request_seconds"], self.remaining()))
        except urllib.error.HTTPError as error:
            response = error
        record.update(status=int(response.code), headers=response_headers(response),
                      outcome="HTTP_RESPONSE_RECEIVED")
        return response, record

    def body(self, response, record, maximum):
        need(response.headers.get("Content-Encoding", "identity").lower() in ("", "identity"),
             "RESPONSE_ENCODING")
        content_length = response.headers.get("Content-Length")
        if content_length is not None:
            need(re.fullmatch(r"[0-9]{1,20}", content_length) is not None, "CONTENT_LENGTH_SHAPE")
            need(int(content_length) <= maximum, "DECLARED_RESPONSE_LIMIT")
        pieces, length = [], 0
        while True:
            self.remaining()
            part = response.read(min(65536, maximum + 1 - length))
            if not part:
                break
            length += len(part)
            self.counts["received_bytes"] += len(part)
            need(self.counts["received_bytes"] <= LIMITS["received_bytes"], "AGGREGATE_RESPONSE_LIMIT")
            need(length <= maximum, "RESPONSE_LIMIT")
            pieces.append(part)
        raw = b"".join(pieces)
        need(content_length is None or int(content_length) == len(raw), "RESPONSE_LENGTH")
        record["body_identity"] = identity(raw)
        return raw

    def expect(self, response, record, status, maximum):
        if response.code != status:
            try:
                raw = self.body(response, record, LIMITS["error_response_bytes"])
                record["rejected_body_identity"] = identity(raw)
            except Stop:
                record["rejected_body_complete"] = False
            raise Stop("HTTP_STATUS_REJECTED")
        return self.body(response, record, maximum)

    def metadata_get(self, url, verify, label):
        response, record = self.once("GET", url, "metadata_gets")
        try:
            raw = self.expect(response, record, 200, LIMITS["metadata_response_bytes"])
            value = parse(raw)
            verify(value)
            self.metadata.append({"role": label, "identity": identity(raw), "fixed_target_join": True})
        finally:
            response.close()

    def execute(self):
        self.stage = "source_run_metadata"
        self.metadata_get(RUN_URL, verify_run, "source_run")
        self.stage = "source_artifact_metadata"
        self.metadata_get(ARTIFACT_URL, verify_artifact, "source_artifact")
        self.stage = "archive_redirect"
        response, record = self.once("GET", ZIP_URL, "archive_gets")
        try:
            self.expect(response, record, 302, LIMITS["redirect_response_bytes"])
            location = delivery_url(response.headers.get("Location"))
        finally:
            response.close()
        self.stage = "archive_delivery"
        response, record = self.once("GET", location, "signed_delivery_gets")
        try:
            raw = self.expect(response, record, 200, TARGET["archive"]["bytes"])
        finally:
            response.close()
        self.stage = "whole_archive_identity"
        need(self.token.encode("ascii") not in raw and
             base64.b64encode(self.token.encode("ascii")) not in raw, "PRIVATE_ARCHIVE_REJECTED")
        records = list(chunks(raw))
        self.archive_identity = identity(raw)
        self.planned = [row for _, row in records]
        self.stage = "blob_publication"
        if self.publication_ready is not None:
            self.publication_ready(self.manifest())
        for body, row in records:
            self.remaining()
            attempt = dict(row, acknowledged=False, returned_git_blob=None,
                           outcome="REQUEST_NOT_SENT")
            self.publications.append(attempt)
            request_body = encode({"content": body.decode("ascii"), "encoding": "utf-8"})
            attempt["outcome"] = "REQUEST_OUTCOME_UNKNOWN"
            response, record = self.once("POST", BLOB_URL, "blob_posts", request_body)
            try:
                reply = parse(self.expect(response, record, 201, LIMITS["blob_response_bytes"]))
                need(reply.get("sha") == row["text_identity"]["git_blob"], "PUBLISHED_GIT_IDENTITY")
                attempt.update(acknowledged=True, returned_git_blob=reply["sha"],
                               outcome="IMMUTABLE_BLOB_ACKNOWLEDGED")
            finally:
                response.close()
        self.stage = "complete"
        self.complete = len(self.publications) == len(self.planned) and all(
            row["acknowledged"] for row in self.publications)
        need(self.complete, "PUBLICATION_INCOMPLETE")

    def manifest(self):
        return {"schema": "p196-python-evidence-archive-manifest-v1",
                "complete": self.complete, "source": TARGET, "transfer_context": self.context,
                "archive_identity": self.archive_identity, "chunks": self.planned,
                "publication": self.publications, "failure": self.failure, "stage": self.stage,
                "counts": self.counts, "retry_performed": False,
                "archive_members_executed": False, "ref_tree_commit_tag_writes": False,
                "source_comparison_rerun": False, "native_verification_credit": None}

    def receipt(self):
        return {"schema": "p196-python-evidence-transfer-receipt-v1",
                "complete": self.complete, "stage": self.stage, "failure": self.failure,
                "counts": self.counts, "metadata": self.metadata, "http": self.http,
                "source": TARGET, "transfer_context": self.context,
                "signed_urls_or_tokens_emitted": False, "raw_archive_emitted_to_log": False,
                "source_run_conclusion": "failure" if len(self.metadata) == 2 else None}


def install_limits():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"], LIMITS["cpu_seconds"]))
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"], LIMITS["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_FSIZE, (LIMITS["file_bytes"], LIMITS["file_bytes"]))
    resource.setrlimit(resource.RLIMIT_NOFILE, (128, 128))


def signal_stop(number, _frame):
    raise Stop("SIGNAL_" + str(number))


def emit(path, marker, value, maximum, token):
    raw = encode(value)
    need(len(raw) <= maximum, "TERMINAL_RECORD_LIMIT")
    need(not token or (token.encode("ascii") not in raw and
                      base64.b64encode(token.encode("ascii")) not in raw), "PRIVATE_OUTPUT_REJECTED")
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    print(marker + raw.decode("ascii").rstrip("\n"), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selection", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    token, relay, output = "", None, None
    outcome = 1
    try:
        selected_raw = regular_bytes(args.selection, 65536)
        need(hashlib.sha256(selected_raw).hexdigest() == os.environ.get("P196_SELECTION_SHA256"),
             "SELECTION_WHOLE_HASH")
        selected = parse(selected_raw)
        validate_selection(selected)
        for name, expected in selected["programs"].items():
            need(identity(regular_bytes(Path(__file__).parent / name, expected["bytes"])) == expected,
                 "OWNED_PROGRAM_IDENTITY")
        event = parse(regular_bytes(os.environ["GITHUB_EVENT_PATH"], LIMITS["event_bytes"]))
        context = event_binding(selected, event, os.environ)
        output = Path(args.output)
        need(output.is_absolute() and not output.exists(), "FRESH_OUTPUT_REQUIRED")
        output.mkdir(mode=0o700, parents=False)
        install_limits()
        for number in (signal.SIGALRM, signal.SIGTERM, signal.SIGINT, signal.SIGXCPU):
            signal.signal(number, signal_stop)
        signal.setitimer(signal.ITIMER_REAL, LIMITS["wall_seconds"])
        token = os.environ.pop("GITHUB_TOKEN", "")
        relay = Relay(token, context, publication_ready=lambda value: emit(
            output / "plan.json", "P196_EVIDENCE_TRANSFER_PLAN ", value,
            LIMITS["manifest_bytes"], token))
        relay.execute()
        outcome = 0
    except BaseException as error:
        code = safe_error(error)
        if relay is not None:
            relay.failure = code
            relay.complete = False
        else:
            print("P196_EVIDENCE_TRANSFER_REJECTED " + encode({
                "complete": False, "failure": code, "archive_requests": 0,
                "blob_posts": 0, "source_comparison_rerun": False}).decode("ascii").strip(),
                  flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    if relay is not None and output is not None:
        try:
            emit(output / "manifest.json", "P196_EVIDENCE_TRANSFER_MANIFEST ",
                 relay.manifest(), LIMITS["manifest_bytes"], token)
            emit(output / "receipt.json", "P196_EVIDENCE_TRANSFER_RECEIPT ",
                 relay.receipt(), LIMITS["receipt_bytes"], token)
        except BaseException as error:
            print("P196_EVIDENCE_TRANSFER_TERMINAL_FAILURE " + safe_error(error), flush=True)
            outcome = 1
    return outcome


if __name__ == "__main__":
    sys.exit(main())
