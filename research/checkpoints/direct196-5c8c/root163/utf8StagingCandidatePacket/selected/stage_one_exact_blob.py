#!/usr/bin/env python3
"""Selected candidate: stage one fully verified original immutable Git blob.

The separate entry adapter first requires the exact detached activation,
ordinary push identity, complete reviewed tree, and independent PASS review.
This module implements no workflow, ref, tree, commit, branch, maintenance,
source regeneration, provider, or native operation. Execution remains pending.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import resource
import signal
import ssl
import stat
import sys
import tempfile
import time
import zlib

WRITE_ENABLED = True
REPOSITORY = "taco-jpg/p196-algorithm"
API_HOST = "api.github.com"
API_VERSION = "2022-11-28"
BLOB_ENDPOINT = "/repos/" + REPOSITORY + "/git/blobs"
LAYOUT = {
    "bytes": 19165,
    "sha256": "6acc5c482a161244e0977e048251a7709e90b188ff14e3a9e116cc327c514713",
    "git_blob": "98532b5f62bec45ae400d65339e09e7bea7ace99",
}
CARRIER = {
    "bytes": 8250099,
    "sha256": "af7f3d3c8d8019b44970b45966b91cd1330a7e09fea282c6ce4c6f1ae1fe2f24",
    "git_blob": "fde03dfb4b2740dfbb474689d4cc058f4a942479",
}
MEMBER = {
    "bytes": 42505068,
    "sha256": "c73a213b13585f79eaca44be33c745262071912ca16eda60956d43f10c579e86",
    "git_blob": "e00539a1bf4aafd88ddd473e78fc7b32e30d89e8",
}
MEMBER_PATH = "generated/docs/catalog/sources.json"
TARGET_PATH = "docs/catalog/sources.json"
CHUNK_COUNT = 21
RAW_CHUNK_MAX = 2 * 1024 * 1024
GZIP_CHUNK_MAX = 3 * 1024 * 1024
JSON_RESPONSE_MAX = 65536
WALL_SECONDS = 1200
MEMORY_LIMIT = 768 * 1024 * 1024
CPU_SECONDS = 300
FILE_BYTES_LIMIT = 64 * 1024 * 1024
IO_CHUNK = 1024 * 1024
POST_BYTES = 46185155
POST_REQUEST = {
    "bytes": 46185155,
    "sha256": "05333ee44d58ca9c7603b872b7f6a553d695b35af50dcb66ef04e6563d06d0d6",
    "git_blob": "89bc6decea7238f2a83ec99b19bbc8f2887da2d1",
}
ALLOWED_GETS = {LAYOUT["git_blob"], CARRIER["git_blob"], MEMBER["git_blob"]}


class StageError(Exception):
    pass


def require(value, code):
    if not value:
        raise StageError(code)


def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "DUPLICATE_JSON_KEY")
        result[key] = value
    return result


def reject_constant(_value):
    raise StageError("NONFINITE_JSON_NUMBER")


def parse_json(raw):
    require(isinstance(raw, bytes), "JSON_INPUT_TYPE")
    return json.loads(raw.decode("utf-8", "strict"),
                      object_pairs_hook=unique_pairs,
                      parse_constant=reject_constant)


def identity(raw):
    require(isinstance(raw, (bytes, bytearray)), "PIN_INPUT_TYPE")
    git = hashlib.sha1()
    git.update(b"blob " + str(len(raw)).encode("ascii") + b"\0")
    git.update(raw)
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": git.hexdigest()}


def exact(raw, expected, code):
    require(identity(raw) == expected, code)


def shape_pin(pin, cap):
    require(isinstance(pin, dict)
            and set(pin) == {"bytes", "sha256", "git_blob"}, "PIN_KEYS")
    require(type(pin["bytes"]) is int and 0 <= pin["bytes"] <= cap, "PIN_SIZE")
    require(isinstance(pin["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
            "PIN_SHA256")
    require(isinstance(pin["git_blob"], str)
            and re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"]) is not None,
            "PIN_GIT")


def remaining(deadline):
    seconds = deadline - time.monotonic()
    require(seconds > 0, "WALL_DEADLINE")
    return max(0.01, min(60.0, seconds))


def alarm_expired(_signum, _frame):
    raise StageError("WALL_DEADLINE")


def tighten_limits():
    for which, cap in ((resource.RLIMIT_AS, MEMORY_LIMIT),
                       (resource.RLIMIT_CPU, CPU_SECONDS),
                       (resource.RLIMIT_FSIZE, FILE_BYTES_LIMIT),
                       (resource.RLIMIT_CORE, 0)):
        soft, hard = resource.getrlimit(which)
        new_soft = cap if soft == resource.RLIM_INFINITY else min(soft, cap)
        new_hard = cap if hard == resource.RLIM_INFINITY else min(hard, cap)
        resource.setrlimit(which, (min(new_soft, new_hard), new_hard))


def private_write(path, raw):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(fd, "wb") as out:
            out.write(raw)
            out.flush()
            os.fsync(out.fileno())
    except BaseException:
        raise


def save_receipt(work, receipt):
    raw = (json.dumps(receipt, sort_keys=True, indent=2,
                      allow_nan=False) + "\n").encode("utf-8")
    temporary = work / "receipt.next.json"
    require(not temporary.exists(), "STALE_RECEIPT_TEMP")
    private_write(temporary, raw)
    os.replace(temporary, work / "receipt.json")


def headers(token, media):
    return {
        "Accept": media,
        "Accept-Encoding": "identity",
        "Authorization": "Bearer " + token,
        "User-Agent": "p196-exact-single-blob-stager",
        "X-GitHub-Api-Version": API_VERSION,
    }


def connection(deadline):
    return http.client.HTTPSConnection(
        API_HOST, timeout=remaining(deadline),
        context=ssl.create_default_context())


def validate_response(response, expected_status, cap):
    require(response.status == expected_status,
            "HTTP_STATUS_" + str(response.status))
    require(response.getheader("Content-Encoding", "identity").lower()
            in ("", "identity"), "HTTP_CONTENT_ENCODING")
    length = response.getheader("Content-Length")
    if length is not None:
        require(re.fullmatch(r"[0-9]+", length) is not None, "HTTP_LENGTH_FORMAT")
        require(int(length) <= cap, "HTTP_LENGTH_BOUND")


def read_response(response, conn, cap, deadline, sink):
    count = 0
    while True:
        seconds = remaining(deadline)
        if conn.sock is not None:
            conn.sock.settimeout(seconds)
        part = response.read(min(IO_CHUNK, cap - count + 1))
        if not part:
            break
        count += len(part)
        require(count <= cap, "HTTP_BODY_BOUND")
        sink(part)
    return count


def get_exact_blob(pin, token, deadline):
    require(pin["git_blob"] in ALLOWED_GETS, "GET_SCOPE")
    out = bytearray()
    conn = connection(deadline)
    try:
        conn.request("GET", BLOB_ENDPOINT + "/" + pin["git_blob"],
                     headers=headers(token, "application/vnd.github.raw+json"))
        response = conn.getresponse()
        validate_response(response, 200, pin["bytes"])
        read_response(response, conn, pin["bytes"], deadline, out.extend)
    finally:
        conn.close()
    exact(out, pin, "GET_COMPLETE_BLOB_IDENTITY")
    return bytes(out)


def decode_member(layout_raw, carrier_raw):
    exact(layout_raw, LAYOUT, "LAYOUT_IDENTITY")
    exact(carrier_raw, CARRIER, "CARRIER_IDENTITY")
    layout, carrier = parse_json(layout_raw), parse_json(carrier_raw)
    require(layout["schema"] ==
            "p196.original-sources-carrier-layout-for-disabled-stager.v1",
            "LAYOUT_SCHEMA")
    require(layout["carrier"] == CARRIER, "LAYOUT_CARRIER")
    require(set(carrier) == set(layout["carrier_top_level_keys"]),
            "CARRIER_TOP_KEYS")
    for key, expected in (
        ("schema", layout["carrier_schema"]),
        ("status", layout["carrier_status"]),
        ("original_run", 52763589711),
        ("original_artifact", 18247170934),
        ("original_zip_sha256",
         "641731f3f32316a785df21beda9d55616bf77eb16cee0e82fd2bb23e0af2b48f"),
        ("relay_run", 52779019395),
        ("relay_commit", "a72a6eff95b9a6da45aac012b5bdfed7f7951b5d"),
        ("bundle_manifest", layout["bundle_manifest"]),
        ("member", layout["member"]),
    ):
        require(carrier[key] == expected, "CARRIER_FIELD_" + key)
    member = carrier["member"]
    require(member["path"] == MEMBER_PATH
            and member["target_path"] == TARGET_PATH
            and member["role"] == "actual_generated_file"
            and member["mode"] == "100644"
            and member["encoding"] == "utf-8", "MEMBER_ROLE_PATH")
    require({key: member[key] for key in MEMBER} == MEMBER, "MEMBER_PIN")
    require(layout["payload_field"] == "chunks[i].data", "PAYLOAD_FIELD")
    chunks, expected_chunks = carrier["chunks"], layout["chunks"]
    require(isinstance(chunks, list) and isinstance(expected_chunks, list)
            and len(chunks) == CHUNK_COUNT
            and len(expected_chunks) == CHUNK_COUNT, "CHUNK_COUNT")
    original_keys = {"path", "index", "count", "offset", "original_member",
                     "raw_chunk", "gzip_chunk", "data"}
    descriptor_keys = (original_keys - {"data"}) | {
        "data_encoding", "data_characters"}
    assembled = bytearray(MEMBER["bytes"])
    observed = []
    raw_total = 0
    compressed_total = 0
    for index, (chunk, expected) in enumerate(zip(chunks, expected_chunks)):
        require(isinstance(chunk, dict) and set(chunk) == original_keys,
                "CHUNK_KEYS_" + str(index))
        require(isinstance(expected, dict) and set(expected) == descriptor_keys,
                "DESCRIPTOR_KEYS_" + str(index))
        for key in original_keys - {"data"}:
            require(chunk[key] == expected[key],
                    "CHUNK_DESCRIPTOR_" + str(index) + "_" + key)
        require(type(chunk["index"]) is int and chunk["index"] == index
                and type(chunk["count"]) is int
                and chunk["count"] == CHUNK_COUNT
                and type(chunk["offset"]) is int
                and chunk["offset"] == index * RAW_CHUNK_MAX,
                "CHUNK_ORDER_GEOMETRY_" + str(index))
        require(chunk["path"] == MEMBER_PATH
                and chunk["original_member"] == MEMBER,
                "CHUNK_MEMBER_" + str(index))
        shape_pin(chunk["raw_chunk"], RAW_CHUNK_MAX)
        shape_pin(chunk["gzip_chunk"], GZIP_CHUNK_MAX)
        raw_size = min(RAW_CHUNK_MAX, MEMBER["bytes"] - chunk["offset"])
        require(raw_size > 0 and chunk["raw_chunk"]["bytes"] == raw_size,
                "CHUNK_RAW_SIZE_" + str(index))
        encoded = chunk["data"]
        require(isinstance(encoded, str) and encoded.isascii()
                and expected["data_encoding"] == "base64"
                and len(encoded) == expected["data_characters"]
                and len(encoded) == 4 * ((chunk["gzip_chunk"]["bytes"] + 2) // 3),
                "CHUNK_BASE64_SIZE_" + str(index))
        compressed = base64.b64decode(encoded, validate=True)
        require(base64.b64encode(compressed).decode("ascii") == encoded,
                "CHUNK_BASE64_CANONICAL_" + str(index))
        exact(compressed, chunk["gzip_chunk"], "CHUNK_GZIP_IDENTITY_" + str(index))
        decoder = zlib.decompressobj(31)
        raw = decoder.decompress(compressed, raw_size + 1)
        require(len(raw) == raw_size and decoder.eof
                and not decoder.unused_data and not decoder.unconsumed_tail,
                "CHUNK_SINGLE_GZIP_EOF_BOUND_" + str(index))
        exact(raw, chunk["raw_chunk"], "CHUNK_RAW_IDENTITY_" + str(index))
        offset = chunk["offset"]
        assembled[offset:offset + raw_size] = raw
        raw_total += raw_size
        compressed_total += len(compressed)
        observed.append({key: expected[key] for key in sorted(descriptor_keys)})
    require(raw_total == MEMBER["bytes"] and compressed_total == 6176476,
            "COMPLETE_CHUNK_TOTALS")
    exact(assembled, MEMBER, "COMPLETE_MEMBER_IDENTITY")
    # No regeneration, JSON reformatting, newline conversion or recompression.
    # chunk_joins/qualification remain provenance bound by the exact carrier pin;
    # only original, fully pinned chunk data are decoded.
    return bytes(assembled), observed



SAFE_GITHUB_MESSAGES = frozenset({
    "Validation Failed", "Validation failed", "Invalid request",
    "Problems parsing JSON", "Body should be a JSON object",
    "Not Found", "Bad credentials", "Requires authentication",
    "Resource not accessible by integration",
    "Resource not accessible by personal access token",
    "Repository access blocked", "API rate limit exceeded",
    "This API request has been rate limited.",
    "This API request was rejected due to abuse rate limiting.",
    "Sorry, we can't create a file this large.",
    "Sorry, the blob is too large.", "Blob is too large", "Blob is too big",
    "content is too large", "Content is too large",
})
SAFE_ERROR_RESOURCES = frozenset({"Blob", "GitBlob", "Repository", "blob", "repository"})
SAFE_ERROR_FIELDS = frozenset({"content", "encoding", "sha", "repository"})
SAFE_ERROR_CODES = frozenset({
    "missing", "missing_field", "invalid", "already_exists", "unprocessable",
    "too_large", "too_big", "custom", "forbidden", "rate_limited",
})

def safe_github_message(value):
    if not isinstance(value, str) or len(value) > 512:
        return None
    if value in SAFE_GITHUB_MESSAGES:
        return value
    if re.fullmatch(
        r"(?:[Cc]ontent|[Bb]lob|[Ff]ile|[Rr]equest(?: body)?) "
        r"is too (?:large|big|long)"
        r"(?: \(maximum is [0-9]{1,12} (?:bytes|characters)\))?\.?", value
    ):
        return value
    return None

def safe_blob_error(response, conn, deadline):
    """Keep only declared nonsecret fields; never persist a raw response body."""
    from http import HTTPStatus
    try:
        reason = HTTPStatus(response.status).phrase
    except ValueError:
        reason = "UNKNOWN_HTTP_STATUS"
    result = {"http_status": response.status, "canonical_http_reason": reason,
              "response_body_status": "NOT_READ", "raw_response_persisted": False,
              "request_content_persisted": False, "response_headers_persisted": False}
    try:
        encoding = response.getheader("Content-Encoding", "identity").lower()
        if encoding not in ("", "identity"):
            result["response_body_status"] = "UNEXPECTED_ENCODING_NOT_READ"
            return result
        length = response.getheader("Content-Length")
        if length is not None:
            if re.fullmatch(r"[0-9]+", length) is None:
                result["response_body_status"] = "INVALID_LENGTH_NOT_READ"
                return result
            result["declared_response_bytes"] = int(length)
            if int(length) > JSON_RESPONSE_MAX:
                result["response_body_status"] = "OVERSIZE_NOT_READ"
                return result
        body = bytearray()
        read_response(response, conn, JSON_RESPONSE_MAX, deadline, body.extend)
        raw = bytes(body)
        result["response_bytes"] = len(raw)
        result["response_sha256"] = hashlib.sha256(raw).hexdigest()
        result["response_body_status"] = "BOUNDED_JSON_READ"
        value = parse_json(raw)
        if not isinstance(value, dict):
            result["response_body_status"] = "NONOBJECT_JSON_NO_FIELDS_RETAINED"
            return result
        message = safe_github_message(value.get("message"))
        if message is not None:
            result["github_message"] = message
            result["github_message_status"] = "DECLARED_SAFE_MESSAGE"
        else:
            result["github_message_status"] = "ABSENT_OR_UNRECOGNIZED_VALUE_OMITTED"
        errors = value.get("errors")
        if isinstance(errors, list):
            result["error_item_count"] = len(errors)
            result["errors"] = []
            for item in errors[:8]:
                safe = {}
                if isinstance(item, dict):
                    for key, allowed in (
                        ("resource", SAFE_ERROR_RESOURCES),
                        ("field", SAFE_ERROR_FIELDS),
                        ("code", SAFE_ERROR_CODES),
                    ):
                        field = item.get(key)
                        if isinstance(field, str) and field in allowed:
                            safe[key] = field
                    message = safe_github_message(item.get("message"))
                    if message is not None:
                        safe["message"] = message
                result["errors"].append(safe)
            result["error_items_omitted"] = max(0, len(errors) - 8)
        # Unknown values, request echoes, arbitrary body fields, URLs, headers
        # and server-supplied response.reason are never copied into evidence.
    except BaseException as error:
        result["response_body_status"] = "BOUNDED_DIAGNOSTIC_INCOMPLETE"
        result["diagnostic_failure_type"] = type(error).__name__
    return result



def exact_utf8_request(raw):
    require(isinstance(raw, bytes), "IMMUTABLE_UTF8_MEMBER")
    text = raw.decode("utf-8", "strict")
    require(text.encode("utf-8", "strict") == raw, "ORIGINAL_UTF8_ROUNDTRIP")
    payload = json.dumps(
        {"encoding": "utf-8", "content": text},
        ensure_ascii=False, separators=(",", ":"), allow_nan=False
    ).encode("utf-8", "strict")
    exact(payload, POST_REQUEST, "EXACT_MEASURED_UTF8_REQUEST")
    return payload


def post_single_blob(raw, token, deadline, receipt, work):
    require(WRITE_ENABLED is True, "DISABLED")
    require(isinstance(raw, bytes), "IMMUTABLE_POST_INPUT")
    exact(raw, MEMBER, "PRE_POST_COMPLETE_MEMBER")
    payload = exact_utf8_request(raw)
    content_length = len(payload)
    require(content_length == POST_BYTES, "EXACT_POST_BODY_SIZE")
    receipt["status"] = "POST_STARTED_OUTCOME_NOT_YET_OBSERVED"
    receipt["post_attempts"] = 1
    receipt["post_request_bytes"] = content_length
    receipt["post_request_pin"] = identity(payload)
    receipt["post_encoding"] = "utf-8"
    receipt["original_utf8_roundtrip_exact"] = True
    save_receipt(work, receipt)  # Persists before any POST request bytes.
    conn = connection(deadline)
    try:
        conn.putrequest("POST", BLOB_ENDPOINT, skip_accept_encoding=True)
        request_headers = headers(token, "application/vnd.github+json")
        request_headers["Content-Type"] = "application/json"
        request_headers["Content-Length"] = str(content_length)
        for key, value in request_headers.items():
            conn.putheader(key, value)
        conn.endheaders()
        for block in (payload,):
            view = memoryview(block)
            for start in range(0, len(view), IO_CHUNK):
                seconds = remaining(deadline)
                if conn.sock is not None:
                    conn.sock.settimeout(seconds)
                conn.send(view[start:start + IO_CHUNK])
        response = conn.getresponse()
        receipt["post_http_status"] = response.status
        save_receipt(work, receipt)
        if response.status != 201:
            receipt["post_error_diagnostic"] = safe_blob_error(response, conn, deadline)
            save_receipt(work, receipt)
            raise StageError("HTTP_STATUS_" + str(response.status))
        validate_response(response, 201, JSON_RESPONSE_MAX)
        answer = bytearray()
        read_response(response, conn, JSON_RESPONSE_MAX, deadline, answer.extend)
        result = parse_json(bytes(answer))
        require(isinstance(result, dict) and result.get("sha") == MEMBER["git_blob"],
                "POST_RETURNED_GIT_ID")
        receipt["post_returned_git_blob"] = result["sha"]
        receipt["status"] = "CREATED_EXACT_ID_READBACK_PENDING"
        save_receipt(work, receipt)
    finally:
        conn.close()
    # No retry of POST, even if the connection fails after submission.
    return MEMBER["git_blob"]


def read_regular(path, limit):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as source:
        before = os.fstat(source.fileno())
        require(stat.S_ISREG(before.st_mode) and before.st_size <= limit,
                "LOCAL_INPUT_TYPE_OR_BOUND")
        raw = source.read(limit + 1)
        after = os.fstat(source.fileno())
        require(len(raw) == before.st_size
                and (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns)
                == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
                "LOCAL_INPUT_CHANGED")
    return raw


def authorize(plan_raw):
    require(WRITE_ENABLED is True, "DISABLED")
    plan = parse_json(plan_raw)
    required = {"schema", "enabled", "repository", "helper_pin",
                "expected_head", "expected_ref", "expected_workflow_ref",
                "expected_event", "review_record"}
    require(isinstance(plan, dict) and set(plan) == required, "AUTHORIZATION_KEYS")
    require(plan["schema"] == "p196.single-large-blob.root-selected-activation.v1"
            and plan["enabled"] is True and plan["repository"] == REPOSITORY,
            "AUTHORIZATION_SCOPE")
    require(isinstance(plan["expected_head"], str)
            and re.fullmatch(r"[0-9a-f]{40}", plan["expected_head"]) is not None,
            "EXPECTED_HEAD")
    require(isinstance(plan["expected_ref"], str)
            and re.fullmatch(r"refs/heads/[A-Za-z0-9._/-]+",
                             plan["expected_ref"]) is not None,
            "EXPECTED_BRANCH_CONTEXT")
    require(isinstance(plan["expected_workflow_ref"], str)
            and plan["expected_workflow_ref"].startswith(
                REPOSITORY + "/.github/workflows/")
            and plan["expected_workflow_ref"].endswith("@" + plan["expected_ref"]),
            "EXPECTED_WORKFLOW_CONTEXT")
    require(plan["expected_event"] in ("push", "workflow_dispatch"),
            "EXPECTED_EVENT")
    require(isinstance(plan["review_record"], str)
            and re.fullmatch(r"[0-9a-f]{40}", plan["review_record"]) is not None,
            "REVIEW_RECORD")
    shape_pin(plan["helper_pin"], 128 * 1024)
    exact(read_regular(Path(__file__), 128 * 1024),
          plan["helper_pin"], "SELECTED_HELPER_IDENTITY")
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_SHA") == plan["expected_head"]
            and os.environ.get("GITHUB_REF") == plan["expected_ref"]
            and os.environ.get("GITHUB_WORKFLOW_REF") == plan["expected_workflow_ref"]
            and os.environ.get("GITHUB_EVENT_NAME") == plan["expected_event"]
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
            "ACTUAL_CI_CONTEXT")
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    require(re.fullmatch(r"[1-9][0-9]*", run_id) is not None, "ACTUAL_RUN_ID")
    return plan, run_id


def stage(authorization_path):
    require(WRITE_ENABLED is True, "DISABLED")
    tighten_limits()
    deadline = time.monotonic() + WALL_SECONDS
    signal.signal(signal.SIGALRM, alarm_expired)
    signal.setitimer(signal.ITIMER_REAL, WALL_SECONDS)
    plan_raw = read_regular(authorization_path, JSON_RESPONSE_MAX)
    plan, run_id = authorize(plan_raw)
    token = os.environ.pop("LARGE_BLOB_TOKEN", "")
    require(isinstance(token, str) and 0 < len(token) <= 10000
            and "\r" not in token and "\n" not in token
            and token == token.strip(), "EPHEMERAL_TOKEN_REQUIRED")
    base_text = os.environ.get("RUNNER_TEMP", "")
    require(base_text and Path(base_text).is_absolute(), "RUNNER_TEMP_REQUIRED")
    base = Path(base_text)
    require(base.is_dir() and not base.is_symlink(), "RUNNER_TEMP_TYPE")
    work = Path(tempfile.mkdtemp(prefix="exact-generated-blob-", dir=base))
    os.chmod(work, 0o700)
    receipt = {
        "schema": "p196.single-large-blob.actual-staging-receipt.v1",
        "status": "AUTHORIZED_EXECUTION_STARTED",
        "repository": REPOSITORY,
        "actual_run_id": run_id,
        "actual_run_attempt": "1",
        "actual_head": plan["expected_head"],
        "actual_ref_context": plan["expected_ref"],
        "actual_workflow_ref": plan["expected_workflow_ref"],
        "actual_event": plan["expected_event"],
        "review_record": plan["review_record"],
        "authorization_pin": identity(plan_raw),
        "helper_pin": plan["helper_pin"],
        "layout": LAYOUT, "carrier": CARRIER, "member": MEMBER,
        "member_target_path_is_metadata_only": TARGET_PATH,
        "post_attempts": 0,
        "native_actions": 0,
        "maintenance_actions": 0,
        "provider_actions": 0,
        "source_regenerations": 0,
        "ref_mutations": 0,
        "tree_creations": 0,
        "commit_creations": 0,
        "automatic_retries": 0,
        "original_gzip_recompressions": 0,
    }
    save_receipt(work, receipt)
    try:
        layout_raw = get_exact_blob(LAYOUT, token, deadline)
        carrier_raw = get_exact_blob(CARRIER, token, deadline)
        private_write(work / "layout.json", layout_raw)
        private_write(work / "original-gzip-carrier.json", carrier_raw)
        raw, chunk_records = decode_member(layout_raw, carrier_raw)
        remaining(deadline)
        private_write(work / "verified-sources.json", raw)
        receipt["verified_chunks"] = chunk_records
        receipt["verified_raw_bytes"] = len(raw)
        receipt["status"] = "ALL_21_CHUNKS_AND_COMPLETE_MEMBER_VERIFIED"
        save_receipt(work, receipt)
        post_single_blob(raw, token, deadline, receipt, work)
        readback = get_exact_blob(MEMBER, token, deadline)
        require(readback == raw, "WHOLE_READBACK_BYTE_EQUALITY")
        receipt["whole_readback"] = identity(readback)
        receipt["status"] = "BLOB_POST_CONFIRMED_WHOLE_READBACK_VERIFIED"
        receipt["elapsed_seconds"] = WALL_SECONDS - max(
            0.0, deadline - time.monotonic())
        save_receipt(work, receipt)
        return {"status": receipt["status"], "git_blob": MEMBER["git_blob"],
                "receipt_path": str(work / "receipt.json")}
    except BaseException as error:
        code = (str(error) if isinstance(error, StageError)
                else "UNEXPECTED_" + type(error).__name__)
        # Never include exception messages from HTTP/TLS/JSON implementations,
        # response bodies, credentials, headers, endpoint URLs or signed URLs.
        receipt["failure_code"] = code
        if receipt.get("post_returned_git_blob") == MEMBER["git_blob"]:
            receipt["status"] = "POST_CONFIRMED_READBACK_FAILED_OR_INCOMPLETE"
        elif receipt["post_attempts"]:
            receipt["status"] = "POST_OUTCOME_UNCONFIRMED_NO_AUTOMATIC_RETRY"
        else:
            receipt["status"] = "FAILED_BEFORE_ANY_POST"
        save_receipt(work, receipt)
        raise StageError("STAGING_FAILED_RECEIPT_PRESERVED") from None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        token = ""  # No child process or credential-bearing log is created.


def main():
    if WRITE_ENABLED is not True:
        print(json.dumps({
            "status": "DISABLED_PROPOSAL_NO_ACTION",
            "network_requests": 0, "remote_writes": 0,
            "native_actions": 0, "ref_mutations": 0,
        }, sort_keys=True))
        return 0
    parser = argparse.ArgumentParser(
        description="Root-selected exact immutable single-blob staging")
    parser.add_argument("--authorization", type=Path, required=True)
    args = parser.parse_args()
    try:
        result = stage(args.authorization)
    except BaseException as error:
        code = (str(error) if isinstance(error, StageError)
                else "UNEXPECTED_" + type(error).__name__)
        print(json.dumps({"status": "FAILED", "failure_code": code}, sort_keys=True))
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
