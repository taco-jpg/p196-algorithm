#!/usr/bin/env python3
"""Read one fixed original artifact as DATA; publish immutable evidence blobs only."""
import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "research/manager85-isolated-data-recovery"
RUN = 51954568609
ATTEMPT = 1
JOB = 160633898263
HEAD = "9641d0d7528becc830a2d2a2586c0ffdd274890c"
ARTIFACT = 17913763929
ARTIFACT_NAME = "manager181-hosted-prefix83-51954568609-1"
ARCHIVE_BYTES = 42016998
ARCHIVE_SHA = "586d33bac302df4877ec6446d78c640610f3e2da9ae749ee31cefdeb77cb2b36"
NATIVE_ATTEMPT = "exact000_gh51954568609_a1_cde9140f"
EXPECTED_RUN_CONCLUSION = "success"
EXPECTED_JOB_CONCLUSION = "success"
EXPECTED_NATIVE_STEP_CONCLUSION = "success"
EXPECTED_ORIGINAL_ATTEMPT_MODE = "EXACT_ORIGINAL_GRANT_ATTEMPT"

# An incomplete source template cannot construct a requester or acquire a token.
if any(value is None for value in (RUN, ATTEMPT, JOB, HEAD, ARTIFACT, ARTIFACT_NAME,
        ARCHIVE_BYTES, ARCHIVE_SHA, EXPECTED_RUN_CONCLUSION,
        EXPECTED_JOB_CONCLUSION, EXPECTED_NATIVE_STEP_CONCLUSION,
        EXPECTED_ORIGINAL_ATTEMPT_MODE)) or (
        EXPECTED_ORIGINAL_ATTEMPT_MODE != "NO_AUTHORIZED_ATTEMPT_RECORD" and NATIVE_ATTEMPT is None):
    raise SystemExit("INACTIVE_NEW_ORIGINAL_BINDING_UNAVAILABLE_NO_REQUEST")
PREFIX = "/repos/" + REPOSITORY
MARKER = "p196-prefix83-declaration-progress.jsonl"
MIB = 1024 * 1024
CHUNK = MIB
MAX_MEMBERS = 4096
MAX_MEMBER = 128 * MIB
MAX_UNPACKED = 768 * MIB
MAX_EXPORT_ROWS = 512
MAX_EXPORT_BYTES = 144 * MIB
ARCHIVE_PART_BYTES = 4 * MIB
ARCHIVE_PART_COUNT = (ARCHIVE_BYTES + ARCHIVE_PART_BYTES - 1) // ARCHIVE_PART_BYTES
# 512 numbered exports + exact ZIP parts + 16 fixed metadata/supplement records.
MAX_SELECTED = MAX_EXPORT_ROWS + ARCHIVE_PART_COUNT + 16
# Original ZIP + unchanged export cap + 24MiB provider + 64MiB census +
# 4MiB export inventory + 1MiB ZIP index + 4MiB final manifest + 50MiB supplements.
MAX_SELECTED_BYTES = ARCHIVE_BYTES + MAX_EXPORT_BYTES + 147 * MIB
MAX_BLOB = 64 * MIB
WALL_SECONDS = 900
CPU_SECONDS = 600
TIMEOUT = 45
API = "https://api.github.com"
GET_FIXED = {
    PREFIX + "/actions/runs/51954568609/attempts/1",
    PREFIX + "/actions/runs/51954568609/attempts/1/jobs?per_page=100",
    PREFIX + "/actions/artifacts/17913763929",
    PREFIX + "/actions/artifacts/17913763929/zip",
}
BLOB_PATH = PREFIX + "/git/blobs"
TOKEN = None
ROOT = None
HTTP_CALLS = 0
DOWNLOADS = 0
PUBLISH_COUNT = 0
PUBLISHED_BYTES = 0
CONSOLE_BYTES = 0
ROWS = []
CENSUS = []
ERRORS = []
OBSERVED = {}
MANIFEST_ATTEMPTED = False
MANIFEST_PUBLICATION = None
JOURNAL = []
JOURNAL_BYTES = 0
MAX_JOURNAL_EVENTS = 4 * MAX_SELECTED + 64
MAX_JOURNAL_BYTES = MIB
START = time.monotonic()


class ReaderError(Exception):
    pass


def need(ok, code):
    if not ok:
        raise ReaderError(code)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def git_sha(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


def encoded(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode("utf-8")


def loads(raw):
    def unique(items):
        result = {}
        for key, value in items:
            need(key not in result, "DUPLICATE_JSON_KEY")
            result[key] = value
        return result
    return json.loads(raw.decode("utf-8", errors="strict"), object_pairs_hook=unique)


def pin(raw):
    return {"bytes": len(raw), "sha256": sha(raw), "git_blob": git_sha(raw)}


def say(value):
    global CONSOLE_BYTES
    raw = (json.dumps(value, ensure_ascii=True, sort_keys=True) + "\n").encode()
    need(TOKEN is None or TOKEN.encode() not in raw, "TOKEN_IN_OUTPUT_REJECTED")
    need(CONSOLE_BYTES + len(raw) <= 128 * 1024, "CONSOLE_BOUND")
    CONSOLE_BYTES += len(raw)
    print(raw.decode("utf-8"), end="", flush=True)


def write_fresh(path, raw):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb", buffering=0) as stream:
        view = memoryview(raw)
        while view:
            n = stream.write(view[:CHUNK])
            need(type(n) is int and 0 < n <= min(CHUNK, len(view)), "SHORT_LOCAL_WRITE")
            view = view[n:]
        os.fsync(stream.fileno())


def regular(path, cap):
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        before = os.fstat(stream.fileno())
        need(stat.S_ISREG(before.st_mode) and before.st_size <= cap, "REGULAR_INPUT_BOUND")
        raw = stream.read(cap + 1)
        after = os.fstat(stream.fileno())
    need(len(raw) == before.st_size and len(raw) <= cap, "REGULAR_INPUT_LENGTH")
    need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
         (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns), "REGULAR_INPUT_CHANGED")
    return raw


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None


OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())


def open_request(url, method, headers, data=None):
    global HTTP_CALLS
    need(time.monotonic() - START < WALL_SECONDS, "HTTP_AFTER_WALL_DEADLINE_REJECTED")
    HTTP_CALLS += 1
    need(HTTP_CALLS <= 2 * MAX_SELECTED + 32, "HTTP_CALL_BOUND")
    request = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        return OPENER.open(request, timeout=TIMEOUT)
    except urllib.error.HTTPError as error:
        if error.code in (301, 302, 303, 307, 308):
            return error
        error.close()
        raise ReaderError("HTTP_STATUS_" + str(error.code)) from None
    except (urllib.error.URLError, TimeoutError, OSError):
        raise ReaderError("HTTP_TRANSPORT_FAILED_NO_RETRY") from None


def bounded_response(response, cap):
    with response:
        need(response.status == 200 or response.status == 201, "HTTP_RESPONSE_STATUS")
        declared = response.headers.get("Content-Length")
        if declared is not None:
            need(declared.isdecimal() and int(declared) <= cap, "HTTP_DECLARED_LENGTH_BOUND")
        out = bytearray()
        while True:
            part = response.read(min(CHUNK, cap + 1 - len(out)))
            if not part:
                break
            out.extend(part)
            need(len(out) <= cap, "HTTP_BODY_BOUND")
        if declared is not None:
            need(len(out) == int(declared), "HTTP_INCOMPLETE_DECLARED_BODY")
        return bytes(out)


def api(method, path, data=None, cap=8 * MIB):
    allowed_get = path in GET_FIXED or re.fullmatch(re.escape(BLOB_PATH) + r"/[0-9a-f]{40}", path)
    need((method == "GET" and allowed_get) or (method == "POST" and path == BLOB_PATH),
         "UNAUTHORIZED_API_METHOD_OR_PATH")
    headers = {"Accept": "application/vnd.github+json", "Authorization": "Bearer " + TOKEN,
               "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "manager257-fixed-original-artifact-reader"}
    if data is not None:
        headers["Content-Type"] = "application/json"
    return open_request(API + path, method, headers, data)


def api_json(path):
    raw = bounded_response(api("GET", path), 8 * MIB)
    return raw, loads(raw)


def journal(event, details=None):
    global JOURNAL_BYTES
    value = {"sequence": len(JOURNAL), "event": event,
             "elapsed_seconds": time.monotonic() - START, "details": details or {}}
    raw = (json.dumps(value, ensure_ascii=True, sort_keys=True, separators=(",", ":")) + "\n").encode()
    need(TOKEN is None or TOKEN.encode() not in raw, "TOKEN_IN_JOURNAL_REJECTED")
    need(len(JOURNAL) < MAX_JOURNAL_EVENTS and JOURNAL_BYTES + len(raw) <= MAX_JOURNAL_BYTES,
         "ACTUAL_JOURNAL_BOUND")
    fd = os.open(ROOT / "acquisition-publication.jsonl",
                 os.O_WRONLY | os.O_APPEND | os.O_NOFOLLOW | os.O_CLOEXEC)
    with os.fdopen(fd, "wb", buffering=0) as stream:
        need(stream.write(raw) == len(raw), "ACTUAL_JOURNAL_WRITE")
        os.fsync(stream.fileno())
    JOURNAL.append(value)
    JOURNAL_BYTES += len(raw)


def pre_download_budget():
    need(DOWNLOADS == 0 and PUBLISH_COUNT == 3, "PRE_DOWNLOAD_ONCE_AND_PROVIDER_BOUNDARY")
    need(ARCHIVE_PART_COUNT == 11 and MAX_SELECTED == 539 and
         MAX_SELECTED_BYTES == 347152614, "FROZEN_FINITE_PUBLICATION_PLAN")
    need(PUBLISHED_BYTES <= 24 * MIB, "THREE_PROVIDER_ORIGINALS_BYTE_BOUND")
    remaining_publications = MAX_SELECTED - PUBLISH_COUNT
    remaining_http = 2 * remaining_publications + 2
    remaining_bytes = ARCHIVE_BYTES + MAX_EXPORT_BYTES + 123 * MIB
    need(HTTP_CALLS + remaining_http <= 2 * MAX_SELECTED + 32,
         "INTERNAL_HTTP_BUDGET_BEFORE_ORIGINAL_DOWNLOAD")
    need(PUBLISHED_BYTES + remaining_bytes <= MAX_SELECTED_BYTES,
         "OUTPUT_BUDGET_BEFORE_ORIGINAL_DOWNLOAD")
    value = {"schema": "manager257-reader-pre-download-internal-budget-v1",
             "original_downloads_so_far": DOWNLOADS, "http_calls_so_far": HTTP_CALLS,
             "publications_so_far": PUBLISH_COUNT, "published_bytes_so_far": PUBLISHED_BYTES,
             "remaining_publications_max": remaining_publications,
             "remaining_http_calls_max": remaining_http, "remaining_bytes_max": remaining_bytes,
             "internal_caps_feasible": True, "external_provider_quota_or_throughput_guaranteed": False,
             "native_or_original_export_bound_changed": False}
    OBSERVED["pre_download_internal_budget"] = value
    journal("PRE_DOWNLOAD_INTERNAL_BUDGET_VERIFIED", value)

def publish(label, raw, origin, extra=None, is_manifest=False):
    global PUBLISH_COUNT, PUBLISHED_BYTES
    need(len(raw) <= MAX_BLOB, "GIT_BODY_BOUND")
    need(PUBLISH_COUNT < MAX_SELECTED and PUBLISHED_BYTES + len(raw) <= MAX_SELECTED_BYTES,
         "GIT_PUBLICATION_TOTAL_BOUND")
    need(TOKEN.encode() not in raw, "CURRENT_TOKEN_IN_ORIGINAL_BODY_REJECTED")
    identity = pin(raw)
    journal("PUBLICATION_ATTEMPT", {**identity, "label_sha256": sha(label.encode("utf-8")),
                                   "is_manifest": is_manifest})
    request = encoded({"content": base64.b64encode(raw).decode("ascii"), "encoding": "base64"})
    created_raw = bounded_response(api("POST", BLOB_PATH, request), MIB)
    created = loads(created_raw)
    need(created.get("sha") == identity["git_blob"], "CREATED_GIT_IDENTITY")
    journal("PUBLICATION_CREATED", {"git_blob": identity["git_blob"], "http_calls": HTTP_CALLS})
    readback_raw = bounded_response(api("GET", BLOB_PATH + "/" + identity["git_blob"]),
                                   2 * len(raw) + 2 * MIB)
    readback = loads(readback_raw)
    need(readback.get("encoding") == "base64" and readback.get("sha") == identity["git_blob"],
         "GIT_READBACK_ENCODING")
    try:
        decoded = base64.b64decode("".join(readback["content"].split()), validate=True)
    except (ValueError, KeyError, TypeError):
        raise ReaderError("GIT_READBACK_BASE64") from None
    need(decoded == raw and readback.get("size") == len(raw), "COMPLETE_GIT_READBACK_DIFFERS")
    PUBLISH_COUNT += 1
    PUBLISHED_BYTES += len(raw)
    number = PUBLISH_COUNT
    write_fresh(ROOT / "retained" / ("%03d.bin" % number), raw)
    write_fresh(ROOT / "api" / ("%03d-create.json" % number), created_raw)
    write_fresh(ROOT / "api" / ("%03d-readback.json" % number), readback_raw)
    row = {"label": label, **identity, "origin": origin,
           "immutable_blob_created_and_complete_readback_verified": True}
    if extra:
        row.update(extra)
    if not is_manifest:
        ROWS.append(row)
    journal("PUBLICATION_FULL_READBACK_VERIFIED", {"git_blob": identity["git_blob"],
            "publication_count": PUBLISH_COUNT, "publication_bytes": PUBLISHED_BYTES})
    say({"record": "IMMUTABLE_BLOB", "sequence": number,
         "git_blob": identity["git_blob"], "bytes": len(raw)})
    return row


def provider_inputs():
    run_raw, run = api_json(PREFIX + "/actions/runs/51954568609/attempts/1")
    jobs_raw, jobs = api_json(PREFIX + "/actions/runs/51954568609/attempts/1/jobs?per_page=100")
    artifact_raw, artifact = api_json(PREFIX + "/actions/artifacts/17913763929")
    need(run.get("id") == RUN and run.get("run_attempt") == ATTEMPT and
         run.get("head_sha") == HEAD and run.get("status") == "completed" and
         run.get("conclusion") == EXPECTED_RUN_CONCLUSION, "ORIGINAL_RUN_IDENTITY")
    actual_jobs = jobs.get("jobs", [])
    need(jobs.get("total_count") == 1 and len(actual_jobs) == 1, "ORIGINAL_JOB_COUNT")
    job = actual_jobs[0]
    need(job.get("id") == JOB and job.get("run_id") == RUN and job.get("run_attempt") == ATTEMPT and
         job.get("head_sha") == HEAD and job.get("status") == "completed" and
         job.get("conclusion") == EXPECTED_JOB_CONCLUSION, "ORIGINAL_JOB_IDENTITY")
    steps = {row["number"]: row for row in job["steps"]}
    need(all(steps[n]["conclusion"] == "success" for n in (14, 15, 16, 32, 33)) and
         steps[13]["conclusion"] == EXPECTED_NATIVE_STEP_CONCLUSION, "ORIGINAL_EXPORTS_NOT_TERMINAL")
    need(artifact.get("id") == ARTIFACT and artifact.get("name") == ARTIFACT_NAME and
         artifact.get("size_in_bytes") == ARCHIVE_BYTES and
         artifact.get("digest") == "sha256:" + ARCHIVE_SHA and artifact.get("expired") is False and
         artifact.get("workflow_run", {}).get("id") == RUN and
         artifact.get("workflow_run", {}).get("head_sha") == HEAD, "ORIGINAL_ARTIFACT_IDENTITY")
    for label, raw in (("provider/run.json", run_raw), ("provider/jobs.json", jobs_raw),
                       ("provider/artifact.json", artifact_raw)):
        publish(label, raw, "ORIGINAL_PROVIDER_JSON_BYTES")
    OBSERVED["provider_completed_original_exports"] = True


def download_archive():
    global DOWNLOADS
    need(DOWNLOADS == 0, "ARTIFACT_DOWNLOAD_ALREADY_ATTEMPTED")
    DOWNLOADS += 1
    journal("ORIGINAL_ARCHIVE_REQUESTED", {"download_calls": DOWNLOADS, "artifact_id": ARTIFACT})
    response = api("GET", PREFIX + "/actions/artifacts/17913763929/zip")
    with response:
        need(response.status in (302, 307), "ARTIFACT_REDIRECT_REQUIRED")
        location = response.headers.get("Location")
        need(isinstance(location, str), "ARTIFACT_REDIRECT_MISSING")
    parsed = urllib.parse.urlsplit(location)
    host = parsed.hostname or ""
    need(parsed.scheme == "https" and parsed.username is None and parsed.password is None and
         parsed.port in (None, 443) and not parsed.fragment and
         (host.endswith(".blob.core.windows.net") or host.endswith(".githubusercontent.com") or
          host.endswith(".amazonaws.com")), "ARTIFACT_REDIRECT_HOST_REJECTED")
    # This separate request has no Authorization, API headers, cookies or proxy credentials.
    response = open_request(location, "GET", {"User-Agent": "manager257-fixed-original-artifact-reader"})
    raw = bounded_response(response, ARCHIVE_BYTES)
    need(len(raw) == ARCHIVE_BYTES and sha(raw) == ARCHIVE_SHA, "WHOLE_ORIGINAL_ARCHIVE_IDENTITY")
    write_fresh(ROOT / "original.zip", raw)
    journal("ORIGINAL_ARCHIVE_BYTES_VERIFIED", {"bytes": len(raw), "sha256": sha(raw)})
    OBSERVED["archive"] = {"bytes": len(raw), "sha256": sha(raw), "download_calls_in_this_reader": 1,
        "reason_for_distinct_hosted_read": "Sole original archive acquisition after terminal notification through the reviewed DATA reader; no prior connector artifact acquisition",
        "prior_connector_file_id": None,
        "prior_connector_artifact_requests": 0,
        "authorization_forwarded_to_storage": False, "zip_crc_verified": False}
    return raw


def preserve_original_archive_parts(raw):
    need(len(raw) == ARCHIVE_BYTES, "EXACT_ARCHIVE_PART_SOURCE_LENGTH")
    parts = []
    digest = hashlib.sha256()
    offset = 0
    while offset < len(raw):
        piece = raw[offset:offset + ARCHIVE_PART_BYTES]
        digest.update(piece)
        part_index = len(parts)
        row = publish("ARCHIVE/original.zip/part-%03d" % part_index, piece,
                      "ORIGINAL_ARCHIVE_BYTE_PART",
                      {"part_index": part_index, "offset": offset,
                       "whole_bytes": ARCHIVE_BYTES, "whole_sha256": ARCHIVE_SHA})
        parts.append(row)
        offset += len(piece)
    need(offset == ARCHIVE_BYTES and len(parts) == ARCHIVE_PART_COUNT and
         digest.hexdigest() == ARCHIVE_SHA, "EXACT_ARCHIVE_PART_COVERAGE")
    value = {"schema": "manager257-original-artifact-lossless-byte-index-v1",
             "repository": REPOSITORY, "source_commit": HEAD, "run_id": RUN,
             "run_attempt": ATTEMPT, "job_id": JOB, "artifact_id": ARTIFACT,
             "artifact_name": ARTIFACT_NAME, "archive_bytes": ARCHIVE_BYTES,
             "archive_sha256": ARCHIVE_SHA, "part_bytes_max": ARCHIVE_PART_BYTES,
             "part_count": len(parts), "parts": parts,
             "reassembly": "Concatenate complete raw immutable part bodies in part_index order, without separators; verify exact length and whole SHA256.",
             "native_calls": 0, "acceptance": None, "library_save_performed": False}
    body = encoded(value)
    need(len(body) <= MIB, "LOSSLESS_ARCHIVE_INDEX_BOUND")
    record = publish("ARCHIVE/original.zip/INDEX.json", body,
                     "READER_LOSSLESS_ORIGINAL_ARCHIVE_INDEX")
    OBSERVED["lossless_original_archive_index"] = record
    OBSERVED["original_archive_retention"] = "COMPLETE_IMMUTABLE_BYTE_PARTS_AND_INDEX_NO_LIBRARY_SAVE"

def safe_path(name, directory=False):
    need(isinstance(name, str) and name and len(name.encode("utf-8")) <= 4096 and
         not name.startswith("/") and "\\" not in name and "\0" not in name and
         not any(ord(ch) < 32 or ord(ch) == 127 for ch in name), "ZIP_UNSAFE_NAME")
    trimmed = name[:-1] if directory and name.endswith("/") else name
    parts = trimmed.split("/")
    need(all(part not in ("", ".", "..") and ":" not in part for part in parts), "ZIP_UNSAFE_COMPONENT")
    need(PurePosixPath(trimmed).as_posix() == trimmed, "ZIP_NONCANONICAL_PATH")
    return trimmed


def inspect_archive(raw):
    archive = zipfile.ZipFile(io.BytesIO(raw))
    infos = archive.infolist()
    need(0 < len(infos) <= MAX_MEMBERS, "ZIP_MEMBER_COUNT")
    names = set()
    unpacked = 0
    for item in infos:
        directory = item.is_dir()
        name = safe_path(item.filename, directory)
        need(name not in names, "ZIP_DUPLICATE_OR_AMBIGUOUS_PATH")
        names.add(name)
        kind = stat.S_IFMT(item.external_attr >> 16)
        need(kind in ((0, stat.S_IFDIR) if directory else (0, stat.S_IFREG)),
             "ZIP_SPECIAL_FILE_REJECTED")
        need(not item.flag_bits & 1 and item.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
             "ZIP_ENCRYPTED_OR_UNSUPPORTED")
        need(0 <= item.file_size <= MAX_MEMBER and 0 <= item.compress_size <= ARCHIVE_BYTES,
             "ZIP_MEMBER_SIZE_BOUND")
        unpacked += item.file_size
        need(unpacked <= MAX_UNPACKED, "ZIP_TOTAL_UNPACKED_BOUND")
    index = {item.filename: item for item in infos}
    for item in infos:
        digest = hashlib.sha256()
        count = 0
        crc = 0
        with archive.open(item, "r") as stream:
            while True:
                part = stream.read(CHUNK)
                if not part:
                    break
                count += len(part)
                need(count <= item.file_size, "ZIP_ACTUAL_MEMBER_BOUND")
                digest.update(part)
                crc = zlib.crc32(part, crc)
        need(count == item.file_size and (crc & 0xffffffff) == item.CRC, "WHOLE_ZIP_CRC_OR_LENGTH")
        CENSUS.append({"path": item.filename, "directory": item.is_dir(), "bytes": count,
            "compressed_bytes": item.compress_size, "sha256": digest.hexdigest(),
            "crc32": "%08x" % item.CRC, "mode": item.external_attr >> 16,
            "compression": item.compress_type})
    OBSERVED["archive"]["members"] = len(infos)
    OBSERVED["archive"]["uncompressed_bytes"] = unpacked
    OBSERVED["archive"]["zip_crc_verified"] = True
    publish("archive/member-census.json", encoded(CENSUS), "READER_COMPLETE_ORIGINAL_MEMBER_CENSUS")
    return archive, index


def read_member(archive, index, name, cap):
    need(name in index and not index[name].is_dir(), "SELECTED_ORIGINAL_MEMBER_MISSING")
    item = index[name]
    need(item.file_size <= cap, "SELECTED_ORIGINAL_MEMBER_BOUND")
    with archive.open(item) as stream:
        raw = stream.read(cap + 1)
    need(len(raw) == item.file_size and len(raw) <= cap and
         (zlib.crc32(raw) & 0xffffffff) == item.CRC, "SELECTED_ORIGINAL_MEMBER_INTEGRITY")
    return raw


def brief_error(label, raw):
    if not (label.endswith("/compile.log") or label.endswith("/native.full.log") or
            label.endswith("/bridge-failure.json")):
        return
    if "console_original_error" in OBSERVED or len(raw) == 0:
        return
    if len(raw) <= 16 * 1024:
        value = {"record": "COMPLETE_SMALL_ORIGINAL_ERROR_BYTES", "label": label, **pin(raw),
                 "encoding": "base64", "base64": base64.b64encode(raw).decode("ascii")}
        OBSERVED["console_original_error"] = {"label": label, "complete": True, **pin(raw)}
        say(value)
    else:
        fragments = []
        offset = 0
        total = 0
        for line in raw.splitlines(keepends=True):
            if (b"error:" in line or b"Error" in line or b"Traceback" in line) and len(line) <= 2048:
                if len(fragments) >= 8 or total + len(line) > 8192:
                    break
                fragments.append({"offset": offset, "bytes": len(line),
                                  "base64": base64.b64encode(line).decode("ascii")})
                total += len(line)
            offset += len(line)
        say({"record": "BOUNDED_EXACT_ORIGINAL_ERROR_LINE_BYTES", "label": label,
             "full_log": pin(raw), "complete_console_log": False, "fragments": fragments})
        OBSERVED["console_original_error"] = {"label": label, "complete": False, **pin(raw)}


def select_originals(archive, index):
    anchors = [name for name in index if name.endswith("terminal-export/export-inventory.json")]
    need(len(anchors) == 1, "ORIGINAL_INVENTORY_ANCHOR")
    inventory_name = anchors[0]
    root = inventory_name[:-len("terminal-export/export-inventory.json")]
    inventory_raw = read_member(archive, index, inventory_name, 4 * MIB)
    inventory = loads(inventory_raw)
    need(inventory.get("schema") == "manager181-prefix83-complete-original-evidence-export-v1" and
         inventory.get("native_calls_by_exporter") == 0 and inventory.get("new_acceptance") is False and
         inventory.get("reconstructed_receipts") == 0, "ORIGINAL_INVENTORY_IDENTITY")
    records = inventory.get("files")
    need(isinstance(records, list) and 0 < len(records) <= MAX_EXPORT_ROWS, "ORIGINAL_EXPORT_ROWS")
    need(len({r["path"] for r in records}) == len(records) and
         len({r["label"] for r in records}) == len(records), "DUPLICATE_ORIGINAL_EXPORT")
    bounds = inventory.get("bounds", {})
    need(bounds == {"max_file": 64 * MIB, "raw_total": 96 * MIB,
                    "export_total": MAX_EXPORT_BYTES, "max_rows": MAX_EXPORT_ROWS},
         "UNCHANGED_ORIGINAL_EXPORT_CAPS")
    totals = inventory.get("totals", {})
    need(type(totals.get("export")) is int and 0 <= totals["export"] <= MAX_EXPORT_BYTES and
         type(totals.get("raw")) is int and 0 <= totals["raw"] <= 96 * MIB,
         "ORIGINAL_EXPORT_TOTAL_BOUNDS")
    expected_data = {"DATA/final_result.json", "DATA/source_inventory.json",
        "DATA/compatible_restore_map.json", "DATA/old95_evidence/receipt.json",
        "DATA/runtime_evidence/materialization-result.json",
        "DATA/runtime_evidence/materialization-journal.jsonl",
        "DATA/workspace-bootstrap.json", "DATA/all_acquisitions.json"}
    observed_data = set()
    bodies = {}
    exported_bytes = 0
    for row in records:
        need(re.fullmatch(r"\d{4}\.(txt|json)", row["path"]) and row.get("original_complete") is True and
             type(row.get("bytes")) is int and 0 <= row["bytes"] <= MAX_BLOB and
             re.fullmatch(r"[0-9a-f]{64}", row["sha256"]), "ORIGINAL_EXPORT_ROW_SHAPE")
        safe_path(row["label"])
        member = root + "terminal-export/" + row["path"]
        raw = read_member(archive, index, member, MAX_BLOB)
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "ORIGINAL_EXPORT_BYTES_DIFFER")
        # Preserve every exact numbered row, including original DATA95/runtime evidence.
        need(row["label"].startswith(("DATA/", "PREFIX83/", "PACKET/", "NATIVE/", "INPUT/")),
             "UNEXPECTED_ORIGINAL_EXPORT_LABEL")
        if row["label"].startswith("DATA/"):
            original_label = re.sub(r"/chunk-[0-9]+$", "", row["label"])
            need(original_label in expected_data, "UNEXPECTED_ORIGINAL_DATA_LABEL")
            observed_data.add(original_label)
        bodies[row["label"]] = (raw, member)
        exported_bytes += len(raw)
        need(exported_bytes <= MAX_EXPORT_BYTES, "COMPLETE_NUMBERED_EXPORT_BYTE_BOUND")
    need(len(bodies) == len(records) and exported_bytes == totals["export"],
         "COMPLETE_ORIGINAL_NUMBERED_EXPORT_COVERAGE")
    if inventory.get("status") == "COMPLETE_SELECTED_ORIGINAL_EVIDENCE_NO_ACCEPTANCE":
        need(observed_data == expected_data, "COMPLETE_EXPORT_REQUIRES_ALL_EIGHT_DATA_ORIGINALS")
    OBSERVED["complete_numbered_export_count"] = len(records)
    OBSERVED["complete_numbered_export_bytes"] = exported_bytes
    OBSERVED["original_data_labels_preserved"] = sorted(observed_data)
    OBSERVED["missing_original_data_labels"] = sorted(expected_data - observed_data)
    publish("EXPORT/export-inventory.json", inventory_raw, "ORIGINAL_EXPORT_INVENTORY_BYTES",
            {"zip_member": inventory_name})
    OBSERVED["exporter_status"] = inventory.get("status")
    OBSERVED["exporter_errors"] = inventory.get("errors")
    OBSERVED["missing_original_selection"] = [
        row for row in inventory.get("original_selection", [])
        if row.get("status") != "COMPLETE_ORIGINAL_BYTES"]
    def priority(label):
        if label == "PREFIX83/workflow/native_outer_terminal.json":
            return (0, label)
        if label == "NATIVE/receipt.json":
            return (1, label)
        if label.endswith("/compile.json"):
            return (2, label)
        if label.endswith("/compile.log"):
            return (3, label)
        if label == "PREFIX83/workflow/native.full.log":
            return (4, label)
        return (5, label)
    for label in sorted(bodies, key=priority):
        raw, member = bodies[label]
        publish(label, raw, "ORIGINAL_COMPLETE_NUMBERED_EXPORT_BYTES", {"zip_member": member})
        brief_error(label, raw)
    grant_pair = bodies.get("PREFIX83/state/grant-bridge-result.json")
    attempt = None
    if EXPECTED_ORIGINAL_ATTEMPT_MODE == "NO_AUTHORIZED_ATTEMPT_RECORD":
        need(EXPECTED_NATIVE_STEP_CONCLUSION == "skipped" and grant_pair is None, "UNEXPECTED_GRANT_RECORD_FOR_CONFIRMED_PREGRANT_ORIGINAL")
    else:
        need(EXPECTED_ORIGINAL_ATTEMPT_MODE == "EXACT_ORIGINAL_GRANT_ATTEMPT" and grant_pair is not None, "EXACT_ORIGINAL_GRANT_RECORD_REQUIRED")
    if grant_pair:
        grant = loads(grant_pair[0])
        candidate = grant.get("attempt_id")
        need(grant.get("schema") == "manager181-hosted-prefix83-grant-bridge-result-v1" and
             grant.get("status") == "EXACT_ROOT_GRANT_VALIDATED_CONTROLLER_NOT_INVOKED" and
             grant.get("native_calls") == 0 and isinstance(candidate, str) and
             re.fullmatch(r"exact000_gh51954568609_a1_[0-9a-f]{8}", candidate) and
             candidate == NATIVE_ATTEMPT and
             grant.get("actual_hosted_run", {}).get("GITHUB_RUN_ID") == str(RUN) and
             grant.get("actual_hosted_run", {}).get("GITHUB_RUN_ATTEMPT") == str(ATTEMPT) and
             grant.get("actual_hosted_run", {}).get("GITHUB_SHA") == HEAD,
             "ORIGINAL_ATTEMPT_IDENTITY")
        attempt = candidate
    OBSERVED["actual_native_attempt_id_from_original_grant_record"] = attempt
    supplemental = [
        ("resource_observation/ready.json", 131072),
        ("resource_observation/summary.json", 131072),
        ("resource_observation/samples.jsonl", 32 * MIB),
        ("resource_observation/declaration-progress.original.jsonl", 262144),
        ("workflow/resource-observer.full.log", MIB),
        ("workflow/prepare.full.log", 8 * MIB),
        ("workflow/wait.full.log", 8 * MIB),
    ]
    if attempt:
        relative = "execution/attempts/" + attempt + "/"
        supplemental += [
            (relative + "evidence/declaration-progress-before.json", 131072),
            (relative + "inputs/lean/" + MARKER, 262144),
        ]
    need(len(supplemental) <= 9 and sum(cap for name, cap in supplemental) <= 50 * MIB,
         "SUPPLEMENT_FIXED_BUDGET")
    absent = []
    for name, cap in supplemental:
        member = root + name
        if member not in index:
            absent.append({"path": name, "status": "ABSENT_NOT_RECONSTRUCTED"})
            continue
        raw = read_member(archive, index, member, cap)
        publish("SUPPLEMENT/" + name, raw, "ORIGINAL_ARCHIVE_MEMBER_BYTES", {"zip_member": member})
        if name.endswith("/" + MARKER):
            complete_lines = []
            offset = 0
            for line in raw.splitlines(keepends=True):
                if not line.endswith(b"\n") or len(line) > 4096:
                    break
                try:
                    value = loads(line)
                except (ValueError, UnicodeError):
                    break
                complete_lines.append(value)
                offset += len(line)
            OBSERVED["marker_boundary"] = {
                "complete_record_count": len(complete_lines), "complete_prefix_bytes": offset,
                "original_bytes": len(raw), "original_sha256": sha(raw),
                "unparsed_suffix_bytes": len(raw) - offset,
                "last_complete_record": complete_lines[-1] if complete_lines else None,
                "marker_end_is_acceptance": False}
    OBSERVED["supplement_absent_originals"] = absent
    return inventory


def terminal_manifest(error=None):
    return {
        "schema": "manager257-fixed-exact000-run51954568609-reader-manifest-v1",
        "status": "COMPLETE_ORIGINAL_DATA_CUSTODY_NO_ACCEPTANCE" if error is None else
                  "PARTIAL_ORIGINAL_DATA_CUSTODY_READER_FAILURE_NO_ACCEPTANCE",
        "original": {"repository": REPOSITORY, "run_id": RUN, "run_attempt": ATTEMPT,
                     "job_id": JOB, "source_commit": HEAD, "artifact_id": ARTIFACT,
                     "artifact_name": ARTIFACT_NAME, "archive_bytes": ARCHIVE_BYTES,
                     "archive_sha256": ARCHIVE_SHA},
        "reader_execution": {key: os.environ.get(key) for key in
            ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_RUN_ID",
             "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")},
        "source_sha256": OBSERVED.get("reader_source_sha256"),
        "actual_acquisition_publication_journal": JOURNAL,
        "journal_bytes_before_manifest": JOURNAL_BYTES,
        "journal_cutoff": "BEFORE_FINAL_MANIFEST_SERIALIZATION; own later publication is separately recorded by FINAL_READER_MANIFEST console receipt",
        "observations": OBSERVED, "published_originals_and_records": ROWS,
        "errors": ERRORS, "terminal_error": error,
        "provider_http_calls": HTTP_CALLS, "hosted_artifact_download_calls": DOWNLOADS,
        "local_connector_redownloads": 0, "native_calls": 0, "proof_acceptance": None,
        "resource_limit_changes_to_original_attempt": False,
        "branch_or_ref_writes": 0, "source_or_original_workflow_writes": 0,
        "elapsed_seconds": time.monotonic() - START,
        "limits": {"wall_seconds": WALL_SECONDS, "cpu_seconds": CPU_SECONDS,
                   "address_space_bytes": 2 * 1024 * MIB, "cpu_affinity_count": 1,
                   "zip_members": MAX_MEMBERS, "single_uncompressed_member": MAX_MEMBER,
                   "total_uncompressed": MAX_UNPACKED, "publication_count": MAX_SELECTED,
                   "publication_bytes": MAX_SELECTED_BYTES, "console_bytes": 128 * 1024},
        "interpretation": "Original diagnostics and partial products only. No proof acceptance, kill cause, missing receipt or native stage is reconstructed.",
    }


def finish(error=None):
    global MANIFEST_ATTEMPTED, MANIFEST_PUBLICATION
    need(not MANIFEST_ATTEMPTED, "MANIFEST_ALREADY_ATTEMPTED")
    MANIFEST_ATTEMPTED = True
    journal("FINAL_MANIFEST_SERIALIZATION_STARTED", {"has_error": error is not None,
            "verified_publications": PUBLISH_COUNT, "original_downloads": DOWNLOADS})
    raw = encoded(terminal_manifest(error))
    need(len(raw) <= 4 * MIB, "FINAL_MANIFEST_BYTE_BOUND")
    write_fresh(ROOT / "manifest.json", raw)
    result = publish("reader/manifest.json", raw, "READER_COMPLETE_CUSTODY_MANIFEST",
                     is_manifest=True)
    MANIFEST_PUBLICATION = result
    say({"record": "FINAL_READER_MANIFEST", "status": loads(raw)["status"],
         "manifest": result, "native_calls": 0, "proof_acceptance": None})


def main():
    global TOKEN, ROOT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expected-self", required=True)
    args = parser.parse_args()
    self_raw = regular(Path(__file__), MIB)
    need(re.fullmatch(r"[0-9a-f]{64}", args.expected_self) and sha(self_raw) == args.expected_self,
         "READER_SELF_IDENTITY")
    need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
         os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and
         os.environ.get("GITHUB_EVENT_NAME") == "push" and
         re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")),
         "READER_ACTUAL_EXECUTION_CONTEXT")
    ROOT = Path(__file__).absolute().parent
    need(ROOT.is_dir() and not ROOT.is_symlink() and ROOT.stat().st_uid == os.getuid(),
         "READER_OWNED_ROOT")
    os.umask(0o077)
    (ROOT / "retained").mkdir(mode=0o700)
    (ROOT / "api").mkdir(mode=0o700)
    write_fresh(ROOT / "acquisition-publication.jsonl", b"")
    allowed = os.sched_getaffinity(0)
    need(bool(allowed), "READER_CPU_AFFINITY_UNAVAILABLE")
    os.sched_setaffinity(0, {min(allowed)})
    resource.setrlimit(resource.RLIMIT_AS, (2 * 1024 * MIB, 2 * 1024 * MIB))
    resource.setrlimit(resource.RLIMIT_CPU, (CPU_SECONDS, CPU_SECONDS + 5))
    resource.setrlimit(resource.RLIMIT_FSIZE, (192 * MIB, 192 * MIB))
    def deadline(signum, frame):
        raise ReaderError("READER_WALL_DEADLINE")
    signal.signal(signal.SIGALRM, deadline)
    signal.alarm(WALL_SECONDS)
    TOKEN = os.environ.pop("GITHUB_TOKEN", None)
    need(isinstance(TOKEN, str) and 20 <= len(TOKEN) <= 4096, "READER_STEP_TOKEN_MISSING")
    OBSERVED["reader_source_sha256"] = sha(self_raw)
    try:
        provider_inputs()
        pre_download_budget()
        original = download_archive()
        archive, index = inspect_archive(original)
        preserve_original_archive_parts(original)
        with archive:
            select_originals(archive, index)
        finish()
        return 0
    except Exception as error:
        # Never print URL-bearing exception repr, environment, token, or a partial body as complete.
        code = str(error) if isinstance(error, ReaderError) else type(error).__name__
        ERRORS.append({"error_type": type(error).__name__, "code": code})
        try:
            journal("READER_FAILURE", {"error_type": type(error).__name__, "code": code,
                    "original_downloads": DOWNLOADS, "verified_publications": PUBLISH_COUNT,
                    "http_calls": HTTP_CALLS})
        except Exception as journal_error:
            ERRORS.append({"error_type": type(journal_error).__name__,
                           "code": "ACTUAL_FAILURE_JOURNAL_UNAVAILABLE_OR_BOUND"})
        try:
            if not MANIFEST_ATTEMPTED:
                finish({"error_type": type(error).__name__, "code": code})
            else:
                say({"record": "READER_FAILURE_AFTER_MANIFEST_ATTEMPT",
                     "error_type": type(error).__name__, "code": code,
                     "manifest_publication": MANIFEST_PUBLICATION,
                     "original_downloads": DOWNLOADS, "provider_http_calls": HTTP_CALLS,
                     "already_verified_blob_count": len(ROWS),
                     "journal_events": len(JOURNAL), "journal_bytes": JOURNAL_BYTES,
                     "native_calls": 0, "proof_acceptance": None})
        except Exception as final_error:
            final_code = str(final_error) if isinstance(final_error, ReaderError) else type(final_error).__name__
            say({"record": "READER_FAILURE_MANIFEST_UNAVAILABLE", "error_type": type(error).__name__,
                 "code": code, "manifest_error_type": type(final_error).__name__, "manifest_code": final_code,
                 "already_verified_blob_count": len(ROWS), "previous_console_blob_ids_remain_exact": True,
                 "native_calls": 0, "proof_acceptance": None})
        return 2
    finally:
        signal.alarm(0)
        TOKEN = None


if __name__ == "__main__":
    raise SystemExit(main())
