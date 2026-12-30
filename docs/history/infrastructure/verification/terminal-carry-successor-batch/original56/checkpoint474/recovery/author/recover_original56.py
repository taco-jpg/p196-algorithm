#!/usr/bin/env python3
"""Exact Original56 evidence recovery and immutable Git blob publication; no refs or source execution."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

REPO = "taco-jpg/p196-algorithm"
PLAN_STATUS = "DRAFT_NATIVE56_IMMUTABLE_EVIDENCE_RECOVERY_UNACTIVATED"
BRANCH = "main"
RECOVERY_BRANCH = "main"
NATIVE_RUN = 52768543251
NATIVE_JOB = 163327085508
NATIVE_HEAD = "0149097f8599ab557c0d0e6f1699f7a3ee145abf"
NATIVE_WORKFLOW_ID = 472486473
NATIVE_WORKFLOW_PATH = ".github/workflows/research-494839-native311-once.yml"
NATIVE_ATTEMPT = 1
NATIVE_RUN_CONCLUSION = "failure"
NATIVE_JOB_CONCLUSION = "failure"
ARTIFACT_ID = 18247119658
ARTIFACT_NAME = "p196-494839-native311-52768543251-1"
ARTIFACT_BYTES = 24924553
ARTIFACT_SHA256 = "d5f6927b3eba84d4215ab0021f71de6c24cf3af820e9518935e965c2c7782802"
CONTROL_DIR = "research/checkpoints/494839-native56-immutable-evidence-recovery"
SCRIPT_PATH = CONTROL_DIR + "/recover_original56.py"
ACTIVATION_PATH = CONTROL_DIR + "/ACTIVATE.json"
EXPORT_WORKFLOW = "P196 494839 Original56 immutable evidence recovery"
EXPORT_WORKFLOW_PATH = ".github/workflows/research-494839-native56-immutable-evidence-recovery.yml"
CHECKPOINT = "research/checkpoints/494839-native56-evidence-" + str(NATIVE_RUN)
API = "https://api.github.com"
MAX_ENTRIES = 10000
MAX_MEMBER_BYTES = 128 * 1024 * 1024
MAX_TOTAL_BYTES = 1024 * 1024 * 1024
MAX_LOG_BYTES = 2750000
MAX_SELECTED_RAW_BYTES = 1000000
ROOT = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
OUT = Path(os.environ["RUNNER_TEMP"]).resolve() / "p196-native56-immutable-evidence-recovery"
BUNDLE = OUT / "bundle"
TOKEN = os.environ.get("GITHUB_TOKEN", "")
EVENTS = []
ZIP_MEMBERS = {}
HEX40 = re.compile(r"^[0-9a-f]{40}$")

MAX_BLOB_POSTS = 512
MAX_BLOB_BYTES = 64 * 1024 * 1024
MAX_PUBLISHED_RAW_BYTES = 256 * 1024 * 1024
BLOB_POST_MIN_INTERVAL_SECONDS = 1.0
BLOB_ATTEMPTS = []
PUBLISHED_BLOBS = {}
PUBLISHED_RAW_BYTES = 0
LAST_BLOB_POST = 0.0


class EvidenceError(RuntimeError):
    pass

def require(condition, message):
    if not condition:
        raise EvidenceError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def safe_headers(headers):
    keys = ("Content-Length", "X-RateLimit-Limit", "X-RateLimit-Remaining",
            "X-RateLimit-Reset", "X-RateLimit-Resource", "Retry-After",
            "X-GitHub-Request-Id")
    return {k: headers[k] for k in keys if headers.get(k) is not None}


def allowed_download_host(host):
    return (host == "api.github.com" or host == "github.com"
            or host.endswith(".github.com")
            or host.endswith(".githubusercontent.com")
            or host.endswith(".blob.core.windows.net")
            or host.endswith(".amazonaws.com"))

class RestrictedRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, newurl):
        u = urllib.parse.urlparse(newurl)
        require(u.scheme == "https" and u.hostname and not u.username
                and not u.password and allowed_download_host(u.hostname),
                "Rejected download redirect host or scheme")
        redirected = super().redirect_request(request, response, code, message, headers, newurl)
        if redirected is not None and u.hostname != "api.github.com":
            redirected.remove_header("Authorization")
        return redirected

OPENER = urllib.request.build_opener(RestrictedRedirect())



def download(endpoint, destination, max_bytes):
    allowed = {
        "/repos/" + REPO + "/actions/runs/" + str(NATIVE_RUN),
        "/repos/" + REPO + "/actions/jobs/" + str(NATIVE_JOB),
        "/repos/" + REPO + "/actions/artifacts/" + str(ARTIFACT_ID),
        "/repos/" + REPO + "/actions/artifacts/" + str(ARTIFACT_ID) + "/zip",
    }
    require(endpoint in allowed, "Only four frozen read-only API endpoints are allowed")
    request = urllib.request.Request(API + endpoint, headers={
        "Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "p196-evidence-export",
    })
    destination.parent.mkdir(parents=True, exist_ok=True)
    part = destination.with_name(destination.name + ".part")
    started = time.monotonic()
    try:
        with OPENER.open(request, timeout=60) as response:
            require(response.status == 200, "Unexpected API/download response status")
            digest = hashlib.sha256()
            size = 0
            with part.open("xb") as out:
                while True:
                    chunk = response.read(1024 * 1024)
                    if not chunk:
                        break
                    size += len(chunk)
                    require(size <= max_bytes, "Download exceeds its frozen byte limit")
                    digest.update(chunk)
                    out.write(chunk)
            EVENTS.append({"endpoint": endpoint, "status": response.status,
                           "headers": safe_headers(response.headers),
                           "bytes": size, "elapsed_seconds": time.monotonic() - started})
        part.replace(destination)
        return {"bytes": size, "sha256": digest.hexdigest()}
    except urllib.error.HTTPError as error:
        api_message = None
        try:
            body = error.read(8193)
            value = json.loads(body) if len(body) <= 8192 else {}
            if isinstance(value, dict) and isinstance(value.get("message"), str):
                api_message = " ".join(value["message"].split())
                if TOKEN:
                    api_message = api_message.replace(TOKEN, "[REDACTED]")
                api_message = api_message[:512]
        except Exception:
            pass
        EVENTS.append({"endpoint": endpoint, "status": error.code,
                       "headers": safe_headers(error.headers),
                       "api_message": api_message,
                       "elapsed_seconds": time.monotonic() - started})
        raise EvidenceError("GitHub HTTP failure at frozen endpoint: " + endpoint
                            + " (status " + str(error.code) + ")") from None
    except urllib.error.URLError:
        raise EvidenceError("Transport failure at frozen endpoint: " + endpoint) from None


def api_json(endpoint, filename):
    path = BUNDLE / "metadata" / filename
    download(endpoint, path, 4 * 1024 * 1024)
    return json.loads(path.read_bytes())


def extract_originals(archive):
    destination = BUNDLE / "originals"
    destination.mkdir()
    seen = set()
    total = 0
    with zipfile.ZipFile(archive, "r") as zipped:
        entries = zipped.infolist()
        require(0 < len(entries) <= MAX_ENTRIES, "Unexpected ZIP entry count")
        for entry in entries:
            name = entry.filename
            require(name and "\\" not in name and not any(ord(c) < 32 for c in name),
                    "Unsafe ZIP member spelling")
            path = PurePosixPath(name)
            require(not path.is_absolute() and not name.startswith("/"),
                    "Absolute ZIP member rejected")
            parts = name[:-1].split("/") if entry.is_dir() else name.split("/")
            require(all(part and part not in (".", "..") and ":" not in part
                        and part.lower() != ".git" for part in parts),
                    "Unsafe ZIP member path")
            canonical = "/".join(parts)
            require(canonical not in seen, "Duplicate ZIP member path")
            seen.add(canonical)
            require(not entry.flag_bits & 1, "Encrypted ZIP member rejected")
            require(entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    "Unsupported ZIP compression")
            mode = entry.external_attr >> 16
            kind = stat.S_IFMT(mode)
            require(kind in (0, stat.S_IFREG, stat.S_IFDIR),
                    "ZIP links or special files rejected")
            require(entry.file_size <= MAX_MEMBER_BYTES, "ZIP member exceeds byte limit")
            total += entry.file_size
            require(total <= MAX_TOTAL_BYTES, "ZIP total exceeds byte limit")
            target = destination.joinpath(*parts)
            require(target.resolve().is_relative_to(destination.resolve()),
                    "ZIP destination escaped extraction root")
            if entry.is_dir():
                require(kind in (0, stat.S_IFDIR) and entry.file_size == 0,
                        "Directory ZIP metadata mismatch")
                target.mkdir(parents=True, exist_ok=True)
                continue
            require(kind in (0, stat.S_IFREG), "File ZIP metadata mismatch")
            target.parent.mkdir(parents=True, exist_ok=True)
            actual_size = 0
            with zipped.open(entry, "r") as incoming, target.open("xb") as output:
                while True:
                    chunk = incoming.read(1024 * 1024)
                    if not chunk:
                        break
                    actual_size += len(chunk)
                    require(actual_size <= entry.file_size, "ZIP member expanded beyond declared size")
                    output.write(chunk)
            require(actual_size == entry.file_size, "ZIP member size mismatch")
            os.chmod(target, 0o755 if mode & 0o111 else 0o644)
            ZIP_MEMBERS["originals/" + canonical] = {
                "original_zip_name": name, "declared_bytes": entry.file_size,
                "crc32": format(entry.CRC, "08x"), "original_unix_mode": mode,
                "compression": entry.compress_type,
            }
    require(ZIP_MEMBERS, "Artifact contains no original files")
    return len(ZIP_MEMBERS), total


def file_record(path):
    size = path.stat().st_size
    digest = hashlib.sha256()
    blob = hashlib.sha1(("blob " + str(size) + "\0").encode("ascii"))
    with path.open("rb") as incoming:
        while True:
            chunk = incoming.read(1024 * 1024)
            if not chunk:
                break
            digest.update(chunk)
            blob.update(chunk)
    relative = path.relative_to(BUNDLE).as_posix()
    row = {"path": relative, "bytes": size, "sha256": digest.hexdigest(),
           "git_blob": blob.hexdigest(),
           "git_mode": "100755" if path.stat().st_mode & 0o111 else "100644"}
    if relative in ZIP_MEMBERS:
        row["zip_member"] = ZIP_MEMBERS[relative]
    return row


def byte_pin(data):
    return {"bytes": len(data), "sha256": sha256(data),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def check_pin(data, pin, label):
    actual = byte_pin(data)
    require(all(pin.get(key) == actual[key] for key in ("bytes", "sha256", "git_blob")),
            label + " byte identity")
    return actual

def readonly_git(args):
    require(args and args[0] in ("rev-parse", "show", "status", "diff-tree"),
            "Only local read-only Git commands are allowed")
    env = dict(os.environ)
    for key in ("GITHUB_TOKEN", "GH_TOKEN"):
        env.pop(key, None)
    env["GIT_NO_LAZY_FETCH"] = "1"
    env["GIT_NO_REPLACE_OBJECTS"] = "1"
    env["GIT_TERMINAL_PROMPT"] = "0"
    env["GIT_OPTIONAL_LOCKS"] = "0"
    result = subprocess.run(["git", "--no-replace-objects", *args],
        cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        timeout=20, check=False)
    require(result.returncode == 0, "Local read-only Git identity check failed")
    return result.stdout.decode("utf-8").strip()

def validate_preparation():
    require(PLAN_STATUS == "ROOT_FROZEN_NATIVE56_IMMUTABLE_EVIDENCE_RECOVERY",
            "Original56 recovery remains an unactivated preparation")
    require(type(NATIVE_RUN) is int and NATIVE_RUN > 0 and
            type(NATIVE_JOB) is int and NATIVE_JOB > 0 and
            type(ARTIFACT_ID) is int and ARTIFACT_ID > 0 and
            type(ARTIFACT_BYTES) is int and ARTIFACT_BYTES > 0,
            "Root must freeze exact positive original run/job/artifact identities")
    require(isinstance(NATIVE_HEAD, str) and HEX40.fullmatch(NATIVE_HEAD),
            "Root must freeze the exact original56 activation head")
    require(isinstance(ARTIFACT_NAME, str) and ARTIFACT_NAME and
            isinstance(ARTIFACT_SHA256, str) and
            re.fullmatch(r"[0-9a-f]{64}", ARTIFACT_SHA256),
            "Root must freeze the exact original artifact name and SHA256")
    terminal = ("success", "failure", "cancelled", "timed_out", "action_required",
                "neutral", "skipped", "stale", "startup_failure")
    require(NATIVE_RUN_CONCLUSION in terminal and NATIVE_JOB_CONCLUSION in terminal,
            "Root must freeze the observed original terminal dispositions")


def validate_activation():
    validate_preparation()
    require(TOKEN, "Missing dedicated evidence workflow token")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "Recovery repository mismatch")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + RECOVERY_BRANCH,
            "Recovery must run on the separately authorized main branch")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Recovery is push-only")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Recovery attempt must be one")
    require(os.environ.get("GITHUB_WORKFLOW") == EXPORT_WORKFLOW and
            os.environ.get("GITHUB_WORKFLOW_REF") ==
                REPO + "/" + EXPORT_WORKFLOW_PATH + "@refs/heads/" + RECOVERY_BRANCH and
            os.environ.get("GITHUB_WORKFLOW_SHA") == os.environ.get("GITHUB_SHA"),
            "Exact separate recovery workflow and same-push revision")
    head = os.environ.get("GITHUB_SHA", "")
    require(HEX40.fullmatch(head), "Invalid recovery activation head")
    require(readonly_git(["rev-parse", "HEAD"]) == head, "Checkout identity mismatch")
    require(readonly_git(["status", "--porcelain"]) == "", "Checkout must start clean")
    activation_bytes = (ROOT / ACTIVATION_PATH).read_bytes()
    activation = json.loads(activation_bytes)
    require(activation.get("schema") == "P196_NATIVE56_IMMUTABLE_EVIDENCE_RECOVERY_ACTIVATION_V1" and
            activation.get("status") == "ROOT_REVIEWED_IMMUTABLE_EVIDENCE_RECOVERY_ACTIVATION" and
            activation.get("root_authorized_evidence_only") is True,
            "Recovery activation is still an unapproved placeholder")
    require(activation.get("recovery_branch") == RECOVERY_BRANCH and
            activation.get("original_branch") == BRANCH,
            "Current recovery branch and immutable native branch are separate")
    parent = activation.get("expected_stage_parent", "")
    require(isinstance(parent, str) and HEX40.fullmatch(parent),
            "Root must freeze one exact stage parent")
    require(readonly_git(["show", "-s", "--format=%P", head]).split() == [parent],
            "Recovery activation must have the exact single prepared parent")
    require(readonly_git(["diff-tree", "--no-commit-id", "--name-only", "-r", head]).splitlines()
            == [ACTIVATION_PATH], "Only the dedicated recovery selector may change")
    expected = {"native_run_id": NATIVE_RUN, "native_job_id": NATIVE_JOB,
        "native_head": NATIVE_HEAD, "native_attempt": NATIVE_ATTEMPT,
        "artifact_id": ARTIFACT_ID, "artifact_bytes": ARTIFACT_BYTES,
        "artifact_sha256": ARTIFACT_SHA256,
        "native_run_number": 56, "native_workflow_id": NATIVE_WORKFLOW_ID,
        "native_workflow_path": NATIVE_WORKFLOW_PATH, "native_job_name": "originals",
        "native_run_conclusion": NATIVE_RUN_CONCLUSION,
        "native_job_conclusion": NATIVE_JOB_CONCLUSION,
        "artifact_name": ARTIFACT_NAME}
    require(activation.get("original") == expected, "Frozen original56 identity mismatch")
    check_pin((ROOT / SCRIPT_PATH).read_bytes(), activation["script_pin"],
              "Reviewed recovery script")
    check_pin((ROOT / EXPORT_WORKFLOW_PATH).read_bytes(), activation["workflow_pin"],
              "Reviewed recovery workflow")
    selector = activation["selector"]
    require(selector == {"kind": "publish_immutable"},
            "Only the fixed immutable-evidence publication selector is allowed")
    require(activation.get("root_authorized_immutable_blobs") is True and
            activation.get("publication") == publication_policy(),
            "Separate explicit authorization for immutable Git blobs only")
    dump(BUNDLE / "metadata" / "recovery_activation.json", activation)
    return head, parent, selector

def verify_native_metadata():
    run = api_json("/repos/" + REPO + "/actions/runs/" + str(NATIVE_RUN), "native_run.json")
    require(run.get("id") == NATIVE_RUN and run.get("run_number") == 56 and
            run.get("run_attempt") == NATIVE_ATTEMPT, "Native run/number/attempt mismatch")
    require(run.get("status") == "completed" and run.get("conclusion") == NATIVE_RUN_CONCLUSION,
            "Original56 does not match its exact frozen terminal disposition")
    require(run.get("head_sha") == NATIVE_HEAD and run.get("head_branch") == BRANCH and
            run.get("event") == "push", "Original native head/branch/event mismatch")
    require(run.get("workflow_id") == NATIVE_WORKFLOW_ID and
            run.get("path") == NATIVE_WORKFLOW_PATH, "Original native workflow mismatch")
    require(run.get("repository", {}).get("full_name") == REPO and
            run.get("head_repository", {}).get("full_name") == REPO,
            "Original native repository mismatch")
    job = api_json("/repos/" + REPO + "/actions/jobs/" + str(NATIVE_JOB), "native_job.json")
    require(job.get("id") == NATIVE_JOB and job.get("run_id") == NATIVE_RUN and
            job.get("head_sha") == NATIVE_HEAD and job.get("status") == "completed" and
            job.get("conclusion") == NATIVE_JOB_CONCLUSION and job.get("name") == "originals",
            "Original native job identity or terminal disposition mismatch")
    if "run_attempt" in job:
        require(job["run_attempt"] == NATIVE_ATTEMPT, "Original job attempt mismatch")
    normalized = {key: job[key] for key in
                  ("id", "name", "status", "conclusion", "run_id", "logs_url", "steps")
                  if key in job}
    dump(BUNDLE / "metadata" / "native_job_normalized.json", normalized)
    artifact = api_json("/repos/" + REPO + "/actions/artifacts/" + str(ARTIFACT_ID),
                        "original_artifact.json")
    require(artifact.get("id") == ARTIFACT_ID and artifact.get("name") == ARTIFACT_NAME and
            artifact.get("size_in_bytes") == ARTIFACT_BYTES and
            artifact.get("digest") == "sha256:" + ARTIFACT_SHA256 and
            artifact.get("expired") is False, "Original artifact identity/digest/expiry mismatch")
    owner = artifact.get("workflow_run", {})
    require(owner.get("id") == NATIVE_RUN and owner.get("head_sha") == NATIVE_HEAD and
            owner.get("head_branch") == BRANCH and
            owner.get("repository_id") == run["repository"]["id"] and
            owner.get("head_repository_id") == run["head_repository"]["id"],
            "Original artifact owner mismatch")
    return run, job, artifact

def original_record_presence():
    paths = sorted(ZIP_MEMBERS)
    families = {
        "consumption_markers": r"originals/source_\d+/SOURCE_CONSUMED\.json",
        "receipts": r"originals/source_\d+/RECEIPT\.json",
        "explicit_uninvoked_records": r"originals/source_\d+/UNINVOKED\.json",
        "installed_supplier_records": r"originals/source_\d+/INSTALLED_SUPPLIER\.json",
        "source_stdout": r"originals/source_\d+/STDOUT\.txt",
        "source_stderr": r"originals/source_\d+/STDERR\.txt",
    }
    selected = {key: [path for path in paths if re.fullmatch(pattern, path)]
                for key, pattern in families.items()}
    failures = [path for path in paths
                if PurePosixPath(path).name.upper().endswith("FAILURE.JSON")]
    batches = [path for path in paths
               if PurePosixPath(path).name == "BATCH_RECEIPT.json"]
    return {"schema": "P196_NATIVE56_ORIGINAL_RECORD_PRESENCE_V1",
            "basis": "Exact original ZIP member names only",
            "native_run": NATIVE_RUN, "original_file_count": len(paths),
            "counts": {key: len(value) for key, value in selected.items()},
            "paths": selected, "failure_paths": failures, "batch_paths": batches,
            "source_dispositions": "NOT_ASSESSED",
            "missing_records_are_not_zero_execution_evidence": True,
            "original_batch_synthesized": False,
            "compiler_or_provider_invocations_by_recovery": 0}


def cloud_lines(path, data, extra=None):
    compressed = zlib.compress(data, 9)
    encoded = base64.b64encode(compressed).decode("ascii")
    parts = [encoded[i:i+12000] for i in range(0, len(encoded), 12000)]
    header = {"path": path, **byte_pin(data), "zlib_bytes": len(compressed),
              "zlib_sha256": sha256(compressed), "parts": len(parts)}
    if extra is not None:
        header["range_source"] = extra
    lines = ["P196_CLOUD_FILE " + json.dumps(header, sort_keys=True)]
    lines.extend("P196_CLOUD_CHUNK " + json.dumps(
        {"path": path, "index": i, "data": value}, sort_keys=True)
        for i, value in enumerate(parts))
    return lines

def emit_selected(selector, index):
    records = {row["path"]: row for row in index["files"]}
    index_path = BUNDLE / "FILE_INDEX.json"
    records["FILE_INDEX.json"] = file_record(index_path)
    jobs = []
    deferred = []
    if selector["kind"] == "metadata_receipts":
        failure_paths = sorted(path for path in records
            if path.startswith("originals/") and
            PurePosixPath(path).name.upper().endswith("FAILURE.JSON"))
        first = ["FILE_INDEX.json"] + failure_paths + [
                 "ORIGINAL_RECORD_PRESENCE.json", "originals/BATCH_RECEIPT.json",
                 "metadata/native_run.json", "metadata/native_job.json",
                 "metadata/native_job_normalized.json", "metadata/original_artifact.json",
                 "metadata/recovery_activation.json", "EVIDENCE_EXPORT.json",
                 "originals/AUTHORIZATION.json", "originals/RUNTIME.json",
                 "originals/OFFICIAL_SDK_IMPORTS.json"]
        source_meta = sorted(path for path in records if
            re.fullmatch(r"originals/source_\d+/(SOURCE_CONSUMED|RECEIPT|UNINVOKED|INSTALLED_SUPPLIER)\.json",
                         path))
        streams = sorted(path for path in records if
            re.fullmatch(r"originals/source_\d+/(STDOUT|STDERR)\.txt", path))
        last = ["originals/RESTORE_MANIFEST.json", "originals/RESTORE_RECEIPT.json",
                "originals/CUMULATIVE_CONSUMPTION.json"]
        seen = set()
        for path in first + source_meta + last + streams:
            if path in records and path not in seen:
                seen.add(path)
                jobs.append((path, (BUNDLE / path).read_bytes(), None))
    else:
        seen = set()
        for number, item in enumerate(selector["files"]):
            require(isinstance(item, dict) and
                    set(item) == {"path", "expected_source", "offset", "length"},
                    "Exact subsequent range-selector fields")
            path = item["path"]
            require(isinstance(path, str) and path in records,
                    "Requested evidence file must occur in the exact captured index")
            record = records[path]
            require(all(item["expected_source"].get(key) == record[key]
                        for key in ("bytes", "sha256", "git_blob")),
                    "Requested file is bound to its original whole-file identity")
            offset, length = item["offset"], item["length"]
            require(type(offset) is int and type(length) is int and
                    0 <= offset <= record["bytes"] and
                    0 <= length <= MAX_SELECTED_RAW_BYTES and
                    offset + length <= record["bytes"] and
                    (length > 0 or record["bytes"] == offset == 0),
                    "Bounded exact file range")
            identity = (path, offset, length)
            require(identity not in seen, "Duplicate requested range")
            seen.add(identity)
            with (BUNDLE / path).open("rb") as incoming:
                incoming.seek(offset)
                data = incoming.read(length)
            require(len(data) == length, "Complete requested byte range")
            if offset == 0 and length == record["bytes"]:
                emitted_path, extra = path, None
            else:
                emitted_path = "selected_chunks/chunk_%02d.bin" % number
                extra = {"path": path, "whole_source": {
                    key: record[key] for key in ("bytes", "sha256", "git_blob")},
                    "offset": offset, "length": length}
            jobs.append((emitted_path, data, extra))
    selected = []
    payloads = []
    used = 0
    budget = MAX_LOG_BYTES - 160000
    for path, data, extra in jobs:
        lines = cloud_lines(path, data, extra)
        size = sum(len(line.encode("utf-8")) + 1 for line in lines)
        if used + size > budget:
            if selector["kind"] == "paths":
                raise EvidenceError("Requested ranges exceed the fixed log budget; use a smaller explicit selector")
            deferred.append({"path": path, "source": byte_pin(data), "encoded_log_bytes": size})
            continue
        selected.append({"path": path, "payload": byte_pin(data), "range_source": extra,
                         "encoded_log_bytes": size})
        payloads.append(lines)
        used += size
    require(bool(selected), "Recovery selector must emit at least one exact file or range")
    if selector["kind"] == "metadata_receipts":
        require(selected[0]["path"] == "FILE_INDEX.json",
                "Metadata-first recovery must begin with its complete file index")
    selection = {"schema": "P196_NATIVE56_READONLY_LOG_SELECTION_V1",
        "selector": selector, "emitted": selected, "deferred": deferred,
        "encoded_file_log_bytes": used, "script_log_byte_limit": MAX_LOG_BYTES,
        "original_files_modified": False, "compiler_invocations": 0,
        "all_original_bytes_preserved_in_uploaded_bundle": True}
    dump(OUT / "LOG_SELECTION.json", selection)
    for lines in payloads:
        for line in lines:
            print(line, flush=True)
    return selection


def publication_policy():
    return {"mode": "IMMUTABLE_GIT_BLOBS_ONLY",
            "endpoint": "/repos/" + REPO + "/git/blobs",
            "max_blob_posts": MAX_BLOB_POSTS,
            "max_blob_bytes": MAX_BLOB_BYTES,
            "max_published_raw_bytes": MAX_PUBLISHED_RAW_BYTES,
            "minimum_post_interval_seconds": BLOB_POST_MIN_INTERVAL_SECONDS,
            "git_ref_updates": False, "issue_or_comment_writes": False,
            "source_or_provider_execution": False, "automatic_retry": False}

class RejectPostRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, newurl):
        return None

BLOB_OPENER = urllib.request.build_opener(RejectPostRedirect())

def publication_progress():
    dump(OUT / "BLOB_PUBLICATION_PROGRESS.json",
         {"schema": "P196_NATIVE56_IMMUTABLE_BLOB_PROGRESS_V1",
          "native_run": NATIVE_RUN, "policy": publication_policy(),
          "attempts": BLOB_ATTEMPTS, "confirmed": list(PUBLISHED_BLOBS.values()),
          "confirmed_raw_bytes": PUBLISHED_RAW_BYTES,
          "git_ref_updates": 0, "source_or_provider_invocations": 0})

def post_verified_blob(data, label):
    global PUBLISHED_RAW_BYTES, LAST_BLOB_POST
    pin = byte_pin(data)
    key = pin["git_blob"]
    if key in PUBLISHED_BLOBS:
        require(PUBLISHED_BLOBS[key]["pin"] == pin, "Duplicate content identity mismatch")
        return pin
    require(len(data) <= MAX_BLOB_BYTES, "Immutable blob exceeds fixed byte limit")
    require(len(BLOB_ATTEMPTS) < MAX_BLOB_POSTS,
            "Immutable blob publication count exceeds fixed bound")
    require(PUBLISHED_RAW_BYTES + len(data) <= MAX_PUBLISHED_RAW_BYTES,
            "Immutable blob publication bytes exceed fixed bound")
    endpoint = "/repos/" + REPO + "/git/blobs"
    require(endpoint == "/repos/taco-jpg/p196-algorithm/git/blobs",
            "Only the exact authorized immutable Git blob endpoint is writable")
    wait = BLOB_POST_MIN_INTERVAL_SECONDS - (time.monotonic() - LAST_BLOB_POST)
    if wait > 0:
        time.sleep(wait)
    attempt = {"path_label": label, "expected": pin, "endpoint": endpoint,
               "method": "POST", "state": "SUBMITTED_RESPONSE_NOT_YET_VERIFIED"}
    BLOB_ATTEMPTS.append(attempt)
    publication_progress()
    payload = json.dumps({"content": base64.b64encode(data).decode("ascii"),
                          "encoding": "base64"}, separators=(",", ":")).encode("utf-8")
    request = urllib.request.Request(API + endpoint, data=payload, method="POST", headers={
        "Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json",
        "Content-Type": "application/json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "p196-immutable-evidence-publisher",
    })
    LAST_BLOB_POST = time.monotonic()
    started = time.monotonic()
    try:
        with BLOB_OPENER.open(request, timeout=60) as response:
            require(response.status == 201, "Unexpected immutable blob response status")
            body = response.read(65537)
            require(len(body) <= 65536, "Immutable blob response exceeds fixed bound")
            result = json.loads(body)
            require(isinstance(result, dict) and result.get("sha") == key and
                    result.get("url") == API + endpoint + "/" + key,
                    "Immutable Git blob response identity mismatch")
            EVENTS.append({"endpoint": endpoint, "method": "POST", "status": response.status,
                           "expected_git_blob": key, "bytes": len(data),
                           "headers": safe_headers(response.headers),
                           "elapsed_seconds": time.monotonic() - started})
    except urllib.error.HTTPError as error:
        EVENTS.append({"endpoint": endpoint, "method": "POST", "status": error.code,
                       "expected_git_blob": key, "headers": safe_headers(error.headers)})
        attempt["state"] = "HTTP_FAILURE_NO_RETRY"
        publication_progress()
        raise EvidenceError("Immutable Git blob HTTP failure (status " + str(error.code) + ")") from None
    except urllib.error.URLError:
        attempt["state"] = "TRANSPORT_FAILURE_OUTCOME_UNCONFIRMED_NO_RETRY"
        publication_progress()
        raise EvidenceError("Immutable Git blob transport failed; no retry was performed") from None
    attempt["state"] = "CONFIRMED_EXACT_GIT_IDENTITY"
    PUBLISHED_RAW_BYTES += len(data)
    PUBLISHED_BLOBS[key] = {"pin": pin, "first_path_label": label,
                            "verified_returned_git_identity": True}
    publication_progress()
    print("P196_IMMUTABLE_BLOB " + json.dumps(
        {"ordinal": len(PUBLISHED_BLOBS), "pin": pin}, sort_keys=True), flush=True)
    return pin

def publish_evidence(index):
    records = {row["path"]: row for row in index["files"]}
    records["FILE_INDEX.json"] = file_record(BUNDLE / "FILE_INDEX.json")
    chosen = []
    deferred = []
    for path in sorted(records):
        parts = PurePosixPath(path).parts
        source_member = (len(parts) >= 3 and parts[0] == "originals"
                         and re.fullmatch(r"source_\d+", parts[1]) is not None)
        if source_member:
            require(0 <= int(parts[1][7:]) < 66,
                    "Original source directory outside the frozen66-subject cohort")
        failure_member = (path.startswith("originals/") and
                          PurePosixPath(path).name.upper().endswith("FAILURE.JSON"))
        legacy_provider_copy = (len(parts) == 2 and parts[0] == "originals" and
                                re.fullmatch(r"P196__W20ScalarT240__[A-Za-z0-9_]+\.original\.json",
                                             parts[1]) is not None)
        essential = (not path.startswith("originals/") or
                     (len(parts) == 2 and not legacy_provider_copy)
                     or source_member or failure_member)
        (chosen if essential else deferred).append(records[path])
    require(any(row["path"] == "original_artifact.zip" for row in chosen) and
            any(row["path"] == "FILE_INDEX.json" for row in chosen),
            "Whole original ZIP and complete index must be published")
    unique = {}
    for row in chosen:
        pin = {key: row[key] for key in ("bytes", "sha256", "git_blob")}
        if pin["git_blob"] in unique:
            require(unique[pin["git_blob"]] == pin, "Repeated source content pin mismatch")
        unique[pin["git_blob"]] = pin
    require(len(unique) + 1 <= MAX_BLOB_POSTS and
            all(pin["bytes"] <= MAX_BLOB_BYTES for pin in unique.values()) and
            sum(pin["bytes"] for pin in unique.values()) + 4 * 1024 * 1024
                <= MAX_PUBLISHED_RAW_BYTES,
            "Complete publication plan exceeds fixed bounds")
    chosen.sort(key=lambda row: (0 if row["path"] == "original_artifact.zip" else
                                1 if row["path"] == "FILE_INDEX.json" else 2, row["path"]))
    published = []
    for row in chosen:
        data = (BUNDLE / row["path"]).read_bytes()
        check_pin(data, row, "Indexed immutable evidence " + row["path"])
        pin = post_verified_blob(data, row["path"])
        published.append({**row, "published_git_blob": pin["git_blob"]})
    report = {"schema": "P196_NATIVE56_IMMUTABLE_EVIDENCE_PUBLICATION_V1",
              "status": "EXACT_BYTES_PUBLISHED_NO_SOURCE_ADOPTION",
              "repository": REPO, "evidence_root": CHECKPOINT,
              "native_run": NATIVE_RUN, "native_job": NATIVE_JOB, "native_head": NATIVE_HEAD,
              "artifact_id": ARTIFACT_ID, "policy": publication_policy(),
              "whole_original_zip": {key: records["original_artifact.zip"][key]
                                    for key in ("bytes", "sha256", "git_blob")},
              "complete_file_index": {key: records["FILE_INDEX.json"][key]
                                     for key in ("bytes", "sha256", "git_blob")},
              "published_files": published, "published_file_count": len(published),
              "zip_only_files": deferred, "zip_only_file_count": len(deferred),
              "all_original_bytes_preserved_in_published_zip": True,
              "confirmed_blob_posts_before_this_manifest": len(PUBLISHED_BLOBS),
              "source_dispositions": "NOT_ASSESSED", "original_batch_synthesized": False,
              "git_ref_updates": 0, "issue_or_comment_writes": 0,
              "compiler_or_provider_invocations": 0, "automatic_retry": False}
    raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode("utf-8")
    require(len(raw) <= 4 * 1024 * 1024, "Publication manifest exceeds reserved bound")
    (OUT / "IMMUTABLE_PUBLICATION.json").write_bytes(raw)
    manifest_pin = post_verified_blob(raw, "IMMUTABLE_PUBLICATION.json")
    return {"manifest": manifest_pin, "confirmed_blob_posts": len(PUBLISHED_BLOBS),
            "attempted_blob_posts": len(BLOB_ATTEMPTS),
            "published_file_count": len(published), "zip_only_file_count": len(deferred),
            "confirmed_raw_bytes": PUBLISHED_RAW_BYTES,
            "git_ref_updates": 0, "issue_or_comment_writes": 0}

def main():
    OUT.mkdir(parents=True, exist_ok=False)
    BUNDLE.mkdir()
    head, parent, selector = validate_activation()
    run, job, artifact = verify_native_metadata()
    archive = BUNDLE / "original_artifact.zip"
    downloaded = download("/repos/" + REPO + "/actions/artifacts/" +
                          str(ARTIFACT_ID) + "/zip", archive, ARTIFACT_BYTES)
    require(downloaded == {"bytes": ARTIFACT_BYTES, "sha256": ARTIFACT_SHA256},
            "Original artifact ZIP does not match its frozen whole-byte digest")
    original_count, original_bytes = extract_originals(archive)
    dump(BUNDLE / "ORIGINAL_RECORD_PRESENCE.json", original_record_presence())
    capture = {"schema": "p196.native-original-evidence-export.v1",
        "status": "EVIDENCE_ONLY_NO_MATHEMATICAL_ADOPTION",
        "repository": REPO, "branch": BRANCH, "recovery_branch": RECOVERY_BRANCH,
        "recovery_head": head, "recovery_stage_parent": parent,
        "native_run_id": NATIVE_RUN, "native_job_id": NATIVE_JOB,
        "native_head": NATIVE_HEAD, "native_attempt": NATIVE_ATTEMPT,
        "artifact_id": ARTIFACT_ID, "artifact": byte_pin(archive.read_bytes()),
        "artifact_zip_downloaded": True, "original_file_count": original_count,
        "original_uncompressed_bytes": original_bytes,
        "compiler_or_provider_invocations": 0, "source_dispositions": "NOT_ASSESSED",
        "repository_write_mode": "IMMUTABLE_GIT_BLOBS_ONLY_AFTER_VERIFICATION",
        "repository_ref_writes": 0, "native_workflow_mutations": 0,
        "automatic_retry": False, "log_selector": selector}
    dump(BUNDLE / "EVIDENCE_EXPORT.json", capture)
    rows = [file_record(path) for path in sorted(BUNDLE.rglob("*")) if path.is_file()]
    index = {"schema": "p196.evidence-file-sha-index.v1", "root": CHECKPOINT,
        "files": rows, "file_count": len(rows),
        "original_file_count": original_count, "original_uncompressed_bytes": original_bytes,
        "artifact_zip_downloaded": True, "source_dispositions": "NOT_ASSESSED"}
    dump(BUNDLE / "FILE_INDEX.json", index)
    selected = emit_selected({"kind": "metadata_receipts"}, index)
    publication = publish_evidence(index)
    summary = {"status": "EXACT_ORIGINAL_BYTES_PRESERVED",
        "native_run": NATIVE_RUN, "native_job": NATIVE_JOB, "artifact_id": ARTIFACT_ID,
        "artifact_bytes": ARTIFACT_BYTES, "artifact_sha256": ARTIFACT_SHA256,
        "file_index": file_record(BUNDLE / "FILE_INDEX.json"),
        "original_files": original_count, "original_uncompressed_bytes": original_bytes,
        "emitted_files_or_ranges": len(selected["emitted"]),
        "deferred_files": len(selected["deferred"]),
        "encoded_file_log_bytes": selected["encoded_file_log_bytes"],
        "source_dispositions": "NOT_ASSESSED", "compiler_or_provider_invocations": 0,
        "immutable_blob_publication": publication, "repository_ref_writes": 0}
    dump(OUT / "SUMMARY.json", summary)
    print("P196_EVIDENCE_SUMMARY " + json.dumps(summary, sort_keys=True), flush=True)
    return 0

if __name__ == "__main__":
    try:
        result = main()
    except Exception as error:
        OUT.mkdir(parents=True, exist_ok=True)
        failure = {"status": "RECOVERY_FAILED_CLOSED", "error_type": type(error).__name__,
            "message": str(error) if isinstance(error, EvidenceError) else
                "Evidence recovery stopped; preserve exact originals, publication progress and transport headers.",
            "transport_events_tail": EVENTS[-8:], "automatic_retry": False,
            "native_run": NATIVE_RUN, "compiler_or_provider_invocations": 0,
            "immutable_blob_attempts": len(BLOB_ATTEMPTS),
            "immutable_blob_confirmed": len(PUBLISHED_BLOBS),
            "last_blob_attempt": BLOB_ATTEMPTS[-1] if BLOB_ATTEMPTS else None,
            "repository_ref_writes": 0, "source_dispositions": "NOT_ASSESSED"}
        dump(OUT / "FAILURE.json", failure)
        print("P196_EVIDENCE_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        result = 1
    finally:
        OUT.mkdir(parents=True, exist_ok=True)
        dump(OUT / "TRANSPORT_EVENTS.json", EVENTS)
    sys.exit(result)
