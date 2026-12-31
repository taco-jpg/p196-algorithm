#!/usr/bin/env python3
"""DISABLED DATA ONLY: recover the actual continuation artifact after terminal.
No Lean, provider, executable subprocess, runtime restoration, or proof dispatch.
"""
import time
START = globals().get("P196_RECOVERY_START", time.monotonic())
import base64, hashlib, io, json, os, re, resource, signal, stat, sys, zipfile
from pathlib import PurePosixPath
import urllib.error, urllib.parse, urllib.request

REPO = "taco-jpg/p196-algorithm"
BRANCH = "ci/p196-growing-return-five-once"
WORKFLOW = ".github/workflows/p196-growing-return-recovery-continuation3.yml"
MESSAGE = "Recover P196 growing-return continuation3 artifact [data-only]"
PARAMETERS = globals().get("P196_RECOVERY_PARAMETERS")
if (os.environ.get("P196_RECOVERY_ENABLED") != "ENABLED_BY_ROOT_REVIEW"
    or not isinstance(PARAMETERS, dict)
    or PARAMETERS.get("schema") != "p196.growing-return.continuation-data-recovery-parameters.v1"
    or PARAMETERS.get("status") != "BOUND_ACTUAL_TERMINAL_CONTINUATION_ARTIFACT"):
    raise SystemExit("DISABLED_NO_ARTIFACT_ACQUISITION_OR_BLOB_WRITES")
ORIGINAL_RUN = PARAMETERS.get("source_run_id")
ORIGINAL_HEAD = PARAMETERS.get("source_head_sha")
ARTIFACT = PARAMETERS.get("artifact_id")
ARCHIVE_BYTES = PARAMETERS.get("artifact_bytes")
ARCHIVE_SHA256 = PARAMETERS.get("artifact_sha256")
ORIGINAL_CONCLUSION = PARAMETERS.get("source_conclusion")
ARTIFACT_NAME = PARAMETERS.get("artifact_name")
FILE_CAP, TOTAL_CAP = 33554432, 134217728
MEMBER_CAP, ARCHIVE_CAP = 256, 134217728
DIAGNOSTIC_CAP = 16777216
METADATA_BOUND = False
DEADLINE = START + 300.0
ROOT_PATH = "/repos/" + REPO
INDEX = {"schema": "p196.growing-return.continuation3.data-recovery.v1",
         "status": "RECOVERY_IN_PROGRESS", "original_run": ORIGINAL_RUN,
         "original_head": ORIGINAL_HEAD, "artifact_id": ARTIFACT,
         "archive": {"bytes": ARCHIVE_BYTES, "sha256": ARCHIVE_SHA256},
         "original_members_observed": None, "members": [], "metadata": [],
         "inherited_original_evidence_preserved": True, "parameter_record": PARAMETERS,
         "native_calls": 0, "process_dispatches": 0, "provider_operations": 0,
         "ref_or_branch_writes": 0, "write_scope": "POST git/blobs only; exact GET readback",
         "original_stage_status": "UNKNOWN_UNTIL_ORIGINAL_RECEIPTS_READ"}

class RecoveryStop(Exception):
    pass

def terminate(signum, frame):
    print("DATA_RECOVERY_HARD_DEADLINE; original partial blob receipts remain above.", flush=True)
    os._exit(124)

signal.signal(signal.SIGALRM, terminate)
signal.setitimer(signal.ITIMER_REAL, max(0.001, DEADLINE - time.monotonic()))
resource.setrlimit(resource.RLIMIT_AS, (536870912, 536870912))
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

def left(reserve=0.0):
    seconds = DEADLINE - time.monotonic() - reserve
    if seconds <= 0:
        raise RecoveryStop("DATA_RECOVERY_DEADLINE")
    return seconds

def ident(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def emit(label, data):
    print(label + " " + json.dumps(data, separators=(",", ":"), ensure_ascii=True), flush=True)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None
HTTP = urllib.request.build_opener(NoRedirect())

def request_json(path, method="GET", payload=None, cap=4194304):
    left(8)
    read_ok = (path.startswith(ROOT_PATH + "/actions/runs/")
               or path.startswith(ROOT_PATH + "/actions/artifacts/")
               or re.fullmatch(re.escape(ROOT_PATH) + r"/git/blobs/[0-9a-f]{40}", path))
    if not ((method == "GET" and payload is None and read_ok)
            or (method == "POST" and path == ROOT_PATH + "/git/blobs" and isinstance(payload, dict))):
        raise RecoveryStop("FORBIDDEN_API_OPERATION")
    body = None if payload is None else json.dumps(payload, separators=(",", ":")).encode()
    request = urllib.request.Request("https://api.github.com" + path, data=body, method=method,
        headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                 "Accept": "application/vnd.github+json", "Content-Type": "application/json",
                 "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "P196-continuation3-data-recovery"})
    try:
        with HTTP.open(request, timeout=min(20.0, left(8))) as response:
            raw = response.read(cap + 1)
            if len(raw) > cap:
                raise RecoveryStop("API_RESPONSE_CAP")
    except urllib.error.HTTPError as error:
        raw_error = error.read(65536)
        emit("DATA_RECOVERY_HTTP_FAILURE", {"method": method, "path": path, "status": error.code,
             "original_body_base64": base64.b64encode(raw_error).decode(), "identity": ident(raw_error)})
        raise RecoveryStop("GITHUB_HTTP_" + str(error.code)) from None
    except (urllib.error.URLError, TimeoutError):
        raise RecoveryStop("GITHUB_TRANSPORT_FAILURE") from None
    return json.loads(raw), raw

def publish(raw, name):
    pin = ident(raw)
    reply, _ = request_json(ROOT_PATH + "/git/blobs", "POST",
        {"content": base64.b64encode(raw).decode(), "encoding": "base64"})
    if reply.get("sha") != pin["git_blob"]:
        raise RecoveryStop("CREATE_IDENTITY_MISMATCH")
    emit("ORIGINAL_BLOB_CREATED_READBACK_PENDING", {"path": name, "identity": pin})
    observed, _ = request_json(ROOT_PATH + "/git/blobs/" + pin["git_blob"],
                              cap=max(65536, len(raw) * 2 + 65536))
    if observed.get("sha") != pin["git_blob"] or observed.get("encoding") != "base64":
        raise RecoveryStop("READBACK_ENVELOPE_MISMATCH")
    whole = base64.b64decode("".join(observed["content"].split()), validate=True)
    if whole != raw or ident(whole) != pin:
        raise RecoveryStop("READBACK_CONTENT_MISMATCH")
    emit("ORIGINAL_BLOB_WHOLE_READ", {"path": name, "identity": pin})
    return {"path": name, "identity": pin, "status": "CREATED_AND_WHOLE_READ"}

def checkpoint(status):
    INDEX["status"] = status
    INDEX["elapsed_seconds"] = time.monotonic() - START
    raw = (json.dumps(INDEX, indent=2, ensure_ascii=True) + "\n").encode()
    result = publish(raw, "RECOVERY_INDEX.json")
    emit("DATA_RECOVERY_INDEX", result)
    return result

def diagnostic(name, raw):
    leaf = name.rsplit("/", 1)[-1]
    if leaf not in ("driver-EXECUTION.json", "driver-PREFLIGHT.json", "DRIVER.stdout",
                    "DRIVER.stderr", "OUTER_RESULT.json", "OUTER_FAILURE.json", "RUNTIME.json") and not name.endswith(".log"):
        return
    if len(raw) > DIAGNOSTIC_CAP:
        emit("ORIGINAL_DIAGNOSTIC_GIT_BLOB_ONLY", {"path": name, "identity": ident(raw),
             "inline_status": "NOT_EMITTED_COMPLETE", "reason": "DIAGNOSTIC_CAP",
             "full_original_blob_whole_read": True})
        return
    emit("ORIGINAL_DIAGNOSTIC_BEGIN", {"path": name, "identity": ident(raw)})
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        emit("ORIGINAL_DIAGNOSTIC_BASE64", {"content": base64.b64encode(raw).decode()})
    else:
        sys.stdout.write(text)
        if not text.endswith("\n"):
            sys.stdout.write("\n")
        sys.stdout.flush()
    emit("ORIGINAL_DIAGNOSTIC_END", {"path": name, "identity": ident(raw)})

def download():
    url = "https://api.github.com" + ROOT_PATH + "/actions/artifacts/" + str(ARTIFACT) + "/zip"
    request = urllib.request.Request(url, headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                                                  "Accept": "application/vnd.github+json"})
    try:
        response = HTTP.open(request, timeout=min(20.0, left(10)))
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308):
            raise RecoveryStop("ARCHIVE_API_HTTP_" + str(error.code)) from None
        location = error.headers.get("Location", "")
        parsed = urllib.parse.urlsplit(location)
        if (parsed.scheme != "https" or parsed.username or parsed.password
            or parsed.port not in (None, 443) or not parsed.hostname
            or not parsed.hostname.endswith(".blob.core.windows.net")):
            raise RecoveryStop("UNEXPECTED_ARCHIVE_REDIRECT")
        # No Authorization header is sent to the signed storage URL.
        try:
            response = HTTP.open(urllib.request.Request(location), timeout=min(20.0, left(10)))
        except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError):
            raise RecoveryStop("ARCHIVE_STORAGE_FAILURE") from None
    except (urllib.error.URLError, TimeoutError):
        raise RecoveryStop("ARCHIVE_TRANSPORT_FAILURE") from None
    with response:
        raw = response.read(ARCHIVE_BYTES + 1)
    if len(raw) != ARCHIVE_BYTES or hashlib.sha256(raw).hexdigest() != ARCHIVE_SHA256:
        raise RecoveryStop("ARCHIVE_WHOLE_IDENTITY_MISMATCH")
    return raw

def main():
    global METADATA_BOUND
    if (PARAMETERS.get("task") != "p196-manager365-growing-return-controls-native"
        or PARAMETERS.get("original_attempt") != 1 or PARAMETERS.get("continuation_attempt") != 3
        or PARAMETERS.get("source_run_attempt") != 1
        or PARAMETERS.get("source_workflow_path") != ".github/workflows/p196-growing-return-continuation3-once.yml"
        or type(ORIGINAL_RUN) is not int or ORIGINAL_RUN <= 0 or ORIGINAL_RUN in (52888368899, 52893349926, 52897286606)
        or type(ARTIFACT) is not int or ARTIFACT <= 0
        or type(ARCHIVE_BYTES) is not int or not 0 < ARCHIVE_BYTES <= ARCHIVE_CAP
        or not isinstance(ORIGINAL_HEAD, str) or re.fullmatch(r"[0-9a-f]{40}", ORIGINAL_HEAD) is None
        or not isinstance(ARCHIVE_SHA256, str) or re.fullmatch(r"[0-9a-f]{64}", ARCHIVE_SHA256) is None
        or ORIGINAL_CONCLUSION not in ("success", "failure", "timed_out", "cancelled")
        or ARTIFACT_NAME != "p196-growing-return-continuation3-" + str(ORIGINAL_RUN) + "-1"):
        raise RecoveryStop("ACTUAL_TERMINAL_PARAMETER_BINDING_REQUIRED")
    METADATA_BOUND = True
    if (os.environ.get("GITHUB_ACTIONS") != "true" or os.environ.get("GITHUB_REPOSITORY") != REPO
        or os.environ.get("GITHUB_REF_NAME") != BRANCH or os.environ.get("GITHUB_RUN_ATTEMPT") != "1"
        or os.environ.get("GITHUB_ACTOR") != "sodium-qed"
        or os.environ.get("GITHUB_JOB") != "recover_continuation"):
        raise RecoveryStop("RECOVERY_RUN_SCOPE")
    current, current_raw = request_json(ROOT_PATH + "/actions/runs/" + os.environ["GITHUB_RUN_ID"])
    if (current.get("id") != int(os.environ["GITHUB_RUN_ID"]) or current.get("run_attempt") != 1
        or current.get("event") != "push" or current.get("status") != "in_progress"
        or current.get("head_sha") != os.environ.get("GITHUB_SHA")
        or current.get("head_branch") != BRANCH
        or current.get("path", "").split("@")[0] != WORKFLOW
        or current.get("actor", {}).get("login") != "sodium-qed"
        or current.get("actor", {}).get("id") != 128518157
        or current.get("head_commit", {}).get("message") != MESSAGE):
        raise RecoveryStop("RECOVERY_ACTUAL_RUN_MISMATCH")
    original, original_raw = request_json(ROOT_PATH + "/actions/runs/" + str(ORIGINAL_RUN))
    if (original.get("id") != ORIGINAL_RUN or original.get("head_sha") != ORIGINAL_HEAD
        or original.get("run_attempt") != 1 or original.get("status") != "completed"
        or original.get("conclusion") != ORIGINAL_CONCLUSION
        or original.get("head_branch") != BRANCH
        or original.get("path", "").split("@")[0] != PARAMETERS["source_workflow_path"]
        or original.get("actor", {}).get("login") != "sodium-qed"
        or original.get("actor", {}).get("id") != 128518157):
        raise RecoveryStop("ORIGINAL_RUN_BINDING_MISMATCH")
    artifact, artifact_raw = request_json(ROOT_PATH + "/actions/artifacts/" + str(ARTIFACT))
    if (artifact.get("id") != ARTIFACT or artifact.get("name") != ARTIFACT_NAME
        or artifact.get("expired") is not False or artifact.get("size_in_bytes") != ARCHIVE_BYTES
        or artifact.get("digest") != "sha256:" + ARCHIVE_SHA256
        or artifact.get("workflow_run", {}).get("id") != ORIGINAL_RUN
        or artifact.get("workflow_run", {}).get("head_sha") != ORIGINAL_HEAD):
        raise RecoveryStop("ORIGINAL_ARTIFACT_BINDING_MISMATCH")
    INDEX["recovery_run"] = {"id": current["id"], "head_sha": current["head_sha"], "attempt": 1,
                             "workflow": WORKFLOW, "task": "DATA_ONLY_CONTINUATION_ARTIFACT_RECOVERY"}
    archive = download()
    INDEX["archive_whole_verified"] = True
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        all_entries = z.infolist()
        entries = all_entries
        observed_count = len(entries)
        if not 0 < observed_count <= MEMBER_CAP:
            raise RecoveryStop("OBSERVED_ZIP_MEMBER_COUNT_LIMIT")
        INDEX["original_members_observed"] = observed_count
        INDEX["original_regular_files_observed"] = sum(not x.is_dir() for x in entries)
        INDEX["original_directories_observed"] = sum(x.is_dir() for x in entries)
        names = [x.filename for x in entries]
        if len(set(names)) != observed_count:
            raise RecoveryStop("DUPLICATE_MEMBER_PATH")
        total = 0
        for info in entries:
            path = PurePosixPath(info.filename)
            mode = stat.S_IFMT(info.external_attr >> 16)
            if (path.is_absolute() or ".." in path.parts or "\\" in info.filename or "\0" in info.filename
                or len(info.filename.encode("utf-8")) > 512
                or mode not in ((0, stat.S_IFDIR) if info.is_dir() else (0, stat.S_IFREG))
                or (info.is_dir() and info.file_size != 0)
                or info.flag_bits & 1 or info.compress_type not in (0, 8)
                or info.file_size > FILE_CAP):
                raise RecoveryStop("MEMBER_PATH_TYPE_OR_SIZE_LIMIT")
            total += info.file_size
        if total > TOTAL_CAP:
            raise RecoveryStop("TOTAL_UNCOMPRESSED_LIMIT")
        INDEX["original_archive_order"] = names
        INDEX["original_zip_entry_metadata"] = [
            {"path": x.filename, "directory": x.is_dir(), "bytes": x.file_size,
             "compressed_bytes": x.compress_size, "crc32": format(x.CRC, "08x"),
             "compression": x.compress_type, "external_attr": x.external_attr,
             "flags": x.flag_bits, "date_time": list(x.date_time)} for x in entries]
        INDEX["original_uncompressed_bytes"] = total
        priorities = {"driver-EXECUTION.json": 0, "OUTER_RESULT.json": 1, "OUTER_FAILURE.json": 1,
                      "DRIVER.stderr": 2, "DRIVER.stdout": 3, "driver-PREFLIGHT.json": 5, "RUNTIME.json": 5}
        def priority(info):
            name = info.filename
            base = priorities.get(name.rsplit("/", 1)[-1],
                                  4 if name.endswith(".log") else 6 if name.endswith(".json") else 7)
            return (base + (20 if ("/original/" in name or "/consumed-continuation1/" in name or "/consumed-continuation2/" in name) else 0), names.index(name))
        ordered = sorted(entries, key=priority)
        for info in ordered:
            left(15)
            with z.open(info) as stream:
                raw = stream.read(info.file_size + 1)
            if len(raw) != info.file_size:
                raise RecoveryStop("ORIGINAL_MEMBER_LENGTH")
            row = publish(raw, info.filename)
            row["zip_crc32"] = format(info.CRC, "08x")
            row["member_kind"] = "DIRECTORY_EMPTY_BYTES" if info.is_dir() else "REGULAR_FILE"
            INDEX["members"].append(row)
            diagnostic(info.filename, raw)
            if len(INDEX["members"]) % 8 == 0:
                checkpoint("PARTIAL_ORIGINALS_PRESERVED")
    for name, raw in (("ORIGINAL_RUN_API.json", original_raw), ("ORIGINAL_ARTIFACT_API.json", artifact_raw),
                      ("RECOVERY_RUN_API.json", current_raw)):
        INDEX["metadata"].append(publish(raw, name))
    if len(INDEX["members"]) != INDEX["original_members_observed"]:
        raise RecoveryStop("RECOVERY_INCOMPLETE")
    result = checkpoint("ALL_ORIGINAL_CONTINUATION_MEMBERS_CREATED_AND_WHOLE_READ_DATA_ONLY")
    emit("DATA_RECOVERY_COMPLETE", {"index": result["identity"], "members": INDEX["original_members_observed"],
                                    "elapsed_seconds": time.monotonic() - START, "native_calls": 0,
                                    "stage_interpretation": "Read preserved original receipts; no native result is inferred here."})

try:
    main()
except BaseException as error:
    code = str(error) if isinstance(error, RecoveryStop) else "UNEXPECTED_" + type(error).__name__
    emit("DATA_RECOVERY_FAILED", {"code": code, "members_preserved": len(INDEX["members"]),
                                  "elapsed_seconds": time.monotonic() - START, "native_calls": 0})
    INDEX["failure"] = {"code": code, "type": type(error).__name__}
    if METADATA_BOUND and DEADLINE - time.monotonic() > 12:
        try:
            checkpoint("DATA_RECOVERY_FAILED_PARTIAL_ORIGINALS_RETAINED")
        except BaseException:
            pass
    sys.exit(1)
