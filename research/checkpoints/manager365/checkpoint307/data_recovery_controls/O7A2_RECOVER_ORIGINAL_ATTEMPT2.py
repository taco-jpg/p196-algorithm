#!/usr/bin/env python3
"""DISABLED DATA ONLY: preserve the exact failed Original7 attempt2 artifact.
No Lean, provider, executable subprocess, runtime restoration, or proof dispatch.
"""
import time
START = globals().get("P196_RECOVERY_START", time.monotonic())
import base64, binascii, hashlib, io, json, os, re, resource, signal, stat, sys, zipfile
from pathlib import PurePosixPath
import urllib.error, urllib.parse, urllib.request

REPO = "taco-jpg/p196-algorithm"
BRANCH = "ci/p196-growing-return-five-once"
WORKFLOW = ".github/workflows/p196-original7-recovery-attempt2.yml"
MESSAGE = "Recover P196 original7 attempt2 artifact [data-only]"
TASK = "p196-manager365-original7-first-return-native"
CHECKER_MEMBER = "checker/.lake/build/bin/lean4checker"
RUNTIME_MEMBER = "evidence/RUNTIME.json"
PARAMETERS = globals().get("P196_RECOVERY_PARAMETERS")
if (os.environ.get("P196_RECOVERY_ENABLED") != "ENABLED_BY_ROOT_REVIEW"
    or not isinstance(PARAMETERS, dict)
    or PARAMETERS.get("schema") != "p196.original7.attempt2-data-recovery-parameters.v1"
    or PARAMETERS.get("status") != "BOUND_ACTUAL_TERMINAL_ORIGINAL7_ARTIFACT"):
    raise SystemExit("DISABLED_NO_ARTIFACT_ACQUISITION_OR_BLOB_WRITES")
ORIGINAL_RUN = PARAMETERS.get("source_run_id")
ORIGINAL_HEAD = PARAMETERS.get("source_head_sha")
ARTIFACT = PARAMETERS.get("artifact_id")
ARCHIVE_BYTES = PARAMETERS.get("artifact_bytes")
ARCHIVE_SHA256 = PARAMETERS.get("artifact_sha256")
ORIGINAL_CONCLUSION = PARAMETERS.get("source_conclusion")
ARTIFACT_NAME = PARAMETERS.get("artifact_name")
FILE_CAP, TOTAL_CAP = 33554432, 268435456
MEMBER_CAP, ARCHIVE_CAP, CHECKER_CAP = 256, 201326592, 201326592
DIAGNOSTIC_CAP = 16777216
PRIOR_DEBIT, TASK_CAP, DATA_CAP = 315.0, 600.0, 120.0
MEASURED_ORIGINAL_ELAPSED = 138.841719965
METADATA_BOUND = False
DEADLINE = START + DATA_CAP
ROOT_PATH = "/repos/" + REPO
INDEX = {"schema": "p196.original7.attempt2.data-recovery.v1",
         "status": "RECOVERY_IN_PROGRESS", "original_run": ORIGINAL_RUN,
         "original_head": ORIGINAL_HEAD, "artifact_id": ARTIFACT,
         "archive": {"bytes": ARCHIVE_BYTES, "sha256": ARCHIVE_SHA256},
         "original_members_observed": None, "members": [], "metadata": [],
         "parameter_record": PARAMETERS, "archive_only_member_paths": [CHECKER_MEMBER],
         "native_calls": 0, "process_dispatches": 0, "provider_operations": 0,
         "ref_or_branch_writes": 0, "write_scope": "POST git/blobs only; exact GET readback",
         "original_stage_status": "UNKNOWN_UNTIL_ORIGINAL_RECEIPTS_READ",
         "accounting": {"same_task": TASK, "original_attempt": 2,
             "prior_conservative_debit_seconds": PRIOR_DEBIT,
             "original_measured_elapsed_seconds": MEASURED_ORIGINAL_ELAPSED,
             "prior_debit_basis": "166 prior native1/DATA debit plus native2 API interval 148 seconds and one-second conservative margin; total 315",
             "remaining_at_data_entry_seconds": TASK_CAP - PRIOR_DEBIT,
             "task_cap_seconds": TASK_CAP, "data_cap_seconds": DATA_CAP,
             "data_start_monotonic": START,
             "terminal_observation": "Final DATA_RECOVERY_TERMINAL includes publication time"},
         "preserved_specification_review": "6878e169681923919dbba8e8f7d004e68f2c13d7"}

class RecoveryStop(Exception):
    pass

def terminate(signum, frame):
    elapsed = time.monotonic() - START
    print("DATA_RECOVERY_HARD_DEADLINE " + json.dumps({
        "same_task": TASK, "data_elapsed_seconds": elapsed,
        "prior_debit_seconds": PRIOR_DEBIT,
        "cumulative_observed_seconds": PRIOR_DEBIT + elapsed,
        "remaining_observed_seconds": TASK_CAP - PRIOR_DEBIT - elapsed,
        "task_cap_seconds": TASK_CAP, "data_cap_seconds": DATA_CAP,
        "status": "PARTIAL_CUSTODY_ONLY_NO_NATIVE_RESULT_INFERRED"}), flush=True)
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
                 "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "P196-original7-attempt2-data-recovery"})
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
    if len(raw) > FILE_CAP or name == CHECKER_MEMBER:
        raise RecoveryStop("ARCHIVE_ONLY_OR_OVERSIZE_BLOB_PUBLICATION_FORBIDDEN")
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
    if leaf not in ("EXECUTION.json", "PREFLIGHT.json", "driver-EXECUTION.json", "driver-PREFLIGHT.json",
                    "DRIVER.stdout", "DRIVER.stderr", "native-driver.stdout", "native-driver.stderr",
                    "OUTER_RESULT.json", "OUTER_FAILURE.json", "RUNTIME.json") and not name.endswith(".log"):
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


def hash_archive_only_checker(z, info, runtime):
    expected = runtime.get("checker_output", {}).get("identity")
    recorded_path = runtime.get("checker_output", {}).get("path")
    if (runtime.get("schema") != "P196_ORIGINAL7_FRESH_RUNTIME_BUILD_V1"
        or runtime.get("task") != TASK or runtime.get("attempt") != 2
        or runtime.get("checker_build_count") != 1 or runtime.get("checker_build_exit_code") != 0
        or not isinstance(recorded_path, str) or not PurePosixPath(recorded_path).is_absolute()
        or not recorded_path.endswith("/p196-original7-attempts/" + str(ORIGINAL_RUN) + "-attempt2/" + CHECKER_MEMBER)
        or not isinstance(expected, dict) or expected.get("bytes") != info.file_size
        or not isinstance(expected.get("sha256"), str)
        or re.fullmatch(r"[0-9a-f]{64}", expected["sha256"]) is None
        or not isinstance(expected.get("git_blob"), str)
        or re.fullmatch(r"[0-9a-f]{40}", expected["git_blob"]) is None):
        raise RecoveryStop("ORIGINAL_CHECKER_RUNTIME_BINDING")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
    count, crc = 0, 0
    with z.open(info) as stream:
        while True:
            left(8)
            chunk = stream.read(1048576)
            if not chunk:
                break
            count += len(chunk)
            if count > info.file_size or count > CHECKER_CAP:
                raise RecoveryStop("CHECKER_STREAM_BOUND")
            sha.update(chunk)
            git.update(chunk)
            crc = binascii.crc32(chunk, crc)
    observed = {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
    if count != info.file_size or observed != expected or (crc & 0xffffffff) != info.CRC:
        raise RecoveryStop("ORIGINAL_CHECKER_WHOLE_IDENTITY_OR_CRC")
    row = {"path": CHECKER_MEMBER, "identity": observed, "status": "ORIGINAL_ARCHIVE_ONLY",
           "member_kind": "REGULAR_FILE", "zip_crc32": format(info.CRC, "08x"),
           "full_bytes_hashed": True, "git_blob_created": False, "git_blob_readback": False,
           "reason": "Large original executable remains only in the authenticated original artifact",
           "archive_locator": {"artifact_id": ARTIFACT, "original_run": ORIGINAL_RUN,
               "archive_bytes": ARCHIVE_BYTES, "archive_sha256": ARCHIVE_SHA256,
               "member_path": CHECKER_MEMBER},
           "original_identity_supplier": {"member_path": RUNTIME_MEMBER,
               "json_pointer": "/checker_output/identity"}}
    emit("ORIGINAL_ARCHIVE_ONLY_WHOLE_HASH", row)
    return row

def main():
    global METADATA_BOUND
    if (PARAMETERS.get("task") != TASK
        or PARAMETERS.get("original_attempt") != 2 or PARAMETERS.get("recovery_attempt") != 1
        or PARAMETERS.get("source_run_attempt") != 1
        or PARAMETERS.get("source_workflow_path") != ".github/workflows/p196-original7-package-root-attempt2.yml"
        or PARAMETERS.get("source_workflow_id") != 475319468
        or PARAMETERS.get("prior_conservative_debit_seconds") != PRIOR_DEBIT
        or PARAMETERS.get("measured_original_elapsed_seconds") != MEASURED_ORIGINAL_ELAPSED
        or PARAMETERS.get("task_cap_seconds") != TASK_CAP or PARAMETERS.get("data_cap_seconds") != DATA_CAP
        or PRIOR_DEBIT + DATA_CAP > TASK_CAP
        or PARAMETERS.get("archive_only_member") != CHECKER_MEMBER
        or type(ORIGINAL_RUN) is not int or ORIGINAL_RUN != 52920935511
        or type(ARTIFACT) is not int or ARTIFACT <= 0
        or type(ARCHIVE_BYTES) is not int or not 0 < ARCHIVE_BYTES <= ARCHIVE_CAP
        or not isinstance(ORIGINAL_HEAD, str) or re.fullmatch(r"[0-9a-f]{40}", ORIGINAL_HEAD) is None
        or not isinstance(ARCHIVE_SHA256, str) or re.fullmatch(r"[0-9a-f]{64}", ARCHIVE_SHA256) is None
        or ORIGINAL_CONCLUSION not in ("success", "failure", "timed_out", "cancelled")
        or ARTIFACT_NAME != "p196-original7-" + str(ORIGINAL_RUN) + "-attempt2"):
        raise RecoveryStop("ACTUAL_TERMINAL_PARAMETER_BINDING_REQUIRED")
    if (os.environ.get("GITHUB_ACTIONS") != "true" or os.environ.get("GITHUB_REPOSITORY") != REPO
        or os.environ.get("GITHUB_REF_NAME") != BRANCH or os.environ.get("GITHUB_RUN_ATTEMPT") != "1"
        or os.environ.get("GITHUB_ACTOR") != "sodium-qed"
        or os.environ.get("GITHUB_JOB") != "recover_original7"):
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
        or original.get("workflow_id") != PARAMETERS["source_workflow_id"]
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
    METADATA_BOUND = True
    INDEX["recovery_run"] = {"id": current["id"], "head_sha": current["head_sha"], "attempt": 1,
                             "workflow": WORKFLOW, "task": TASK, "operation": "DATA_ONLY_ORIGINAL_ARTIFACT_RECOVERY"}
    for name, raw in (("ORIGINAL_RUN_API.json", original_raw), ("ORIGINAL_ARTIFACT_API.json", artifact_raw),
                      ("RECOVERY_RUN_API.json", current_raw)):
        INDEX["metadata"].append(publish(raw, name))
    archive = download()
    INDEX["archive_whole_verified"] = True
    emit("ORIGINAL_ARCHIVE_WHOLE_VERIFIED", INDEX["archive"])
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
            canonical_name = str(path) + ("/" if info.is_dir() else "")
            mode = stat.S_IFMT(info.external_attr >> 16)
            if (path.is_absolute() or ".." in path.parts or "\\" in info.filename or "\0" in info.filename
                or not path.parts or canonical_name != info.filename or ":" in path.parts[0]
                or len(info.filename.encode("utf-8")) > 512
                or mode not in ((0, stat.S_IFDIR) if info.is_dir() else (0, stat.S_IFREG))
                or (info.is_dir() and info.file_size != 0)
                or info.flag_bits & 1 or info.compress_type not in (0, 8)
                or info.file_size < 0
                or info.file_size > (CHECKER_CAP if info.filename == CHECKER_MEMBER else FILE_CAP)):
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
        critical_paths = ("evidence/OUTER_RESULT.json", "driver/EXECUTION.json",
                          "evidence/native-driver.stderr", "evidence/native-driver.stdout",
                          "evidence/OUTER_FAILURE.json", RUNTIME_MEMBER)
        preserved_paths = set()
        INDEX["critical_diagnostics"] = []
        for name in critical_paths:
            if name not in names:
                missing = {"path": name, "status": "MISSING_FROM_AUTHENTICATED_ORIGINAL_ZIP",
                           "qualification": "Archive observation only; no native gate status inferred"}
                INDEX["critical_diagnostics"].append(missing)
                emit("ORIGINAL_DIAGNOSTIC_MISSING", missing)
                continue
            info = z.getinfo(name)
            if info.is_dir():
                item = {"path": name, "status": "ORIGINAL_ENTRY_IS_DIRECTORY_NOT_A_DIAGNOSTIC_FILE"}
                INDEX["critical_diagnostics"].append(item)
                emit("ORIGINAL_DIAGNOSTIC_NOT_REGULAR_FILE", item)
                continue
            left(15)
            with z.open(info) as stream:
                raw = stream.read(info.file_size + 1)
            if len(raw) != info.file_size:
                raise RecoveryStop("ORIGINAL_DIAGNOSTIC_MEMBER_LENGTH")
            row = publish(raw, name)
            row["zip_crc32"] = format(info.CRC, "08x")
            row["member_kind"] = "REGULAR_FILE"
            INDEX["members"].append(row)
            INDEX["critical_diagnostics"].append(row)
            preserved_paths.add(name)
            diagnostic(name, raw)
        checkpoint("CRITICAL_ORIGINAL_DIAGNOSTICS_PRESERVED_BEFORE_RUNTIME_CHECKS")
        if names.count(CHECKER_MEMBER) != 1 or names.count(RUNTIME_MEMBER) != 1:
            raise RecoveryStop("ORIGINAL_CHECKER_OR_RUNTIME_MEMBER_MISSING")
        runtime_info = z.getinfo(RUNTIME_MEMBER)
        if runtime_info.is_dir() or runtime_info.file_size > 1048576:
            raise RecoveryStop("ORIGINAL_RUNTIME_RECORD_BOUND")
        with z.open(runtime_info) as stream:
            runtime_raw = stream.read(runtime_info.file_size + 1)
        if len(runtime_raw) != runtime_info.file_size:
            raise RecoveryStop("ORIGINAL_RUNTIME_RECORD_LENGTH")
        runtime = json.loads(runtime_raw)
        checker_row = hash_archive_only_checker(z, z.getinfo(CHECKER_MEMBER), runtime)
        checker_row["original_identity_supplier"]["record_identity"] = ident(runtime_raw)
        INDEX["members"].append(checker_row)
        priorities = {"EXECUTION.json": 0, "driver-EXECUTION.json": 0,
                      "OUTER_RESULT.json": 1, "OUTER_FAILURE.json": 1,
                      "DRIVER.stderr": 2, "DRIVER.stdout": 3,
                      "PREFLIGHT.json": 5, "driver-PREFLIGHT.json": 5, "RUNTIME.json": 5}
        def priority(info):
            name = info.filename
            base = priorities.get(name.rsplit("/", 1)[-1],
                                  4 if name.endswith(".log") else 6 if name.endswith(".json") else 7)
            return (base, names.index(name))
        ordered = sorted((x for x in entries if x.filename != CHECKER_MEMBER), key=priority)
        for info in ordered:
            if info.filename in preserved_paths:
                continue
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
    if len(INDEX["members"]) != INDEX["original_members_observed"]:
        raise RecoveryStop("RECOVERY_INCOMPLETE")
    archive_only = [x for x in INDEX["members"] if x["status"] == "ORIGINAL_ARCHIVE_ONLY"]
    if len(archive_only) != 1 or archive_only[0]["path"] != CHECKER_MEMBER:
        raise RecoveryStop("ARCHIVE_ONLY_CLASSIFICATION_MISMATCH")
    INDEX["members_created_and_whole_read"] = len(INDEX["members"]) - 1
    INDEX["members_original_archive_only"] = 1
    result = checkpoint("ALL_ORIGINAL_MEMBERS_ACCOUNTED_CHECKER_ARCHIVE_ONLY_OTHERS_WHOLE_READ")
    emit("DATA_RECOVERY_COMPLETE", {"index": result["identity"], "members": INDEX["original_members_observed"],
                                    "members_created_and_whole_read": len(INDEX["members"]) - 1,
                                    "members_original_archive_only": 1,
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
finally:
    elapsed = time.monotonic() - START
    emit("DATA_RECOVERY_TERMINAL", {"same_task": TASK, "original_attempt": 2, "recovery_attempt": 1,
        "data_elapsed_seconds": elapsed, "prior_conservative_debit_seconds": PRIOR_DEBIT,
        "measured_original_elapsed_seconds": MEASURED_ORIGINAL_ELAPSED,
        "cumulative_observed_seconds": PRIOR_DEBIT + elapsed,
        "remaining_observed_seconds": TASK_CAP - PRIOR_DEBIT - elapsed,
        "task_cap_seconds": TASK_CAP, "data_cap_seconds": DATA_CAP,
        "index_status": INDEX["status"], "native_calls": 0, "ref_writes": 0,
        "publication_scope": "Large checker is archive-only; other recovered blobs have whole readback"})
