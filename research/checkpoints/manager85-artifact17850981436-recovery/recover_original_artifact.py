#!/usr/bin/env python3
"""Finite original-artifact recovery wrapper. No Lean, checker, runtime, or native work."""
import argparse
import ast
import base64
import hashlib
import json
import os
import pathlib
import re
import resource
import secrets
import signal
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

PINS = json.loads(r"""{
  "artifact": {
    "id": 17850981436,
    "name": "manager85-hosted-uniform-51790601250-1",
    "bytes": 31495918,
    "sha256": "5a3e32ccbaa60579c4390680c6a1af51566cfd399f21835b5cc601cce4f00250"
  },
  "original": {
    "run_id": 51790601250,
    "run_attempt": 1,
    "job_id": 160110823383,
    "source_commit": "7aa894a641fbeb5dceacbc6206b1fbe051ed9c0c",
    "attempt_id": "uniformv2_gh51790601250_a1_1b47cd83"
  },
  "sources": [
    {
      "path": "extract_uniform_grant_diagnostic.py",
      "git_blob": "84ed8b939adcfdabf6e6a11ed5c69c7b998da5d5",
      "bytes": 15367,
      "sha256": "b0532268a7469c2a3fda2f25d8c30cbe1d1d6d9d53dd584d8ae0afd2ea6e06ca"
    },
    {
      "path": "extractor-config.json",
      "git_blob": "c6fa50518fdeffe26f339227cbe2e28f41155390",
      "bytes": 5927,
      "sha256": "e7071f67054a89d65006ec388ab1d7f80f70233d5bda8796def8b97803f1d64c"
    }
  ],
  "extractor_success_status": "COMPLETE_ORIGINAL_GRANT_DIAGNOSTIC_NOT_ACCEPTANCE",
  "export_plan_schema": "manager181-uniform-grant-diagnostic-export-plan-v1"
}""")
REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "research/manager85-isolated-data-recovery"
WORKFLOW_PATH = ".github/workflows/manager85-isolated-data-recovery.yml"
HELPER_PATH = "research/checkpoints/manager85-artifact17850981436-recovery/recover_original_artifact.py"
API_ROOT = "https://api.github.com/repos/" + REPOSITORY
CHUNK = 1024 * 1024
JSON_LIMIT = 8 * CHUNK
EXPORT_FILE_LIMIT = 8 * CHUNK
EXPORT_TOTAL_LIMIT = 32 * CHUNK
EXPORT_ROW_LIMIT = 512
ACQUISITION_SECONDS = 600
EXTRACTION_SECONDS = 180
EXTRACTION_CLEANUP_SECONDS = 5
EXTRACTION_LOG_LIMIT = 4 * CHUNK
ROOT_PREFIX = "manager85-artifact17850981436-"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode("utf-8")

def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def decode_json(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicates)

def safe_error(error):
    value = {"error_type": type(error).__name__}
    if isinstance(error, urllib.error.HTTPError):
        value["http_status"] = int(error.code)
    elif isinstance(error, (ValueError, TimeoutError)):
        value["message"] = str(error)[:2048]
    else:
        value["message"] = "Operation failed; signed URLs, credentials and environment values are not logged"
    return value

def clean_relative(name):
    need(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
         "Invalid relative evidence path")
    parts = name.split("/")
    need(all(part not in ("", ".", "..") for part in parts)
         and not pathlib.PurePosixPath(name).is_absolute(), "Escaping relative evidence path")
    return pathlib.Path(*parts)

def safe_absolute(path):
    path = pathlib.Path(path)
    need(path.is_absolute() and ".." not in path.parts and str(path) == str(path.resolve(strict=False)),
         "Nonabsolute, escaping, or symlink-containing path")
    return path

def regular_open(path):
    fd = os.open(str(path), os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC | os.O_NONBLOCK)
    info = os.fstat(fd)
    if not stat.S_ISREG(info.st_mode):
        os.close(fd)
        raise ValueError("Expected a regular file")
    return os.fdopen(fd, "rb"), info

def read_body(path, limit):
    path = safe_absolute(path)
    stream, info = regular_open(path)
    with stream:
        need(info.st_size <= limit, "Complete body exceeds fixed read bound")
        raw = stream.read(limit + 1)
        need(len(raw) == info.st_size and len(raw) <= limit, "Body changed or exceeded read bound")
    return raw

def identity(path, limit):
    path = safe_absolute(path)
    stream, info = regular_open(path)
    h = hashlib.sha256()
    count = 0
    with stream:
        need(info.st_size <= limit, "File exceeds fixed identity bound")
        while True:
            block = stream.read(CHUNK)
            if not block:
                break
            count += len(block)
            need(count <= limit, "File grew beyond identity bound")
            h.update(block)
    need(count == info.st_size, "File changed during identity read")
    return {"bytes": count, "sha256": h.hexdigest()}

def write_new(path, raw):
    path = safe_absolute(path)
    with open(path, "xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())

def write_json(path, value):
    write_new(path, encoded(value))

def actual_run():
    rid = os.environ["GITHUB_RUN_ID"]
    attempt = os.environ["GITHUB_RUN_ATTEMPT"]
    head = os.environ["GITHUB_SHA"]
    need(re.fullmatch(r"[1-9][0-9]*", rid) and re.fullmatch(r"[1-9][0-9]*", attempt)
         and re.fullmatch(r"[0-9a-f]{40}", head), "Invalid actual recovery run identity")
    need(os.environ["GITHUB_REPOSITORY"] == REPOSITORY
         and os.environ["GITHUB_REF_NAME"] == BRANCH
         and os.environ.get("GITHUB_EVENT_NAME") == "push", "Wrong recovery source route")
    return {"repository": REPOSITORY, "branch": BRANCH, "run_id": int(rid),
            "run_attempt": int(attempt), "source_commit": head, "event": "push"}

def owned_root(args, create):
    run = actual_run()
    temp = safe_absolute(os.environ["RUNNER_TEMP"])
    expected = temp / (ROOT_PREFIX + str(run["run_id"]) + "-" + str(run["run_attempt"]))
    root = safe_absolute(args.work_root)
    need(root == expected, "Recovery root differs from exact per-run destination")
    if create:
        root.mkdir(mode=0o700)
        for name in ("output", "output/evidence", "output/source", "sources"):
            (root / name).mkdir(mode=0o700)
    else:
        need(root.is_dir() and not root.is_symlink(), "Recovery root is not the owned directory")
    info = os.stat(root, follow_symlinks=False)
    need(stat.S_ISDIR(info.st_mode) and info.st_uid == os.getuid()
         and stat.S_IMODE(info.st_mode) == 0o700, "Wrong recovery-root ownership or mode")
    return root, run

def verify_self(args):
    need(re.fullmatch(r"[0-9a-f]{64}", args.expected_self) is not None, "Invalid self pin")
    raw = read_body(pathlib.Path(__file__).absolute(), 256 * 1024)
    need(digest(raw) == args.expected_self, "Recovery helper bytes differ from workflow pin")
    return raw

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, newurl):
        return None

def opener():
    return urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())

def api_request(path, token):
    need(path.startswith("/") and "?" not in path and "#" not in path
         and ".." not in path, "Unexpected API path")
    url = API_ROOT + path
    return url, urllib.request.Request(url, headers={
        "Accept": "application/vnd.github+json",
        "Accept-Encoding": "identity",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "manager85-finite-artifact17850981436-recovery",
        "Authorization": "Bearer " + token}, method="GET")

def api_body(path, token, destination, bound, requests):
    url, request = api_request(path, token)
    row = {"url": url, "method": "GET", "status": "REQUESTED"}
    requests.append(row)
    with opener().open(request, timeout=45) as response:
        need(response.status == 200 and response.geturl() == url,
             "Unexpected immutable API response")
        raw = response.read(bound + 1)
        need(len(raw) <= bound, "API body exceeds fixed bound")
    write_new(destination, raw)
    row.update(status="COMPLETE_BODY_RETAINED", bytes=len(raw), sha256=digest(raw),
               evidence_path=str(destination))
    return decode_json(raw)

def acquire_source(pin, token, root, receipt):
    name = pin["path"]
    need(name in ("extract_uniform_grant_diagnostic.py", "extractor-config.json"), "Unexpected source role")
    body = api_body("/git/blobs/" + pin["git_blob"], token,
                    root / "output/evidence" / (name + ".api.json"),
                    pin["bytes"] * 3 + 16384, receipt["requests"])
    need(body["sha"] == pin["git_blob"] and body["size"] == pin["bytes"]
         and body["encoding"] == "base64", "Source API identity differs")
    raw = base64.b64decode(body["content"].replace("\n", "").encode("ascii"), validate=True)
    need(len(raw) == pin["bytes"] and digest(raw) == pin["sha256"]
         and hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
             == pin["git_blob"], "Source complete body identity differs")
    if name.endswith(".py"):
        ast.parse(raw.decode("utf-8"), filename=name, mode="exec")
    else:
        decode_json(raw)
    write_new(root / "sources" / name, raw)
    write_new(root / "output/source" / name, raw)
    receipt["sources"].append({"path": name, **pin, "status": "VERIFIED_COMPLETE_BYTES"})

def alarm_timeout(signum, frame):
    raise TimeoutError("Acquisition total time budget exhausted")

def acquire(args):
    raw_self = verify_self(args)
    root, run = owned_root(args, True)
    evidence = root / "output/evidence"
    receipt = {"schema": "manager85-companion-original-artifact-acquisition-v1",
               "status": "STARTED_NO_EXTRACTION", "actual_recovery_run": run,
               "original_native_attempt": PINS["original"], "pins": PINS,
               "wrapper_identity": {"bytes": len(raw_self), "sha256": digest(raw_self)},
               "requests": [], "sources": [], "native_calls": 0,
               "Lean_checker_invocations": 0, "new_proof_acceptance": False,
               "started_at_unix": time.time()}
    write_json(evidence / "acquisition-started.json", receipt)
    write_new(root / "output/source/recover_original_artifact.py", raw_self)
    workflow = safe_absolute(os.environ["GITHUB_WORKSPACE"]) / WORKFLOW_PATH
    workflow_raw = read_body(workflow, 256 * 1024)
    write_new(root / "output/source/workflow.yml", workflow_raw)
    receipt["workflow_identity"] = {"bytes": len(workflow_raw), "sha256": digest(workflow_raw)}
    old_handler = signal.getsignal(signal.SIGALRM)
    need(signal.getitimer(signal.ITIMER_REAL) == (0.0, 0.0), "Unexpected active acquisition timer")
    signal.signal(signal.SIGALRM, alarm_timeout)
    signal.setitimer(signal.ITIMER_REAL, ACQUISITION_SECONDS)
    code = 1
    try:
        token = os.environ.pop("GITHUB_TOKEN")
        need(token and not os.environ.get("GH_TOKEN"), "Missing or conflicting API credential")
        artifact = api_body("/actions/artifacts/" + str(PINS["artifact"]["id"]), token,
                            evidence / "artifact-metadata.json", JSON_LIMIT, receipt["requests"])
        original = PINS["original"]
        pin = PINS["artifact"]
        need(artifact["id"] == pin["id"] and artifact["name"] == pin["name"]
             and artifact["size_in_bytes"] == pin["bytes"]
             and artifact["digest"] == "sha256:" + pin["sha256"]
             and artifact["expired"] is False
             and artifact["workflow_run"]["id"] == original["run_id"]
             and artifact["workflow_run"]["head_sha"] == original["source_commit"],
             "Original artifact metadata differs from fixed actual identity")
        attempt = api_body("/actions/runs/" + str(original["run_id"]) + "/attempts/" +
                           str(original["run_attempt"]), token, evidence / "original-attempt.json",
                           JSON_LIMIT, receipt["requests"])
        need(attempt["id"] == original["run_id"] and attempt["run_attempt"] == original["run_attempt"]
             and attempt["head_sha"] == original["source_commit"] and attempt["status"] == "completed",
             "Original attempt identity is wrong or not terminal")
        jobs = api_body("/actions/runs/" + str(original["run_id"]) + "/attempts/" +
                        str(original["run_attempt"]) + "/jobs", token, evidence / "original-jobs.json",
                        JSON_LIMIT, receipt["requests"])
        need(jobs["total_count"] == len(jobs["jobs"]) and len(jobs["jobs"]) < 30,
             "Original jobs page is incomplete")
        matches = [j for j in jobs["jobs"] if j["id"] == original["job_id"]]
        need(len(matches) == 1 and matches[0]["run_id"] == original["run_id"]
             and matches[0]["head_sha"] == original["source_commit"]
             and matches[0]["status"] == "completed", "Original job identity is absent or not terminal")
        for source in PINS["sources"]:
            acquire_source(source, token, root, receipt)
        path = "/actions/artifacts/" + str(pin["id"]) + "/zip"
        url, request = api_request(path, token)
        redirect = None
        try:
            with opener().open(request, timeout=45):
                raise ValueError("Artifact endpoint did not return its documented single redirect")
        except urllib.error.HTTPError as error:
            need(error.code == 302, "Artifact archive endpoint did not return HTTP302")
            redirect = error.headers.get("Location")
        need(isinstance(redirect, str), "Artifact redirect location is missing")
        parsed = urllib.parse.urlsplit(redirect)
        host = parsed.hostname or ""
        need(parsed.scheme == "https" and parsed.port in (None, 443)
             and parsed.username is None and parsed.password is None and not parsed.fragment
             and (host.endswith(".blob.core.windows.net") or host.endswith(".actions.githubusercontent.com")
                  or host == "objects.githubusercontent.com" or host.endswith(".s3.amazonaws.com")),
             "Artifact redirect is outside the fixed HTTPS storage-host families")
        receipt["requests"].append({"url": url, "method": "GET", "http_status": 302,
                                    "redirect_host": host, "redirect_url_sha256": digest(redirect.encode()),
                                    "redirect_url_retained": False, "credential_forwarded": False})
        del token, request
        destination = root / "output/original-artifact17850981436.zip"
        temporary = root / "output/original-artifact17850981436.zip.partial"
        h = hashlib.sha256()
        count = 0
        download = urllib.request.Request(redirect, headers={
            "Accept": "application/octet-stream", "Accept-Encoding": "identity",
            "User-Agent": "manager85-finite-original-artifact-byte-copy"}, method="GET")
        with opener().open(download, timeout=45) as response, open(temporary, "xb") as target:
            need(response.status == 200 and response.geturl() == redirect, "Unexpected archive storage response")
            length = response.headers.get("Content-Length")
            need(length is None or int(length) == pin["bytes"], "Archive Content-Length differs")
            while True:
                block = response.read(CHUNK)
                if not block:
                    break
                count += len(block)
                need(count <= pin["bytes"], "Archive exceeds exact original size")
                target.write(block)
                h.update(block)
            target.flush()
            os.fsync(target.fileno())
        need(count == pin["bytes"] and h.hexdigest() == pin["sha256"], "Original ZIP identity differs")
        os.link(temporary, destination, follow_symlinks=False)
        temporary.unlink()
        receipt.update(status="PASS_EXACT_ORIGINAL_ZIP_AND_EXTRACTOR_SOURCES_NO_NATIVE",
                       archive={"path": str(destination), "bytes": count, "sha256": h.hexdigest()},
                       archive_bytes_verified=True, original_proof_acceptance_inferred=False)
        code = 0
    except BaseException as error:
        receipt.update(status="FAILED_ACQUISITION_NO_EXTRACTION_NO_NATIVE", **safe_error(error))
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old_handler)
        receipt["finished_at_unix"] = time.time()
        write_json(evidence / "acquisition-result.json", receipt)
    print(json.dumps({"status": receipt["status"], "native_calls": 0,
                      "receipt": str(evidence / "acquisition-result.json")}, sort_keys=True))
    return code

def child_limits():
    resource.setrlimit(resource.RLIMIT_CPU, (EXTRACTION_SECONDS, EXTRACTION_SECONDS))
    resource.setrlimit(resource.RLIMIT_AS, (2 * 1024 ** 3, 2 * 1024 ** 3))
    resource.setrlimit(resource.RLIMIT_FSIZE, (256 * CHUNK, 256 * CHUNK))
    resource.setrlimit(resource.RLIMIT_NOFILE, (128, 128))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    try:
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    except AttributeError:
        raise ValueError("Linux CPU affinity is required for the data child")

def extract(args):
    verify_self(args)
    need(not os.environ.get("GITHUB_TOKEN") and not os.environ.get("GH_TOKEN"),
         "Extraction must not receive API credentials")
    root, run = owned_root(args, False)
    evidence = root / "output/evidence"
    outer = {"schema": "manager85-companion-artifact-extractor-outer-v1",
             "status": "PREPARING_DATA_ONLY", "actual_recovery_run": run,
             "original_native_attempt": PINS["original"], "native_calls": 0,
             "Lean_checker_invocations": 0, "new_proof_acceptance": False,
             "started_at_unix": time.time(), "returncode": None,
             "process_group_cleanup": "NOT_STARTED", "python_data_processes": 0,
             "limits": {"wall_seconds": EXTRACTION_SECONDS, "cleanup_seconds": EXTRACTION_CLEANUP_SECONDS,
                        "address_space_bytes": 2 * 1024 ** 3, "cpu_count": 1,
                        "file_size_bytes": 256 * CHUNK, "log_bytes": EXTRACTION_LOG_LIMIT}}
    process = None
    log_path = evidence / "extractor.full.log"
    code = 1
    try:
        acquired = decode_json(read_body(evidence / "acquisition-result.json", JSON_LIMIT))
        need(acquired["status"] == "PASS_EXACT_ORIGINAL_ZIP_AND_EXTRACTOR_SOURCES_NO_NATIVE"
             and acquired["actual_recovery_run"] == run and acquired["pins"] == PINS,
             "Exact completed acquisition is missing")
        for pin in PINS["sources"]:
            actual = identity(root / "sources" / pin["path"], pin["bytes"])
            need(actual == {"bytes": pin["bytes"], "sha256": pin["sha256"]}, "Extractor source changed")
        archive = root / "output/original-artifact17850981436.zip"
        need(identity(archive, PINS["artifact"]["bytes"]) == {
            "bytes": PINS["artifact"]["bytes"], "sha256": PINS["artifact"]["sha256"]},
            "Original archive changed between steps")
        extractor = root / "sources/extract_uniform_grant_diagnostic.py"
        ast.parse(read_body(extractor, 256 * 1024).decode("utf-8"), filename=str(extractor), mode="exec")
        cfg = next(p for p in PINS["sources"] if p["path"] == "extractor-config.json")
        argv = [sys.executable, "-I", "-B", str(extractor), "--archive", str(archive),
                "--config", str(root / "sources/extractor-config.json"), "--expected-config", cfg["sha256"],
                "--destination", str(root / "output/recovered"),
                "--receipt", str(evidence / "extractor-receipt.json")]
        outer["command"] = argv
        child_env = {"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
                     "PYTHONUNBUFFERED": "1", "PYTHONDONTWRITEBYTECODE": "1"}
        with open(log_path, "xb", buffering=0) as log:
            process = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT,
                                       cwd=str(root), env=child_env, start_new_session=True,
                                       preexec_fn=child_limits)
            outer.update(python_data_processes=1, pid=process.pid, process_group_cleanup="PENDING",
                         status="RUNNING_DATA_ONLY")
            deadline = time.monotonic() + EXTRACTION_SECONDS
            while process.poll() is None:
                if time.monotonic() >= deadline:
                    outer["timed_out"] = True
                    break
                if os.fstat(log.fileno()).st_size > EXTRACTION_LOG_LIMIT:
                    outer["log_limit_exceeded"] = True
                    break
                time.sleep(0.05)
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait(timeout=EXTRACTION_CLEANUP_SECONDS)
            outer["process_group_cleanup"] = "KILLED_AND_REAPED"
            outer["returncode"] = process.returncode
        outer["log"] = {"path": str(log_path), **identity(log_path, 256 * CHUNK)}
        need(outer["log"]["bytes"] <= EXTRACTION_LOG_LIMIT, "Complete extractor log exceeds bound")
        need(process.returncode == 0 and not outer.get("timed_out") and not outer.get("log_limit_exceeded"),
             "Exact extractor did not complete successfully")
        receipt_path = evidence / "extractor-receipt.json"
        receipt_raw = read_body(receipt_path, JSON_LIMIT)
        result = decode_json(receipt_raw)
        need(result.get("status") == PINS["extractor_success_status"], "Extractor receipt is not complete")
        expected_artifact = {**PINS["artifact"], "run_id": PINS["original"]["run_id"],
                             "run_attempt": PINS["original"]["run_attempt"],
                             "job_id": PINS["original"]["job_id"],
                             "head_sha": PINS["original"]["source_commit"]}
        expected_zip = {"bytes": PINS["artifact"]["bytes"], "sha256": PINS["artifact"]["sha256"]}
        need(result["schema"] == "manager181-uniform-grant-diagnostic-receipt-v1"
             and result["exit_code"] == 0 and result["artifact"] == expected_artifact
             and result["config_sha256"] == cfg["sha256"]
             and result["attempt_id"] == PINS["original"]["attempt_id"]
             and result["archive_before"] == result["archive_after"] == expected_zip
             and result["archive_verified"] is True and result["inventory_complete"] is True
             and result["missing_required"] == result["failed_consistency_checks"] == result["errors"] == []
             and result["native_calls"] == result["network_calls"] == result["subprocess_calls"] == 0
             and result["proof_acceptance"] is None and result["accepted_handoff_created"] is False,
             "Extractor complete receipt differs from the fixed DATA-only evidence contract")
        outer.update(status="PASS_EXACT_ORIGINAL_MEMBER_RECOVERY_NO_NATIVE",
                     extractor_receipt={"path": str(receipt_path), "bytes": len(receipt_raw),
                                        "sha256": digest(receipt_raw)})
        code = 0
    except BaseException as error:
        outer.update(status="FAILED_DATA_ONLY_EXTRACTION_NO_NATIVE", **safe_error(error))
        if process is not None and process.poll() is None:
            try:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait(timeout=EXTRACTION_CLEANUP_SECONDS)
                outer["process_group_cleanup"] = "KILLED_AND_REAPED"
                outer["returncode"] = process.returncode
            except BaseException as cleanup_error:
                outer["process_group_cleanup"] = "FAILED"
                outer["cleanup_error_type"] = type(cleanup_error).__name__
        if log_path.exists() and "log" not in outer:
            try:
                outer["log"] = {"path": str(log_path), **identity(log_path, 256 * CHUNK)}
            except BaseException as log_error:
                outer["log_identity_error_type"] = type(log_error).__name__
    finally:
        outer["finished_at_unix"] = time.time()
        write_json(evidence / "extractor-outer.json", outer)
    print(json.dumps({"status": outer["status"], "native_calls": 0,
                     "receipt": str(evidence / "extractor-outer.json")}, sort_keys=True))
    return code

def emit_frame(path, label, expected, totals):
    raw = read_body(path, EXPORT_FILE_LIMIT)
    need(expected is None or {"bytes": len(raw), "sha256": digest(raw)} == expected,
         "Export body differs from its closed original recovery inventory")
    raw.decode("utf-8")
    need(b"\0" not in raw, "NUL byte in finite text export")
    need(totals["bytes"] + len(raw) <= EXPORT_TOTAL_LIMIT, "Complete export total exceeds bound")
    row = {"label": label, "path": str(path), "bytes": len(raw), "sha256": digest(raw),
           "status": "COMPLETE_ORIGINAL_OR_DATA_EVIDENCE", "encoding": "utf-8",
           "ends_with_newline": raw.endswith(b"\n")}
    token = secrets.token_hex(24)
    need(token.encode() not in raw, "Frame command-suppression nonce collision")
    sys.stdout.write("::stop-commands::" + token + "\n")
    sys.stdout.write("BEGIN_MANAGER85_ARTIFACT_RECOVERY " + json.dumps(row, sort_keys=True) + "\n")
    sys.stdout.flush()
    sys.stdout.buffer.write(raw)
    if not raw.endswith(b"\n"):
        sys.stdout.buffer.write(b"\n")
    sys.stdout.buffer.flush()
    sys.stdout.write("END_MANAGER85_ARTIFACT_RECOVERY " + json.dumps({"label": label}, sort_keys=True) + "\n")
    sys.stdout.write("::" + token + "::\n")
    sys.stdout.flush()
    totals["bytes"] += len(raw)
    totals["rows"].append(row)

def export(args):
    verify_self(args)
    need(not os.environ.get("GITHUB_TOKEN") and not os.environ.get("GH_TOKEN"),
         "Evidence export must not receive API credentials")
    root, run = owned_root(args, False)
    output = root / "output"
    evidence = output / "evidence"
    report = {"schema": "manager85-companion-artifact-complete-text-export-v1",
              "status": "STARTED", "actual_recovery_run": run, "native_calls": 0,
              "Lean_checker_invocations": 0, "new_proof_acceptance": False,
              "rows": [], "bytes": 0, "missing": [], "errors": []}
    fixed = ["evidence/acquisition-started.json", "evidence/acquisition-result.json",
             "evidence/artifact-metadata.json", "evidence/original-attempt.json",
             "evidence/original-jobs.json", "evidence/extractor-outer.json",
             "evidence/extractor-receipt.json", "evidence/extractor.full.log",
             "recovered/export-plan.json"]
    code = 1
    try:
        for name in fixed:
            path = output / clean_relative(name)
            if not path.exists():
                report["missing"].append(name)
                print("MANAGER85_ARTIFACT_RECOVERY_BOUNDARY " +
                      json.dumps({"path": name, "status": "NOT_CREATED_OR_NOT_EXECUTED"}, sort_keys=True))
                continue
            emit_frame(path, name, None, report)
        plan_path = output / "recovered/export-plan.json"
        need(plan_path.is_file(), "Extractor export plan was not created")
        plan_raw = read_body(plan_path, JSON_LIMIT)
        plan = decode_json(plan_raw)
        receipt = decode_json(read_body(evidence / "extractor-receipt.json", JSON_LIMIT))
        need(receipt["export_plan"] == {"path": "export-plan.json", "bytes": len(plan_raw),
                                       "sha256": digest(plan_raw)},
             "Export plan differs from the actual extractor receipt")
        need(plan["schema"] == PINS["export_plan_schema"]
             and plan["files"] == receipt["written_files"]
             and plan["status"] == receipt["status"]
             and plan["native_calls"] == receipt["native_calls"] == 0
             and plan["proof_acceptance"] is None and receipt["proof_acceptance"] is None,
             "Export plan differs from the exact extractor inventory contract")
        rows = plan["files"]
        need(isinstance(rows, list) and 1 <= len(rows) <= EXPORT_ROW_LIMIT
             and plan["file_count"] == len(rows)
             and plan["total_bytes"] == sum(row["bytes"] for row in rows), "Invalid export row count or total")
        seen = set()
        for row in rows:
            need(isinstance(row, dict) and set(row) == {"path", "bytes", "sha256"}
                 and type(row["bytes"]) is int
                 and 0 <= row["bytes"] <= EXPORT_FILE_LIMIT
                 and re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) is not None,
                 "Malformed or oversized finite export row")
            relative = clean_relative(row["path"])
            need(row["path"] not in seen and row["path"] != "export-plan.json",
                 "Duplicate or self-referential export row")
            seen.add(row["path"])
            emit_frame(output / "recovered" / relative, "recovered/" + row["path"],
                       {"bytes": row["bytes"], "sha256": row["sha256"]}, report)
        outer = decode_json(read_body(evidence / "extractor-outer.json", JSON_LIMIT))
        need(outer["status"] == "PASS_EXACT_ORIGINAL_MEMBER_RECOVERY_NO_NATIVE"
             and outer["returncode"] == 0 and outer["process_group_cleanup"] == "KILLED_AND_REAPED",
             "Original-byte extraction did not complete")
        need(not report["missing"], "Required finite evidence files are missing")
        report["status"] = "PASS_COMPLETE_ORIGINAL_ARTIFACT_TEXT_EXPORT_NO_NATIVE_NO_ACCEPTANCE"
        code = 0
    except BaseException as error:
        report["status"] = "FAILED_OR_INCOMPLETE_TEXT_EXPORT_NO_NATIVE"
        report["errors"].append(safe_error(error))
    finally:
        report["finished_at_unix"] = time.time()
        write_json(evidence / "export-result.json", report)
        emit_frame(evidence / "export-result.json", "evidence/export-result.json", None,
                   {"bytes": 0, "rows": []})
    print(json.dumps({"status": report["status"], "native_calls": 0,
                      "new_proof_acceptance": False, "exported_rows": len(report["rows"]),
                      "exported_bytes": report["bytes"]}, sort_keys=True))
    return code

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("acquire", "extract", "export"))
    parser.add_argument("--work-root", required=True)
    parser.add_argument("--expected-self", required=True)
    args = parser.parse_args()
    return {"acquire": acquire, "extract": extract, "export": export}[args.mode](args)

if __name__ == "__main__":
    raise SystemExit(main())
