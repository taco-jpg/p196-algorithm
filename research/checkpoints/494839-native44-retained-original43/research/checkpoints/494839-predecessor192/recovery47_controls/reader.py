#!/usr/bin/env python3
"""Recover only the original cancelled Native47 job log; never invoke Lean."""
import base64
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "ci/494839-native47-original-log-recovery-2"
WORKFLOW = ".github/workflows/p196_native47_original_log_recovery_2.yml"
GATE = "research/checkpoints/494839-native47-original-log-recovery-2"
ORIGINAL = {
    "run_id": 52058838562,
    "run_attempt": 1,
    "job_id": 160966882526,
    "head_sha": "a1f678718e305034d8019c1df10ead9a6974c77e",
    "branch": "ci/494839-terminal53-65-remaining47-source-verification",
    "workflow": ".github/workflows/p196_terminal53_65_remaining47_source_verification.yml"
}

LIMITS = {
    "maximum_log_bytes": 2147483648, "stream_wall_seconds": 900,
    "http_timeout_seconds": 30, "metadata_bytes": 2097152,
    "hash_wall_seconds": 60, "address_space_bytes": 2147483648,
    "fixture_wall_seconds": 120, "outer_wall_minutes": 18,
    "job_wall_minutes": 30, "chunk_bytes": 65536,
}
BINDING_FILES = {
    "terminal_metadata": "ORIGINAL_TERMINAL.json",
    "first_request_failure": "FIRST_REQUEST_FAILURE.json",
    "first_request_latch": "FIRST_REQUEST_LATCH.json",
}
HTTP_READS = []

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs)

def pin_bytes(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def verify_bytes(raw, expected):
    actual = pin_bytes(raw)
    require(all(actual[k] == expected[k] for k in ("bytes", "sha256", "git_blob")), "exact file pin")
    return actual

def atomic_json(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    temporary = path.with_name(path.name + ".new")
    with temporary.open("wb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(temporary, path)

def git_read(args, root):
    env = dict(os.environ)
    env.pop("GH_TOKEN", None)
    env.pop("GITHUB_TOKEN", None)
    process = subprocess.run(["git", *args], cwd=root, env=env, check=False,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
    require(process.returncode == 0 and len(process.stdout) <= 2097152, "bounded Git metadata read")
    return process.stdout

def validate_activation(raw, cfg, root):
    require(cfg["ready"] is True, "inert configuration")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "repository identity")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "push-only recovery")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "reserved recovery branch")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "repeated recovery run refused")
    require(os.environ.get("GITHUB_WORKFLOW_REF") ==
            REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH, "workflow identity")
    require(hashlib.sha256(raw).hexdigest() == os.environ.get("P196_INPUTS_SHA256"), "bootstrap digest")
    head = os.environ["GITHUB_SHA"]
    require(re.fullmatch("[0-9a-f]{40}", head) is not None, "activation head")
    require(git_read(["rev-parse", "HEAD"], root).decode().strip() == head, "checkout head")
    rows = git_read(["rev-list", "--parents", "-n", "1", head], root).decode().strip().split()
    require(len(rows) == 2, "activation sole parent")
    parent = rows[1]
    previous_rows = git_read(["rev-list", "--parents", "-n", "1", parent], root).decode().strip().split()
    require(len(previous_rows) == 2 and previous_rows[1] == cfg["source_stage_commit"], "source-stage parent")
    require(git_read(["rev-parse", cfg["source_stage_commit"] + "^{tree}"], root).decode().strip()
            == cfg["source_stage_tree"], "source-stage tree")
    config_path = GATE + "/gate/INPUTS.json"
    before = git_read(["show", parent + ":" + config_path], root)
    require(before.count(b'"ready": false') == 1 and
            before.replace(b'"ready": false', b'"ready": true', 1) == raw, "ready-only inverse")
    before_workflow = git_read(["show", parent + ":" + WORKFLOW], root)
    after_workflow = (root / WORKFLOW).read_bytes()
    old_digest = hashlib.sha256(before).hexdigest().encode()
    new_digest = hashlib.sha256(raw).hexdigest().encode()
    require(before_workflow.count(old_digest) == 1 and
            before_workflow.replace(old_digest, new_digest, 1) == after_workflow, "workflow digest-only inverse")
    changed = git_read(["diff", "--name-status", parent, head], root).decode().splitlines()
    require(sorted(changed) == sorted(["M\t" + config_path, "M\t" + WORKFLOW]), "exact two activation paths")
    return {"head": head, "sole_parent": parent, "source_stage": cfg["source_stage_commit"],
            "source_stage_tree": cfg["source_stage_tree"], "ready_only_inverse": True}

def validate_original(run, jobs):
    require(run["id"] == ORIGINAL["run_id"] and run["run_attempt"] == 1, "original run/attempt")
    require(run["head_sha"] == ORIGINAL["head_sha"] and run["head_branch"] == ORIGINAL["branch"],
            "original run source")
    require(run["path"] == ORIGINAL["workflow"] and run["event"] == "push", "original workflow")
    require(run["status"] == "completed" and run["conclusion"] == "cancelled", "original terminal state")
    require(jobs["total_count"] == len(jobs["jobs"]), "complete original job page")
    selected = [job for job in jobs["jobs"] if job["id"] == ORIGINAL["job_id"]]
    require(len(selected) == 1, "single exact original job")
    job = selected[0]
    require(job["run_id"] == ORIGINAL["run_id"] and job["run_attempt"] == 1, "original job run/attempt")
    require(job["head_sha"] == ORIGINAL["head_sha"], "original job head")
    require(job["status"] == "completed" and job["conclusion"] == "cancelled", "original job terminal state")
    return job

def validate_frozen(cfg, gate):
    require(cfg["schema"] == "p196-native47-original-log-recovery2-inputs-v1", "input schema")
    require(cfg["repository"] == REPOSITORY and cfg["branch"] == BRANCH and
            cfg["workflow"] == WORKFLOW, "fixed recovery route")
    require(cfg["original"] == ORIGINAL and cfg["limits"] == LIMITS, "fixed original identity and limits")
    require(cfg["original_log_acquisition_attempt"] == 2 and cfg["required_synthetic_tests"] == 12,
            "explicit second original-log acquisition")
    require(set(cfg["bindings"]) == set(BINDING_FILES), "exact three historical bindings")
    bound = {}
    for label, filename in BINDING_FILES.items():
        raw = (gate / filename).read_bytes()
        verify_bytes(raw, cfg["bindings"][label])
        bound[label] = strict_json(raw)
    terminal = bound["terminal_metadata"]
    require(terminal["schema"] == "p196-native47-corrected-terminal-metadata-v1" and
            terminal["status"] == "CANCELLED_ORIGINAL_SOURCE_OUTCOMES_NOT_YET_OBSERVED",
            "exact terminal observation qualification")
    run = terminal["run"]
    require(run["id"] == ORIGINAL["run_id"] and run["run_attempt"] == 1 and
            run["head_sha"] == ORIGINAL["head_sha"] and run["head_branch"] == ORIGINAL["branch"] and
            run["path"] == ORIGINAL["workflow"] and run["event"] == "push" and
            run["status"] == "completed" and run["conclusion"] == "cancelled",
            "complete historical original run identity")
    # The retained connector summary omitted job head/attempt fields.
    # Full live raw job metadata is checked separately before the data request.
    jobs = terminal["jobs"]
    require(len(jobs) == 1 and jobs[0]["id"] == ORIGINAL["job_id"] and
            jobs[0]["run_id"] == ORIGINAL["run_id"] and jobs[0]["status"] == "completed" and
            jobs[0]["conclusion"] == "cancelled", "exact historical job summary")
    require(terminal["source_outcomes_inferred"] == 0 and
            terminal["cancellation_cause"] == "UNOBSERVED" and
            terminal["original_log_requests"] == terminal["original_artifact_requests"] == 0,
            "pre-acquisition observation without inferred source outcomes")
    first = bound["first_request_failure"]
    require(first["schema"] == "p196-native47-corrected-first-original-log-request-receipt-v1" and
            first["status"] == "ORIGINAL_RESPONSE_UNKNOWN_TRANSPORT_CLOSED_NO_RETRY" and
            first["run_id"] == ORIGINAL["run_id"] and first["job_id"] == ORIGINAL["job_id"] and
            first["run_attempt"] == 1 and first["head"] == ORIGINAL["head_sha"],
            "first request identity and preserved unknown outcome")
    require(first["original_log_request_count"] == 1 and
            first["original_artifact_request_count"] == 0 and
            first["decoded_original_log_bytes_observed"] == 0 and
            first["original_response_complete"] is False and
            first["server_side_result"] == "UNKNOWN" and first["automatic_retry"] is False and
            first["per_source_outcomes"] == "UNOBSERVED", "consumed first request counts")
    require(first["unchanged_source_replays"] == first["new_native_invocations"] ==
            first["parser_invocations"] == first["raw_payload_decompressions"] == 0,
            "no first-request source or payload inference")
    response = first["exact_tool_response"]
    require(response["isError"] is True and
            any(item.get("type") == "text" and "Transport closed" in item.get("text", "")
                for item in response["content"]), "retained exact transport error")
    latch = bound["first_request_latch"]
    require(latch["schema"] == "p196-native47-corrected-first-original-log-acquisition-intent-v1" and
            latch["acquisition_ordinal_for_this_run"] == 1 and
            latch["run_id"] == ORIGINAL["run_id"] and latch["job_id"] == ORIGINAL["job_id"] and
            latch["run_attempt"] == 1 and latch["head"] == ORIGINAL["head_sha"],
            "original first-request intent")
    require(latch["original_log_requests_before"] == latch["original_artifact_requests_before"] == 0 and
            latch["one_request_only"] is True and latch["no_automatic_retry"] is True,
            "original first-request one-use restriction")
    require(first["intent"] == first["request"]["intent"] == cfg["bindings"]["first_request_latch"] and
            first["request"]["ordinal"] == 1 and first["request"]["no_retry"] is True and
            first["request"]["request"] == {"repo_full_name": REPOSITORY, "job_id": ORIGINAL["job_id"]} and
            first["terminal_metadata"] == latch["terminal_metadata"] == cfg["bindings"]["terminal_metadata"],
            "complete exact first-attempt history joins")
    return {"original": ORIGINAL, "first_acquisition_outcome": "UNKNOWN_NO_BYTES_RETURNED",
            "current_original_log_acquisition_attempt": 2,
            "complete_historical_pins": cfg["bindings"], "proof_or_object_acceptance": False}

def validate_redirect(location):
    parsed = urllib.parse.urlsplit(location)
    hostname = (parsed.hostname or "").lower()
    trusted = (hostname.endswith(".blob.core.windows.net") or
               hostname.endswith(".actions.githubusercontent.com") or
               hostname == "results-receiver.actions.githubusercontent.com")
    require(parsed.scheme == "https" and trusted and parsed.username is None and parsed.password is None
            and parsed.port in (None, 443) and not parsed.fragment, "trusted HTTPS log redirect")
    return {"scheme": "https", "host": hostname,
            "complete_signed_url_sha256": hashlib.sha256(location.encode()).hexdigest(),
            "signed_url_not_retained": True, "authorization_forwarded": False}

def pin_file(path, maximum, deadline, now=time.monotonic):
    require(path.is_file() and not path.is_symlink(), "retained regular file")
    size = path.stat().st_size
    require(0 <= size <= maximum, "retained file bound")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    total = 0
    with path.open("rb") as handle:
        while True:
            require(now() <= deadline, "retained hash wall limit")
            chunk = handle.read(65536)
            if not chunk:
                break
            total += len(chunk)
            require(total <= size, "retained file grew")
            sha.update(chunk)
            git.update(chunk)
    require(now() <= deadline and total == size and path.stat().st_size == size,
            "complete retained hash and final deadline")
    return {"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def stream_body(response, path, maximum, deadline, now=time.monotonic, progress=None):
    total = 0
    next_progress = 16 * 1024 * 1024
    with path.open("xb") as handle:
        while True:
            require(now() <= deadline, "log stream wall limit")
            chunk = response.read(min(65536, maximum - total + 1))
            require(isinstance(chunk, bytes), "raw response bytes")
            require(now() <= deadline, "log stream read deadline")
            if not chunk:
                break
            allowed = min(len(chunk), maximum - total)
            if allowed:
                handle.write(chunk[:allowed])
                handle.flush()
                total += allowed
            require(len(chunk) == allowed, "original log byte limit")
            if progress is not None and total >= next_progress:
                progress(total)
                next_progress = total + 16 * 1024 * 1024
        handle.flush()
        os.fsync(handle.fileno())
    require(now() <= deadline, "complete log stream final deadline")
    return total

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, handle, code, message, headers, new_url):
        return None

class API:
    def __init__(self, token, output):
        self.token = token
        self.output = output
        self.opener = urllib.request.build_opener(NoRedirect())

    def record(self, row):
        HTTP_READS.append(row)
        atomic_json(self.output / "HTTP_READS.json", HTTP_READS)
        return row

    def request(self, path, label):
        require(path.startswith("/repos/" + REPOSITORY + "/actions/"), "confined original Actions API")
        row = self.record({"kind": label, "api_path": path, "request_started": True,
                           "retry_count": 0, "status": "RESPONSE_PENDING"})
        request = urllib.request.Request("https://api.github.com" + path, headers={
            "Accept": "application/vnd.github+json", "Authorization": "Bearer " + self.token,
            "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-native47-log-recovery2",
            "Accept-Encoding": "identity"})
        try:
            response = self.opener.open(request, timeout=LIMITS["http_timeout_seconds"])
        except urllib.error.HTTPError as error:
            row["http_status"] = error.code
            row["status"] = "HTTP_RESPONSE"
            atomic_json(self.output / "HTTP_READS.json", HTTP_READS)
            raise
        row["http_status"] = response.status
        row["status"] = "HTTP_RESPONSE"
        atomic_json(self.output / "HTTP_READS.json", HTTP_READS)
        return response

    def get_json(self, path, label):
        with self.request(path, label) as response:
            require(response.status == 200, "original metadata HTTP status")
            raw = response.read(LIMITS["metadata_bytes"] + 1)
        require(len(raw) <= LIMITS["metadata_bytes"], "metadata byte limit")
        return raw, strict_json(raw)

    def log_location(self):
        path = "/repos/" + REPOSITORY + "/actions/jobs/" + str(ORIGINAL["job_id"]) + "/logs"
        try:
            response = self.request(path, "SECOND_ORIGINAL_JOB_LOG_ACQUISITION")
        except urllib.error.HTTPError as error:
            require(error.code == 302, "original log redirect status")
            location = error.headers.get("Location")
            error.close()
        else:
            response.close()
            raise RuntimeError("original log endpoint did not supply its expected redirect")
        require(isinstance(location, str) and len(location) <= 16384, "bounded original log redirect")
        descriptor = validate_redirect(location)
        atomic_json(self.output / "SIGNED_REDIRECT_DESCRIPTOR.json", descriptor)
        return location

    def download(self, location, path, deadline):
        validate_redirect(location)
        row = self.record({"kind": "ORIGINAL_LOG_SIGNED_STORAGE_STREAM", "request_started": True,
                           "retry_count": 0, "authorization_forwarded": False, "status": "RESPONSE_PENDING"})
        request = urllib.request.Request(location, headers={
            "Accept-Encoding": "identity", "User-Agent": "p196-native47-log-recovery2"})
        with self.opener.open(request, timeout=LIMITS["http_timeout_seconds"]) as response:
            require(response.status == 200, "original log storage status")
            row["http_status"] = response.status
            row["status"] = "STREAMING"
            length = response.headers.get("Content-Length")
            require(length is None or re.fullmatch("[0-9]+", length) is not None, "storage content length")
            row["declared_content_length"] = None if length is None else int(length)
            atomic_json(self.output / "HTTP_READS.json", HTTP_READS)
            total = stream_body(response, path, LIMITS["maximum_log_bytes"], deadline,
                                progress=lambda count: print("P196_NATIVE47_LOG_RECOVERY2_BYTES=" + str(count), flush=True))
            require(length is None or total == int(length), "complete declared storage length")
        row["status"] = "COMPLETE"
        row["received_bytes"] = total
        atomic_json(self.output / "HTTP_READS.json", HTTP_READS)
        return total

def terminate(signum, frame):
    raise InterruptedError("bounded reader interrupted")

def main():
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    output = Path(os.environ["RUNNER_TEMP"]) / "p196-native47-log-recovery2-evidence"
    require(not output.exists(), "existing reader output refused")
    output.mkdir(parents=True)
    original_path = output / "ORIGINAL_JOB.log"
    result = {"schema": "p196-native47-original-log-recovery2-result-v1",
              "status": "READER_STARTED", "original": ORIGINAL,
              "first_acquisition_outcome": "UNKNOWN_NO_BYTES_RETURNED",
              "current_original_log_acquisition_attempt": 2,
              "log_acquisition_started": False, "download_completed": False,
              "source_invocations": 0, "Lean_invocations": 0, "source_replays": 0,
              "original_artifact_acquisitions": 0, "proof_or_object_acceptance": False}
    signal.signal(signal.SIGTERM, terminate)
    signal.signal(signal.SIGINT, terminate)
    atomic_json(output / "RESULT.json", result)
    phase = "VALIDATE_FROZEN_ACTIVATION"
    exit_code = 2
    try:
        gate = root / GATE / "gate"
        raw = (gate / "INPUTS.json").read_bytes()
        cfg = strict_json(raw)
        result["activation"] = validate_activation(raw, cfg, root)
        verify_bytes(Path(__file__).read_bytes(), cfg["reader"])
        verify_bytes((gate / "tests.py").read_bytes(), cfg["tests"])
        result["frozen_history"] = validate_frozen(cfg, gate)
        (output / "INPUTS.original.json").write_bytes(raw)
        for filename in BINDING_FILES.values():
            (output / filename).write_bytes((gate / filename).read_bytes())
        require(shutil.disk_usage(output).free >= LIMITS["maximum_log_bytes"] + 268435456,
                "free disk reserve for bounded original log")
        token = os.environ.get("GH_TOKEN", "")
        require(token, "read-only Actions token missing")
        api = API(token, output)
        phase = "AUTHENTICATE_ORIGINAL_LIVE_METADATA"
        run_raw, run = api.get_json("/repos/" + REPOSITORY + "/actions/runs/" +
                                   str(ORIGINAL["run_id"]), "ORIGINAL_RUN_METADATA")
        jobs_raw, jobs = api.get_json("/repos/" + REPOSITORY + "/actions/runs/" +
                                     str(ORIGINAL["run_id"]) + "/jobs?filter=all&per_page=100",
                                     "ORIGINAL_JOBS_METADATA")
        validate_original(run, jobs)
        (output / "LIVE_ORIGINAL_RUN.json").write_bytes(run_raw)
        (output / "LIVE_ORIGINAL_JOBS.json").write_bytes(jobs_raw)
        result["live_original_metadata"] = {"run": pin_bytes(run_raw), "jobs": pin_bytes(jobs_raw)}
        phase = "SECOND_ORIGINAL_LOG_ACQUISITION"
        latch = {"schema": "p196-native47-second-original-log-acquisition-latch-v1",
                 "original": ORIGINAL, "current_request_ordinal": 2,
                 "first_request_outcome": "UNKNOWN_NO_BYTES_RETURNED",
                 "first_request_failure": cfg["bindings"]["first_request_failure"],
                 "recovery_run_id": os.environ["GITHUB_RUN_ID"],
                 "recovery_run_attempt": 1, "retry_count": 0}
        with (output / "ACQUISITION.STARTED.json").open("xb") as handle:
            handle.write((json.dumps(latch, indent=2) + "\n").encode())
            handle.flush()
            os.fsync(handle.fileno())
        result["log_acquisition_started"] = True
        atomic_json(output / "RESULT.json", result)
        deadline = time.monotonic() + LIMITS["stream_wall_seconds"]
        location = api.log_location()
        api.download(location, original_path, deadline)
        del location
        result["download_completed"] = True
        result["status"] = "SECOND_ORIGINAL_LOG_RAW_BYTES_RECOVERED"
        exit_code = 0
    except BaseException as error:
        result["status"] = "RECOVERY_STOPPED_WITH_PRESERVED_EVIDENCE"
        result["failure"] = {"phase": phase, "type": type(error).__name__,
                             "http_status": getattr(error, "code", None),
                             "message": "No raw exception URL or signed storage location is published."}
    finally:
        if original_path.exists():
            try:
                result["retained_original_log"] = pin_file(
                    original_path, LIMITS["maximum_log_bytes"], time.monotonic() + LIMITS["hash_wall_seconds"])
                result["retained_original_log"]["complete"] = result["download_completed"]
                result["retained_original_log"]["encoding"] = "RAW_BYTES_NOT_DECODED_OR_RECONSTRUCTED"
            except BaseException as error:
                result["retained_hash_failure"] = {"type": type(error).__name__,
                                                   "original_file_preserved": True}
                exit_code = 2
        result["current_original_log_request_count"] = int(result["log_acquisition_started"])
        result["prior_original_log_request_count"] = 1
        result["http_request_count"] = len(HTTP_READS)
        result["recovery_run_id"] = os.environ.get("GITHUB_RUN_ID")
        result["recovery_run_attempt"] = os.environ.get("GITHUB_RUN_ATTEMPT")
        atomic_json(output / "HTTP_READS.json", HTTP_READS)
        atomic_json(output / "RESULT.json", result)
        encoded = base64.b64encode((output / "RESULT.json").read_bytes()).decode()
        require(len(encoded) <= 65536, "bounded metadata result marker")
        print("P196_NATIVE47_LOG_RECOVERY2_RESULT_BASE64=" + encoded, flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
