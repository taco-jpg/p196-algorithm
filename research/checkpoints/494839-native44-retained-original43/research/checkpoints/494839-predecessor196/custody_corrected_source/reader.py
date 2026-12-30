#!/usr/bin/env python3
"""Retain one already-saved recovery archive; never request original job logs."""
import base64
import hashlib
import io
import json
import os
import re
import signal
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path, PurePosixPath

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "ci/494839-native47-recovery-archive-custody"
WORKFLOW = ".github/workflows/p196_native47_recovery_archive_custody.yml"
GATE = "research/checkpoints/494839-native47-recovery-archive-custody"
TARGET = {
  "recovery_run_id": 52085632583,
  "recovery_job_id": 161052315393,
  "recovery_run_attempt": 1,
  "recovery_head_sha": "a9fef36da04c1e78b0a9ee29d52e09e410e21034",
  "recovery_branch": "ci/494839-native47-original-log-recovery-2",
  "artifact_id": 17965264935,
  "artifact_name": "p196-native47-original-log-recovery2-52085632583-1",
  "archive_bytes": 16774812,
  "archive_sha256": "900f3c5f46a31f12aed86a31020a7d66081d0cf7a8e36f87c48b867ef6faa8ea",
  "existing_file_id": "file_000000002a6091f5bb722275012cec9f",
  "prior_recovery_archive_acquisitions": 1,
  "maximum_current_archive_acquisitions": 1,
  "original_target": {
    "run_id": 52058838562,
    "run_attempt": 1,
    "job_id": 160966882526,
    "head_sha": "a1f678718e305034d8019c1df10ead9a6974c77e",
    "branch": "ci/494839-terminal53-65-remaining47-source-verification",
    "workflow": ".github/workflows/p196_terminal53_65_remaining47_source_verification.yml"
  },
  "original_target_request_attempts_already_consumed": 2
}
LIMITS = {
  "maximum_log_bytes": 33554432,
  "stream_wall_seconds": 180,
  "http_timeout_seconds": 30,
  "metadata_bytes": 2097152,
  "hash_wall_seconds": 60,
  "address_space_bytes": 2147483648,
  "fixture_wall_seconds": 120,
  "outer_wall_minutes": 20,
  "job_wall_minutes": 30,
  "chunk_bytes": 65536,
  "maximum_archive_entries": 64,
  "maximum_uncompressed_bytes": 33554432,
  "maximum_member_bytes": 20971520,
  "text_part_bytes": 524288,
  "maximum_network_requests": 160,
  "maximum_git_blob_writes": 64,
  "maximum_blob_response_bytes": 46137344,
  "controller_wall_seconds": 1080
}
BINDINGS = {
  "RECOVERY_ACTIVATION.json": {
    "git_blob": "182e2578595f02b09ea05ae9aa12a091c4834597",
    "bytes": 22827,
    "sha256": "5a1d57a4ef57f6a13c2a95214596aebf13a9faf48567d714d6468ed73768dca2"
  },
  "READER_RESULT.json": {
    "git_blob": "1c6f7ef9305f43254fa9a96d99dbe943aadc6b4d",
    "bytes": 3134,
    "sha256": "2fa31baf38f88a99f522ff9f73a022dab7a7fcec34b7fe531036bfe1c6d800c8"
  },
  "READER_AUTHENTICATION.json": {
    "git_blob": "a94378719dce28333b85299a8c7b38678561c30b",
    "bytes": 4397,
    "sha256": "a0df7b9e7e1180522e961d8c029909faf0095a84464c5a7dd9883cf5dd366c22"
  },
  "ARCHIVE_ACQUISITION.json": {
    "git_blob": "6d900d96affc8d61b293e2f874c8d77a7554df75",
    "bytes": 1971,
    "sha256": "a372885f7e0f2f61db35fbbf6e76ea859558c4f55f24aa46843d5748c53a7e69"
  },
  "FILE_REFERENCE_MATERIALIZATION.json": {
    "git_blob": "cfd5a3a1209cc69d10448f24469f9b369f03bfae",
    "bytes": 947,
    "sha256": "26756dd0d44ded8125caf7f2f09e778deff4e762bae90b791eb40f437cd9bba4"
  },
  "RECOVERY_INPUTS.json": {
    "git_blob": "5400647432ee6b145453a2460810dce04272140a",
    "bytes": 5757,
    "sha256": "43e03bad19143fab6f767fd33eeca7a80d3cc6581f3ff4c6cc5e7055ff4dbffe"
  },
  "ORIGINAL_TERMINAL.json": {
    "git_blob": "a1c76321ade6873a8f582cf4176c9d27850c62c9",
    "bytes": 32573,
    "sha256": "0d6dd8916410094b55e2a3f40b43ab75cc153b35c8d636866301afb876697ead"
  },
  "FIRST_REQUEST_FAILURE.json": {
    "git_blob": "890da917cc2b35baa02cc8931a70c75029f57b4f",
    "bytes": 1761,
    "sha256": "8f9efdcd739d232f4db8d3fa15f41f064789e943b6a36997a0e53c9d40ce5a18"
  },
  "FIRST_REQUEST_LATCH.json": {
    "git_blob": "36fbc79f483773a28c458c9a78c81300213c9314",
    "bytes": 1990,
    "sha256": "7575e94c1a3ed34b5d6526dbe22c81bcd54a2e362b4e312fd0a1ab9ff0ba58ae"
  }
}
RAW_LOG_PIN = {
  "git_blob": "9b64d5f534a08b395d252a81e233bb13c361a7dc",
  "bytes": 16702240,
  "sha256": "c1d3f507c7fa6a8a9943c63f8ce6bdb5ded93e8ca46b2612c6ac5e71cec580bb"
}
EXPECTED_MEMBERS = [
  "p196-native47-log-recovery2-fixtures/RESULT.json",
  "p196-native47-log-recovery2-fixtures/STDOUT.txt",
  "p196-native47-log-recovery2-fixtures/STDERR.txt",
  "p196-native47-log-recovery2-control/PROCESS.json",
  "p196-native47-log-recovery2-control/STDOUT.txt",
  "p196-native47-log-recovery2-control/STDERR.txt",
  "p196-native47-log-recovery2-evidence/RESULT.json",
  "p196-native47-log-recovery2-evidence/INPUTS.original.json",
  "p196-native47-log-recovery2-evidence/ORIGINAL_TERMINAL.json",
  "p196-native47-log-recovery2-evidence/FIRST_REQUEST_FAILURE.json",
  "p196-native47-log-recovery2-evidence/FIRST_REQUEST_LATCH.json",
  "p196-native47-log-recovery2-evidence/LIVE_ORIGINAL_RUN.json",
  "p196-native47-log-recovery2-evidence/LIVE_ORIGINAL_JOBS.json",
  "p196-native47-log-recovery2-evidence/ACQUISITION.STARTED.json",
  "p196-native47-log-recovery2-evidence/HTTP_READS.json",
  "p196-native47-log-recovery2-evidence/SIGNED_REDIRECT_DESCRIPTOR.json",
  "p196-native47-log-recovery2-evidence/ORIGINAL_JOB.log"
]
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


def terminate(signum, frame):
    raise InterruptedError("bounded reader interrupted")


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

def validate_frozen(cfg, gate):
    require(cfg["schema"] == "p196-native47-recovery-archive-custody-inputs-v1", "custody input schema")
    require(cfg["target"] == TARGET and cfg["limits"] == LIMITS, "fixed target and bounds")
    require(cfg["bindings"] == BINDINGS and cfg["raw_log"] == RAW_LOG_PIN, "fixed complete bindings")
    require(cfg["required_synthetic_tests"] == 12, "fixed synthetic count")
    require(cfg["branch"] == BRANCH and cfg["workflow"] == WORKFLOW and
            cfg["owned_prefix"] == GATE and cfg["expected_members"] == EXPECTED_MEMBERS,
            "fixed route and complete member inventory")
    require(cfg["current_archive_transfer_ordinal"] == 2 and
            cfg["maximum_current_archive_requests"] == 1 and
            cfg["original_job_log_requests"] == 0 and
            cfg["Lean_invocations"] == 0 and cfg["source_invocations"] == 0,
            "data-only request scope")
    records = {}
    for filename, expected in BINDINGS.items():
        raw = (gate / filename).read_bytes()
        verify_bytes(raw, expected)
        records[filename] = strict_json(raw)
    result = records["READER_RESULT.json"]
    require(result["schema"] == "p196-native47-original-log-recovery2-result-v1" and
            result["status"] == "SECOND_ORIGINAL_LOG_RAW_BYTES_RECOVERED" and
            result["download_completed"] is True and result["log_acquisition_started"] is True,
            "complete original reader result")
    require(result["original"] == TARGET["original_target"] and
            result["recovery_run_id"] == str(TARGET["recovery_run_id"]) and
            result["recovery_run_attempt"] == "1", "original and recovery identities")
    require(result["activation"]["head"] == TARGET["recovery_head_sha"], "recovery activation")
    require(result["prior_original_log_request_count"] == 1 and
            result["current_original_log_request_count"] == 1 and
            result["current_original_log_acquisition_attempt"] == 2 and
            result["first_acquisition_outcome"] == "UNKNOWN_NO_BYTES_RETURNED",
            "preserved original acquisition history")
    require(all(result[k] == 0 for k in ("source_invocations", "Lean_invocations",
                                        "source_replays", "original_artifact_acquisitions")) and
            result["proof_or_object_acceptance"] is False, "no source acceptance")
    require({k: result["retained_original_log"][k] for k in RAW_LOG_PIN} == RAW_LOG_PIN and
            result["retained_original_log"]["complete"] is True, "reported complete raw log")
    receipt = records["ARCHIVE_ACQUISITION.json"]
    require(receipt["artifact_id"] == TARGET["artifact_id"] and
            receipt["recovery_run_id"] == TARGET["recovery_run_id"] and
            receipt["file_id"] == TARGET["existing_file_id"] and
            receipt["download_request_count"] == 1, "prior archive acquisition retained")
    require(records["FILE_REFERENCE_MATERIALIZATION.json"]["status"] ==
            "SIGNED_TRANSFER_AVAILABLE_HOST_OFFLINE_BYTES_NOT_READ", "offline transfer history")
    require(records["READER_AUTHENTICATION.json"]["reader_result"] == BINDINGS["READER_RESULT.json"] and
            records["READER_AUTHENTICATION.json"]["qualification"]["Native47_objects_qualified"] == 0,
            "metadata authentication preserves qualification")
    return records


def validate_live(run, artifact):
    require(run["id"] == TARGET["recovery_run_id"] and run["run_attempt"] == 1 and
            run["head_sha"] == TARGET["recovery_head_sha"] and
            run["head_branch"] == TARGET["recovery_branch"] and
            run["status"] == "completed" and run["conclusion"] == "success",
            "exact successful recovery run")
    require(artifact["id"] == TARGET["artifact_id"] and
            artifact["name"] == TARGET["artifact_name"] and
            artifact["size_in_bytes"] == TARGET["archive_bytes"] and
            artifact["digest"] == "sha256:" + TARGET["archive_sha256"] and
            artifact["expired"] is False, "exact retained archive metadata")
    require(artifact["workflow_run"]["id"] == TARGET["recovery_run_id"] and
            artifact["workflow_run"]["head_sha"] == TARGET["recovery_head_sha"] and
            artifact["workflow_run"]["head_branch"] == TARGET["recovery_branch"],
            "archive belongs to recovery")
    return True


def verify_archive(raw):
    require(isinstance(raw, bytes) and len(raw) == TARGET["archive_bytes"] and
            len(raw) <= LIMITS["maximum_log_bytes"], "exact archive byte length")
    require(hashlib.sha256(raw).hexdigest() == TARGET["archive_sha256"], "exact archive SHA256")
    return pin_bytes(raw)


def read_members(raw):
    members = {}
    observations = []
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        entries = archive.infolist()
        require(len(entries) <= LIMITS["maximum_archive_entries"], "archive entry bound")
        require(len({entry.filename for entry in entries}) == len(entries), "unique archive paths")
        total = 0
        for entry in entries:
            name = entry.filename
            path = PurePosixPath(name)
            require(name and "\0" not in name and "\\" not in name and not path.is_absolute() and
                    all(part not in ("", ".", "..") for part in name.rstrip("/").split("/")),
                    "safe relative archive path")
            kind = stat.S_IFMT(entry.external_attr >> 16)
            require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "no archive special file")
            require(not (entry.flag_bits & 1) and
                    entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    "unencrypted ordinary ZIP entry")
            if entry.is_dir():
                require(name.rstrip("/") in {n.split("/")[0] for n in EXPECTED_MEMBERS} and
                        entry.file_size == 0, "only expected empty archive directories")
                observations.append({"path": name, "directory": True})
                continue
            require(name in EXPECTED_MEMBERS and kind in (0, stat.S_IFREG),
                    "exact regular retained member set")
            require(0 <= entry.file_size <= LIMITS["maximum_member_bytes"], "member size bound")
            total += entry.file_size
            require(total <= LIMITS["maximum_uncompressed_bytes"], "total uncompressed bound")
            with archive.open(entry, "r") as handle:
                data = handle.read(entry.file_size + 1)
            require(len(data) == entry.file_size, "complete archive member")
            members[name] = data
            observations.append({"path": name, "directory": False, "bytes": len(data),
                                 "compressed_bytes": entry.compress_size,
                                 "compression": entry.compress_type, "CRC": entry.CRC,
                                 "pin": pin_bytes(data)})
    require(set(members) == set(EXPECTED_MEMBERS), "all seventeen original files present")
    return members, observations


def validate_member_metadata(members, records):
    evidence = "p196-native47-log-recovery2-evidence/"
    verify_bytes(members[evidence + "ORIGINAL_JOB.log"], RAW_LOG_PIN)
    verify_bytes(members[evidence + "RESULT.json"], BINDINGS["READER_RESULT.json"])
    verify_bytes(members[evidence + "INPUTS.original.json"], BINDINGS["RECOVERY_INPUTS.json"])
    for filename in ("ORIGINAL_TERMINAL.json", "FIRST_REQUEST_FAILURE.json", "FIRST_REQUEST_LATCH.json"):
        verify_bytes(members[evidence + filename], BINDINGS[filename])
    result = records["READER_RESULT.json"]
    for name, key in (("LIVE_ORIGINAL_RUN.json", "run"), ("LIVE_ORIGINAL_JOBS.json", "jobs")):
        verify_bytes(members[evidence + name], result["live_original_metadata"][key])
    fixture = strict_json(members["p196-native47-log-recovery2-fixtures/RESULT.json"])
    require(fixture["status"] == "PASS" and fixture["required"] == 12 and
            fixture["executed"] == 12 and fixture["passed"] == 12 and fixture["failed"] == 0 and
            len(fixture["cases"]) == 12 and all(row["passed"] is True for row in fixture["cases"]),
            "actual original twelve-case success")
    require(fixture["reader"] == records["RECOVERY_INPUTS.json"]["reader"] and
            all(fixture[k] == 0 for k in ("real_network_requests", "real_subprocess_invocations",
                                         "original_log_or_payload_access", "Lean_invocations")),
            "original synthetic scope")
    process = strict_json(members["p196-native47-log-recovery2-control/PROCESS.json"])
    require(process["returncode"] == 0 and process["stdout_tee_returncode"] == 0 and
            process["run_id"] == str(TARGET["recovery_run_id"]) and process["run_attempt"] == "1" and
            process["original_log_acquisition_attempt"] == 2 and
            process["first_request_outcome"] == "UNKNOWN_NO_BYTES_RETURNED",
            "actual original reader process")
    for filename, key in (("STDOUT.txt", "stdout"), ("STDERR.txt", "stderr")):
        actual = pin_bytes(members["p196-native47-log-recovery2-control/" + filename])
        require(all(actual[k] == process[key][k] for k in ("bytes", "sha256")),
                "original process output identity")
    stdout = members["p196-native47-log-recovery2-control/STDOUT.txt"].decode("utf-8")
    lines = [line for line in stdout.splitlines()
             if line.startswith("P196_NATIVE47_LOG_RECOVERY2_RESULT_BASE64=")]
    require(len(lines) == 1, "sole original result marker")
    encoded = lines[0].split("=", 1)[1]
    require(len(encoded) <= 65536, "bounded original result marker")
    decoded = base64.b64decode(encoded, validate=True)
    require(base64.b64encode(decoded).decode("ascii") == encoded and
            decoded == members[evidence + "RESULT.json"], "exact retained result marker")
    return {"original_fixture_status": "PASS", "original_fixture_count": 12,
            "original_reader_returncode": 0, "raw_log_identity_verified": True,
            "source_or_object_acceptance": False}


def split_utf8(data):
    data.decode("utf-8", errors="strict")
    chunks = []
    offset = 0
    while offset < len(data):
        end = min(len(data), offset + LIMITS["text_part_bytes"])
        while end < len(data) and data[end] & 0xC0 == 0x80:
            end -= 1
        require(end > offset, "UTF-8 part progress")
        part = data[offset:end]
        part.decode("utf-8", errors="strict")
        chunks.append({"offset": offset, "data": part})
        offset = end
    require(offset == len(data), "complete UTF-8 byte partition")
    return chunks


class CustodyAPI:
    def __init__(self, token, output, deadline):
        self.token = token
        self.output = output
        self.deadline = deadline
        self.opener = urllib.request.build_opener(NoRedirect())
        self.archive_requests = 0
        self.blob_rows = []
        self.expected_blobs = set()
        self.completed_blobs = {}

    def bound(self):
        require(time.monotonic() <= self.deadline, "custody controller wall limit")

    def record(self, row):
        self.bound()
        require(len(HTTP_READS) < LIMITS["maximum_network_requests"], "network request count bound")
        HTTP_READS.append(row)
        atomic_json(self.output / "HTTP_READS.json", HTTP_READS)
        return row

    def request(self, method, path, label, body=None):
        prefix = "/repos/" + REPOSITORY
        metadata = {prefix + "/actions/runs/" + str(TARGET["recovery_run_id"]),
                    prefix + "/actions/artifacts/" + str(TARGET["artifact_id"])}
        archive_path = prefix + "/actions/artifacts/" + str(TARGET["artifact_id"]) + "/zip"
        blob_prefix = prefix + "/git/blobs/"
        allowed = (method == "GET" and path in metadata) or (
            method == "POST" and path == prefix + "/git/blobs") or (
            method == "GET" and path.startswith(blob_prefix) and
            path[len(blob_prefix):] in self.expected_blobs)
        if method == "GET" and path == archive_path:
            require(self.archive_requests == 0, "single existing recovery archive request")
            self.archive_requests = 1
            allowed = True
        require(allowed, "confined existing archive and Git blob endpoints")
        require((method == "POST") == (body is not None), "fixed request body policy")
        row = self.record({"method": method, "api_path": path, "kind": label,
                           "retry_count": 0, "status": "RESPONSE_PENDING"})
        request = urllib.request.Request("https://api.github.com" + path, data=body, method=method,
            headers={"Accept": "application/vnd.github+json", "Authorization": "Bearer " + self.token,
                     "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-native47-archive-custody",
                     "Content-Type": "application/json", "Accept-Encoding": "identity"})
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
        self.bound()
        return response

    def json_request(self, method, path, label, body=None, maximum=None):
        maximum = LIMITS["metadata_bytes"] if maximum is None else maximum
        require(0 < maximum <= LIMITS["maximum_blob_response_bytes"], "JSON response bound")
        with self.request(method, path, label, body) as response:
            require(response.status == (201 if method == "POST" else 200), "expected JSON HTTP status")
            raw = response.read(maximum + 1)
        self.bound()
        require(len(raw) <= maximum, "complete bounded JSON response")
        return raw, strict_json(raw)

    def download_archive(self, path):
        endpoint = "/repos/" + REPOSITORY + "/actions/artifacts/" + str(TARGET["artifact_id"]) + "/zip"
        try:
            response = self.request("GET", endpoint, "EXISTING_RECOVERY_ARCHIVE_TRANSFER_ORDINAL2")
        except urllib.error.HTTPError as error:
            require(error.code == 302, "archive redirect status")
            location = error.headers.get("Location")
            error.close()
        else:
            response.close()
            raise RuntimeError("Archive endpoint did not supply its expected redirect")
        require(isinstance(location, str) and len(location) <= 16384, "bounded archive redirect")
        descriptor = validate_redirect(location)
        atomic_json(self.output / "SIGNED_REDIRECT_DESCRIPTOR.json", descriptor)
        row = self.record({"kind": "EXISTING_RECOVERY_ARCHIVE_SIGNED_STORAGE",
                           "retry_count": 0, "authorization_forwarded": False,
                           "status": "RESPONSE_PENDING"})
        request = urllib.request.Request(location, headers={
            "Accept-Encoding": "identity", "User-Agent": "p196-native47-archive-custody"})
        deadline = min(self.deadline, time.monotonic() + LIMITS["stream_wall_seconds"])
        with self.opener.open(request, timeout=LIMITS["http_timeout_seconds"]) as response:
            require(response.status == 200, "archive storage HTTP status")
            declared = response.headers.get("Content-Length")
            require(declared is None or declared == str(TARGET["archive_bytes"]),
                    "archive declared byte count")
            row["status"] = "STREAMING"
            row["http_status"] = response.status
            atomic_json(self.output / "HTTP_READS.json", HTTP_READS)
            count = stream_body(response, path, TARGET["archive_bytes"], deadline)
        self.bound()
        require(count == TARGET["archive_bytes"], "complete existing archive transfer")
        row["status"] = "COMPLETE"
        row["received_bytes"] = count
        atomic_json(self.output / "HTTP_READS.json", HTTP_READS)
        return count

    def put_blob(self, data, logical_path):
        self.bound()
        require(isinstance(data, bytes) and len(data) <= LIMITS["maximum_log_bytes"],
                "bounded exact Git blob bytes")
        expected = pin_bytes(data)
        sha = expected["git_blob"]
        if sha in self.completed_blobs:
            return dict(self.completed_blobs[sha])
        require(sha not in self.expected_blobs, "unknown prior blob publication is never retried")
        require(len(self.blob_rows) < LIMITS["maximum_git_blob_writes"], "Git blob publication bound")
        self.expected_blobs.add(sha)
        row = {"logical_path": logical_path, "pin": expected, "status": "CREATE_DISPATCHED",
               "retry_count": 0, "remote_full_readback": False}
        self.blob_rows.append(row)
        atomic_json(self.output / "BLOBS.json", self.blob_rows)
        body = json.dumps({"encoding": "base64",
                           "content": base64.b64encode(data).decode("ascii")}).encode()
        _, created = self.json_request("POST", "/repos/" + REPOSITORY + "/git/blobs",
                                       "CONTENT_ADDRESSED_BLOB_CREATE", body)
        require(created["sha"] == sha, "created Git blob identity")
        row["status"] = "CREATED_READBACK_PENDING"
        atomic_json(self.output / "BLOBS.json", self.blob_rows)
        _, observed = self.json_request("GET", "/repos/" + REPOSITORY + "/git/blobs/" + sha,
                                        "COMPLETE_GIT_BLOB_READBACK",
                                        maximum=LIMITS["maximum_blob_response_bytes"])
        require(observed["encoding"] == "base64" and observed["sha"] == sha and
                observed["size"] == len(data), "full Git blob response identity")
        encoded = "".join(observed["content"].splitlines())
        decoded = base64.b64decode(encoded, validate=True)
        require(base64.b64encode(decoded).decode("ascii") == encoded and decoded == data,
                "full exact Git blob bytes")
        verify_bytes(decoded, expected)
        self.bound()
        row["status"] = "REMOTE_FULL_READBACK"
        row["remote_full_readback"] = True
        atomic_json(self.output / "BLOBS.json", self.blob_rows)
        self.completed_blobs[sha] = {**expected, "remote_full_readback": True}
        return dict(self.completed_blobs[sha])


def retain_members(api, members, observations, archive_pin, metadata_checks, activation, output):
    retained = []
    for name in sorted(members):
        pin = api.put_blob(members[name], "members/" + name)
        retained.append({"path": name, **pin})
    raw = members["p196-native47-log-recovery2-evidence/ORIGINAL_JOB.log"]
    raw.decode("utf-8", errors="strict")
    with (output / "ORIGINAL_JOB.log").open("xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
    parts = []
    for index, part in enumerate(split_utf8(raw)):
        name = "original_log_parts/part%04d.log" % index
        pin = api.put_blob(part["data"], name)
        parts.append({"index": index, "path": name, "offset": part["offset"], **pin})
    require(sum(part["bytes"] for part in parts) == len(raw), "retained complete raw partition")
    api.bound()
    manifest = {
        "schema": "p196-native47-recovery-archive-custody-manifest-v1",
        "status": "EXACT_ARCHIVE_ALL17_MEMBERS_AND_RAW_LOG_PARTS_RETAINED",
        "repository": REPOSITORY, "activation": activation, "target": TARGET,
        "original_raw_log": RAW_LOG_PIN, "archive": archive_pin,
        "members": retained, "archive_entries": observations, "raw_log_parts": parts,
        "raw_log_encoding": "UTF8_STRICT_BYTE_EXACT_WITHOUT_NORMALIZATION",
        "original_reader_metadata_checks": metadata_checks,
        "original_job_log_endpoint_requests": 0, "original_Native47_artifact_requests": 0,
        "prior_recovery_archive_acquisitions": 1, "current_recovery_archive_acquisitions": api.archive_requests,
        "current_transfer_ordinal": 2, "automatic_retries": 0,
        "native_subject_invocations": 0, "Lean_invocations": 0, "raw_object_decodes": 0,
        "proof_or_object_acceptance": False, "canonical_acceptance": False, "ledger_adoption": False,
        "Git_ref_changes": 0, "publications_are_unreferenced_content_addressed_blobs_only": True,
        "network_requests_before_manifest_publication": len(HTTP_READS)
    }
    manifest_raw = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    require(len(manifest_raw) <= 262144, "bounded complete custody manifest")
    (output / "CUSTODY_MANIFEST.json").write_bytes(manifest_raw)
    manifest_pin = api.put_blob(manifest_raw, "CUSTODY_MANIFEST.json")
    return manifest, manifest_pin


def main():
    controller_deadline = time.monotonic() + LIMITS["controller_wall_seconds"]
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    output = Path(os.environ["RUNNER_TEMP"]) / "p196-native47-archive-custody-evidence"
    require(not output.exists(), "existing custody output refused")
    output.mkdir(parents=True)
    archive_path = output / "RECOVERY_ARCHIVE.zip"
    result = {
        "schema": "p196-native47-recovery-archive-custody-result-v1", "status": "STARTED",
        "target": TARGET, "archive_acquisition_started": False, "archive_download_complete": False,
        "archive_identity_verified": False, "original_job_log_endpoint_requests": 0,
        "original_Native47_artifact_requests": 0, "prior_recovery_archive_acquisitions": 1,
        "current_recovery_archive_acquisitions": 0, "current_archive_transfer_ordinal": 2,
        "automatic_retries": 0, "native_subject_invocations": 0, "Lean_invocations": 0,
        "raw_object_decodes": 0, "proof_or_object_acceptance": False,
        "canonical_acceptance": False, "ledger_adoption": False, "Git_ref_changes": 0
    }
    signal.signal(signal.SIGTERM, terminate)
    signal.signal(signal.SIGINT, terminate)
    api = None
    phase = "VALIDATE_FROZEN_ACTIVATION"
    exit_code = 2
    atomic_json(output / "RESULT.json", result)
    try:
        gate = root / GATE / "gate"
        raw = (gate / "INPUTS.json").read_bytes()
        cfg = strict_json(raw)
        result["activation"] = validate_activation(raw, cfg, root)
        verify_bytes(Path(__file__).read_bytes(), cfg["reader"])
        verify_bytes((gate / "tests.py").read_bytes(), cfg["tests"])
        for field, filename in (("source_peer", "SOURCE_PEER.json"),
                                ("fixture_peer", "FIXTURE_PEER.json")):
            verify_bytes((gate / filename).read_bytes(), cfg[field])
        records = validate_frozen(cfg, gate)
        (output / "INPUTS.original.json").write_bytes(raw)
        for filename in BINDINGS:
            (output / filename).write_bytes((gate / filename).read_bytes())
        token = os.environ.get("GH_TOKEN", "")
        require(token, "scoped Actions and Git-blob token missing")
        api = CustodyAPI(token, output, controller_deadline)
        phase = "AUTHENTICATE_EXISTING_RECOVERY_ARCHIVE"
        run_raw, run = api.json_request("GET", "/repos/" + REPOSITORY + "/actions/runs/" +
                                       str(TARGET["recovery_run_id"]), "RECOVERY_RUN_METADATA")
        artifact_raw, artifact = api.json_request("GET", "/repos/" + REPOSITORY + "/actions/artifacts/" +
                                                  str(TARGET["artifact_id"]), "EXISTING_ARCHIVE_METADATA")
        validate_live(run, artifact)
        (output / "LIVE_RECOVERY_RUN.json").write_bytes(run_raw)
        (output / "LIVE_ARCHIVE_METADATA.json").write_bytes(artifact_raw)
        phase = "ONE_ADDITIONAL_TRANSFER_OF_SAVED_RECOVERY_ARCHIVE"
        latch = {"schema": "p196-native47-saved-archive-transfer-latch-v1",
                 "target": TARGET, "current_transfer_ordinal": 2, "current_request_limit": 1,
                 "original_job_log_requests": 0, "retry_count": 0,
                 "custody_run_id": os.environ["GITHUB_RUN_ID"],
                 "custody_run_attempt": os.environ["GITHUB_RUN_ATTEMPT"]}
        with (output / "ARCHIVE_ACQUISITION.STARTED.json").open("xb") as handle:
            handle.write((json.dumps(latch, indent=2) + "\n").encode())
            handle.flush()
            os.fsync(handle.fileno())
        result["archive_acquisition_started"] = True
        atomic_json(output / "RESULT.json", result)
        api.download_archive(archive_path)
        result["archive_download_complete"] = True
        archive_hash_deadline = min(controller_deadline, time.monotonic() + LIMITS["hash_wall_seconds"])
        archive_file_pin = pin_file(archive_path, TARGET["archive_bytes"], archive_hash_deadline)
        archive_bytes = archive_path.read_bytes()
        archive_pin = verify_archive(archive_bytes)
        require(archive_pin == archive_file_pin and time.monotonic() <= archive_hash_deadline,
                "stable complete archive and initial hash deadline")
        result["archive_identity_verified"] = True
        phase = "RETAIN_EXACT_ARCHIVE_BEFORE_MEMBER_INTERPRETATION"
        result["archive"] = api.put_blob(archive_bytes, "RECOVERY_ARCHIVE.zip")
        phase = "VALIDATE_BOUNDED_ARCHIVE_MEMBERS"
        members, observations = read_members(archive_bytes)
        metadata_checks = validate_member_metadata(members, records)
        result["member_count"] = len(members)
        result["original_reader_metadata_checks"] = metadata_checks
        phase = "RETAIN_ALL_ORIGINAL_MEMBERS_AND_EXACT_UTF8_PARTS"
        manifest, manifest_pin = retain_members(api, members, observations, result["archive"],
                                                metadata_checks, result["activation"], output)
        result["custody_manifest"] = manifest_pin
        result["raw_log_parts"] = len(manifest["raw_log_parts"])
        result["original_raw_log"] = RAW_LOG_PIN
        api.bound()
        result["status"] = "COMPLETE_EXISTING_ARCHIVE_AND_ALL17_MEMBERS_RETAINED_IN_GIT"
        exit_code = 0
    except BaseException as error:
        result["status"] = "STOPPED_WITH_PRESERVED_ARCHIVE_AND_PUBLICATION_JOURNAL"
        result["failure"] = {"phase": phase, "type": type(error).__name__,
                             "http_status": getattr(error, "code", None),
                             "message": "No exception URL, signed storage location or token is published."}
    finally:
        if archive_path.exists():
            try:
                final_hash_deadline = min(controller_deadline, time.monotonic() + LIMITS["hash_wall_seconds"])
                result["retained_archive_file"] = pin_file(
                    archive_path, LIMITS["maximum_log_bytes"], final_hash_deadline)
            except BaseException as error:
                result["retained_archive_hash_failure"] = {"type": type(error).__name__,
                                                           "file_preserved": True,
                                                           "complete_receipt_success_revoked": True}
                result["status"] = "STOPPED_WITH_PRESERVED_ARCHIVE_AND_PUBLICATION_JOURNAL"
                exit_code = 2
        result["current_recovery_archive_acquisitions"] = 0 if api is None else api.archive_requests
        result["Git_blob_publications"] = [] if api is None else api.blob_rows
        result["http_request_count"] = len(HTTP_READS)
        result["custody_run_id"] = os.environ.get("GITHUB_RUN_ID")
        result["custody_run_attempt"] = os.environ.get("GITHUB_RUN_ATTEMPT")
        result["deadline_policy"] = {
            "cooperative_seconds": LIMITS["controller_wall_seconds"],
            "scope": "Whole main through final archive hash and receipt preparation; checked after final writes and serialization.",
            "archive_hash_seconds_per_pass": LIMITS["hash_wall_seconds"],
            "hard_outer_minutes_including_stdout": LIMITS["outer_wall_minutes"]
        }
        try:
            atomic_json(output / "HTTP_READS.json", HTTP_READS)
            atomic_json(output / "RESULT.json", result)
            encoded = base64.b64encode((output / "RESULT.json").read_bytes()).decode()
            require(len(encoded) <= 65536, "bounded custody result marker")
            require(time.monotonic() <= controller_deadline, "post-finalization controller deadline")
        except BaseException as error:
            exit_code = 2
            result["status"] = "STOPPED_WITH_PRESERVED_ARCHIVE_AND_PUBLICATION_JOURNAL"
            result["finalization_failure"] = {
                "type": type(error).__name__, "complete_receipt_success_revoked": True,
                "archive_and_publication_journal_preserved": True
            }
            atomic_json(output / "HTTP_READS.json", HTTP_READS)
            atomic_json(output / "RESULT.json", result)
            encoded = base64.b64encode((output / "RESULT.json").read_bytes()).decode()
            require(len(encoded) <= 65536, "bounded stopped custody result marker")
        print("P196_NATIVE47_ARCHIVE_CUSTODY_RESULT_BASE64=" + encoded, flush=True)
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
