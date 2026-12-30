#!/usr/bin/env python3
"""Evidence-only export of one completed cancelled native39 run. No proof execution."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/494839-cp126-source-progress"
NATIVE_RUN = 52630111840
NATIVE_JOB = 162865996588
NATIVE_HEAD = "6c4436babd7138da25559b4c968afc1b46f2a090"
NATIVE_WORKFLOW_ID = 472486473
NATIVE_WORKFLOW_PATH = ".github/workflows/research-494839-native311-once.yml"
NATIVE_ATTEMPT = 1
ARTIFACT_ID = 18194711940
ARTIFACT_NAME = "p196-494839-native311-52630111840-1"
ARTIFACT_BYTES = 6904447
ARTIFACT_SHA256 = "c653e993249a62f4ad484cb797dab8232c4819fb6bd27bd621f852d9d511723b"
CONTROL_DIR = "research/checkpoints/494839-evidence-export"
ACTIVATION_PATH = CONTROL_DIR + "/ACTIVATE.json"
CHECKPOINT = "research/checkpoints/494839-native39-evidence-52630111840"
EXPORT_WORKFLOW = "P196 494839 native30 evidence export"
API = "https://api.github.com"
MAX_ENTRIES = 10000
MAX_MEMBER_BYTES = 128 * 1024 * 1024
MAX_TOTAL_BYTES = 1024 * 1024 * 1024
MAX_LOG_BYTES = 256 * 1024 * 1024
ROOT = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
OUT = Path(os.environ["RUNNER_TEMP"]).resolve() / "p196-evidence-export-native30"
BUNDLE = OUT / "checkpoint"
TOKEN = os.environ.get("GITHUB_TOKEN", "")
EVENTS = []
ZIP_MEMBERS = {}
HEX40 = re.compile(r"^[0-9a-f]{40}$")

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


QUOTA_WAIT_USED = False
MAX_QUOTA_WAIT_SECONDS = 18 * 60

def open_after_one_primary_quota_wait(request, endpoint):
    global QUOTA_WAIT_USED
    try:
        return OPENER.open(request, timeout=120)
    except urllib.error.HTTPError as error:
        headers = error.headers
        reset_text = headers.get("X-RateLimit-Reset", "")
        retry_text = headers.get("Retry-After", "0")
        primary = (error.code == 403
                   and urllib.parse.urlparse(error.geturl()).hostname == "api.github.com"
                   and headers.get("X-RateLimit-Resource") == "core"
                   and headers.get("X-RateLimit-Remaining") == "0")
        if (not primary or QUOTA_WAIT_USED
                or not reset_text.isdecimal() or not retry_text.isdecimal()):
            raise
        wait_seconds = max(int(reset_text) + 2 - time.time(), int(retry_text))
        if not 0 < wait_seconds <= MAX_QUOTA_WAIT_SECONDS:
            raise
        QUOTA_WAIT_USED = True
        record = {"endpoint": endpoint, "status": error.code,
                  "headers": safe_headers(headers),
                  "action": "wait_once_until_primary_quota_reset",
                  "wait_seconds": wait_seconds,
                  "compiler_or_provider_invocations": 0}
        EVENTS.append(record)
        OUT.mkdir(parents=True, exist_ok=True)
        dump(OUT / "TRANSPORT_EVENTS.json", EVENTS)
        print("P196_EVIDENCE_QUOTA_WAIT " + json.dumps(record, sort_keys=True), flush=True)
        error.close()
        deadline = time.monotonic() + wait_seconds
        while time.monotonic() < deadline:
            time.sleep(min(30, max(0, deadline - time.monotonic())))
        require(remote_head() == os.environ.get("GITHUB_SHA"),
                "Remote branch advanced during primary quota wait")
        return OPENER.open(request, timeout=120)

def download(endpoint, destination, max_bytes):
    require(endpoint.startswith("/repos/" + REPO + "/"),
            "API endpoint is outside the owned repository")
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
        with open_after_one_primary_quota_wait(request, endpoint) as response:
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

def git_env(auth=False):
    env = os.environ.copy()
    for key in list(env):
        if key.startswith("GIT_TRACE") or key.startswith("GIT_CONFIG_"):
            env.pop(key, None)
    env["GIT_TERMINAL_PROMPT"] = "0"
    if auth:
        credential = base64.b64encode(("x-access-token:" + TOKEN).encode()).decode()
        env["GIT_CONFIG_COUNT"] = "2"
        env["GIT_CONFIG_KEY_0"] = "http.https://github.com/.extraheader"
        env["GIT_CONFIG_VALUE_0"] = "AUTHORIZATION: basic " + credential
        env["GIT_CONFIG_KEY_1"] = "credential.helper"
        env["GIT_CONFIG_VALUE_1"] = ""
    return env

def git(args, auth=False, input_bytes=None, extra_env=None):
    env = git_env(auth)
    if extra_env:
        env.update(extra_env)
    result = subprocess.run(["git"] + args, cwd=ROOT, env=env,
                            input=input_bytes, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=600, check=False)
    if result.returncode != 0:
        raise EvidenceError("Git operation failed: " + args[0]
                            + " (exit " + str(result.returncode) + ")")
    return result.stdout.decode("utf-8").strip()

def remote_head():
    result = git(["ls-remote", "--heads", "origin", "refs/heads/" + BRANCH], auth=True)
    parts = result.split()
    require(len(parts) == 2 and parts[1] == "refs/heads/" + BRANCH
            and HEX40.fullmatch(parts[0]), "Unexpected remote branch response")
    return parts[0]

def validate_activation():
    require(TOKEN, "Missing dedicated workflow token")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "Repository mismatch")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Branch mismatch")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Export is push-only")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Export attempt must be1")
    require(os.environ.get("GITHUB_WORKFLOW") == EXPORT_WORKFLOW, "Wrong export workflow")
    head = os.environ.get("GITHUB_SHA", "")
    require(HEX40.fullmatch(head), "Invalid export activation head")
    require(git(["rev-parse", "HEAD"]) == head, "Checkout differs from activation head")
    require(git(["remote", "get-url", "origin"]) in
            ("https://github.com/" + REPO, "https://github.com/" + REPO + ".git"),
            "Unexpected Git remote")
    require(git(["status", "--porcelain"]) == "", "Checkout must start clean")
    activation_bytes = (ROOT / ACTIVATION_PATH).read_bytes()
    activation = json.loads(activation_bytes)
    require(activation.get("schema") == "p196.evidence-export-activation.v1",
            "Unknown activation schema")
    require(activation.get("status") == "ROOT_REVIEWED_ACTIVATION",
            "Activation remains a review placeholder")
    parent = activation.get("expected_stage_parent", "")
    require(isinstance(parent, str) and HEX40.fullmatch(parent),
            "Root must freeze the exact expected stage parent")
    frozen = {
        "native_run_id": NATIVE_RUN, "native_job_id": NATIVE_JOB,
        "native_head": NATIVE_HEAD, "native_attempt": NATIVE_ATTEMPT,
        "artifact_id": ARTIFACT_ID, "artifact_bytes": ARTIFACT_BYTES,
        "artifact_sha256": ARTIFACT_SHA256, "checkpoint_path": CHECKPOINT,
    }
    for key, value in frozen.items():
        require(activation.get(key) == value, "Frozen activation field mismatch: " + key)
    parents = git(["rev-list", "--parents", "-n", "1", head]).split()
    require(parents == [head, parent], "Activation must have the exact single stage parent")
    changed = git(["diff-tree", "--no-commit-id", "--name-only", "-r", head]).splitlines()
    require(changed == [ACTIVATION_PATH], "Activation commit changed files outside its trigger")
    require(remote_head() == head, "Remote branch advanced before evidence collection")
    require(not (ROOT / CHECKPOINT).exists(), "Evidence checkpoint already exists")
    return head, parent, activation_bytes

def verify_native_metadata():
    run = api_json("/repos/" + REPO + "/actions/runs/" + str(NATIVE_RUN), "native_run.json")
    require(run.get("id") == NATIVE_RUN and run.get("run_attempt") == NATIVE_ATTEMPT,
            "Native run/attempt mismatch")
    require(run.get("status") == "completed" and run.get("conclusion") == "cancelled",
            "Frozen native run is not the expected completed cancellation")
    require(run.get("head_sha") == NATIVE_HEAD and run.get("head_branch") == BRANCH
            and run.get("event") == "push", "Native head/branch/event mismatch")
    require(run.get("workflow_id") == NATIVE_WORKFLOW_ID
            and run.get("path") == NATIVE_WORKFLOW_PATH, "Native workflow mismatch")
    require(run.get("repository", {}).get("full_name") == REPO
            and run.get("head_repository", {}).get("full_name") == REPO,
            "Native repository identity mismatch")
    job = api_json("/repos/" + REPO + "/actions/jobs/" + str(NATIVE_JOB), "native_job.json")
    require(job.get("id") == NATIVE_JOB and job.get("run_id") == NATIVE_RUN
            and job.get("head_sha") == NATIVE_HEAD, "Native job identity mismatch")
    require(job.get("status") == "completed" and job.get("conclusion") == "cancelled"
            and job.get("name") == "originals", "Native job disposition mismatch")
    if "run_attempt" in job:
        require(job["run_attempt"] == NATIVE_ATTEMPT, "Native job attempt mismatch")
    artifact = api_json("/repos/" + REPO + "/actions/artifacts/" + str(ARTIFACT_ID),
                        "original_artifact.json")
    require(artifact.get("id") == ARTIFACT_ID and artifact.get("name") == ARTIFACT_NAME,
            "Artifact identity mismatch")
    require(artifact.get("size_in_bytes") == ARTIFACT_BYTES
            and artifact.get("digest") == "sha256:" + ARTIFACT_SHA256
            and artifact.get("expired") is False, "Artifact size/digest/expiry mismatch")
    owner = artifact.get("workflow_run", {})
    require(owner.get("id") == NATIVE_RUN and owner.get("head_sha") == NATIVE_HEAD
            and owner.get("head_branch") == BRANCH, "Artifact run/head mismatch")
    require(owner.get("repository_id") == run["repository"]["id"]
            and owner.get("head_repository_id") == run["head_repository"]["id"],
            "Artifact repository IDs differ from the completed run")
    return run, job, artifact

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

def publish_checkpoint(head, expected_parent, original_count, original_bytes,
                       zip_record, log_record):
    dump(BUNDLE / "metadata" / "transport_events.json", EVENTS)
    dump(BUNDLE / "EVIDENCE_EXPORT.json", {
        "schema": "p196.native-original-evidence-export.v1",
        "status": "EVIDENCE_ONLY_NO_MATHEMATICAL_ADOPTION",
        "repository": REPO, "branch": BRANCH,
        "export_activation": head, "export_stage_parent": expected_parent,
        "export_run_id": os.environ.get("GITHUB_RUN_ID"),
        "export_attempt": 1, "native_run_id": NATIVE_RUN,
        "native_job_id": NATIVE_JOB, "native_head": NATIVE_HEAD,
        "native_attempt": NATIVE_ATTEMPT, "artifact_id": ARTIFACT_ID,
        "artifact": zip_record, "job_log": log_record,
        "original_file_count": original_count,
        "original_uncompressed_bytes": original_bytes,
        "source_dispositions": "NOT_ASSESSED",
        "compiler_or_provider_invocations": 0,
        "publication_rule": "One added checkpoint; exact activation parent; ordinary non-force push",
    })
    (BUNDLE / "README.md").write_text(
        "# Native38 original evidence\n\n"
        "This checkpoint preserves the exact artifact ZIP, raw job log, raw API metadata, "
        "extracted original files, and their SHA256/Git-blob index.\n\n"
        "Run52612242753 / job162805203726 / attempt1 / "
        "head7bf4e8df0f3d274e940fd1f813470730aa516af3.\n\n"
        "Evidence capture only: no proof or accepted provider was executed. "
        "Source dispositions and mathematical acceptance require a separate review of "
        "the original receipts and logs.\n", encoding="utf-8")
    records = [file_record(path) for path in sorted(BUNDLE.rglob("*")) if path.is_file()]
    index = {"schema": "p196.evidence-file-sha-index.v1",
             "root": CHECKPOINT, "excludes_self": "FILE_INDEX.json",
             "file_count": len(records), "files": records}
    dump(BUNDLE / "FILE_INDEX.json", index)
    index_pin = file_record(BUNDLE / "FILE_INDEX.json")
    require(remote_head() == head, "Remote branch advanced before publication")
    target = ROOT / CHECKPOINT
    require(not target.exists(), "Evidence checkpoint appeared before publication")
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copytree(BUNDLE, target)
    exact_records = records + [index_pin]
    paths = [CHECKPOINT + "/" + row["path"] for row in exact_records]
    blobs = git(["hash-object", "-w", "--no-filters", "--stdin-paths"],
                input_bytes=("\n".join(paths) + "\n").encode("utf-8")).splitlines()
    require(blobs == [row["git_blob"] for row in exact_records],
            "Git raw-blob IDs differ from the exact original-byte index")
    index_input = "".join(row["git_mode"] + " " + row["git_blob"] + "\t"
                          + path + "\0" for row, path in zip(exact_records, paths))
    git(["update-index", "-z", "--index-info"], input_bytes=index_input.encode("utf-8"))
    staged = [p for p in git(["diff", "--cached", "--name-only", "-z"]).split("\0") if p]
    require(set(staged) == set(paths),
            "Index differs from the exact evidence file set")
    tree = git(["write-tree"])
    author = {
        "GIT_AUTHOR_NAME": "github-actions[bot]",
        "GIT_AUTHOR_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
        "GIT_COMMITTER_NAME": "github-actions[bot]",
        "GIT_COMMITTER_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
    }
    message = ("P196: preserve native39 original evidence without proof replay\n").encode()
    commit = git(["commit-tree", tree, "-p", head], input_bytes=message, extra_env=author)
    require(HEX40.fullmatch(commit), "Invalid candidate evidence commit")
    changed = [p for p in git(["diff-tree", "--no-commit-id", "--name-status",
                              "-r", "-z", head, commit]).split("\0") if p]
    require(len(changed) == 2 * len(staged), "Unexpected candidate change count")
    for i in range(0, len(changed), 2):
        require(changed[i] == "A" and changed[i + 1].startswith(CHECKPOINT + "/"),
                "Candidate commit modified or removed existing tree content")
    dump(OUT / "CANDIDATE_COMMIT.json", {"commit": commit, "parent": head,
         "tree": tree, "checkpoint": CHECKPOINT, "index_sha256": index_pin["sha256"]})
    require(remote_head() == head, "Remote branch advanced immediately before push")
    git(["push", "--porcelain", "origin", commit + ":refs/heads/" + BRANCH], auth=True)
    require(remote_head() == commit, "Published head readback is not the evidence commit")
    summary = {"status": "EVIDENCE_PUBLISHED_NO_MATHEMATICAL_ADOPTION",
               "commit": commit, "parent": head, "checkpoint": CHECKPOINT,
               "native_run_id": NATIVE_RUN, "artifact_id": ARTIFACT_ID,
               "artifact_sha256": ARTIFACT_SHA256,
               "original_file_count": original_count,
               "original_uncompressed_bytes": original_bytes,
               "index_sha256": index_pin["sha256"], "index_git_blob": index_pin["git_blob"]}
    dump(OUT / "PUBLISHED_SUMMARY.json", summary)
    print("P196_EVIDENCE_SUMMARY " + json.dumps(summary, sort_keys=True))

def split_raw_log(path, expected):
    data = path.read_bytes()
    require(len(data) == expected["bytes"] and sha256(data) == expected["sha256"],
            "Raw log changed before chunking")
    try:
        data.decode("utf-8")
        text = True
    except UnicodeDecodeError:
        text = False
    directory = BUNDLE / "log_chunks"
    directory.mkdir()
    chunks = []
    start = 0
    while start < len(data):
        end = min(start + 256 * 1024, len(data))
        if text:
            while end < len(data) and data[end] & 0xc0 == 0x80:
                end -= 1
        require(end > start, "Invalid raw log chunk boundary")
        name = str(len(chunks)).zfill(6) + (".txt" if text else ".bin")
        part = data[start:end]
        (directory / name).write_bytes(part)
        chunks.append({"path": name, "offset": start, "bytes": len(part),
                       "sha256": sha256(part)})
        start = end
    dump(directory / "INDEX.json", {
        "schema": "p196.raw-log-chunks.v1", "encoding": "utf-8" if text else "binary",
        "whole": expected, "reconstruction": "Concatenate raw bytes in listed order",
        "chunks": chunks,
    })

def main():
    require(not OUT.exists(), "Evidence output directory already exists")
    BUNDLE.mkdir(parents=True)
    head, parent, activation_bytes = validate_activation()
    (BUNDLE / "metadata").mkdir(exist_ok=True)
    (BUNDLE / "metadata" / "export_activation.json").write_bytes(activation_bytes)
    verify_native_metadata()
    archive = BUNDLE / "native39_original_artifact.zip"
    archive_pin = download("/repos/" + REPO + "/actions/artifacts/"
                           + str(ARTIFACT_ID) + "/zip", archive, ARTIFACT_BYTES)
    require(archive_pin == {"bytes": ARTIFACT_BYTES, "sha256": ARTIFACT_SHA256},
            "Downloaded original artifact does not match its frozen bytes/SHA256")
    logfile = BUNDLE / "native39_original.log"
    log_pin = download("/repos/" + REPO + "/actions/jobs/"
                       + str(NATIVE_JOB) + "/logs", logfile, MAX_LOG_BYTES)
    require(log_pin["bytes"] > 0, "Original job log is empty")
    split_raw_log(logfile, log_pin)
    original_count, original_bytes = extract_originals(archive)
    publish_checkpoint(head, parent, original_count, original_bytes, archive_pin, log_pin)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        OUT.mkdir(parents=True, exist_ok=True)
        safe_message = str(error) if isinstance(error, EvidenceError) else "Unexpected evidence-export failure"
        failure = {"status": "EVIDENCE_EXPORT_FAILED", "error_type": type(error).__name__,
                   "message": safe_message, "native_run_id": NATIVE_RUN,
                   "compiler_or_provider_invocations": 0,
                   "source_dispositions": "NOT_ASSESSED",
                   "transport_events": EVENTS}
        dump(OUT / "EVIDENCE_EXPORT_FAILURE.json", failure)
        dump(OUT / "TRANSPORT_EVENTS.json", EVENTS)
        print("P196_EVIDENCE_SUMMARY " + json.dumps(failure, sort_keys=True))
        sys.exit(1)
