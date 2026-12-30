#!/usr/bin/env python3
"""Copy one exact original Actions artifact into immutable Git blobs; execute no payload."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "ci/d13-nine-deep-original-evidence01"
WORKFLOW = ".github/workflows/d13-nine-deep-original-evidence01.yml"
JOB = "recover-nine-deep-original-evidence"
PARENT = "c62958b048e26000185a4635f5ab1e962bd34340"
ORIGINAL_RUN = 52842216676
ORIGINAL_JOB = 163578500242
ORIGINAL_HEAD = "d2f18a88fa668d00bd2c379860164ea173f04331"
ARTIFACT = 18279214559
ARTIFACT_NAME = "d13-nine-deep-native04-52842216676-1"
ZIP_SIZE = 4026011
ZIP_SHA256 = "43cf027a8ea61ee0a06bb8dc7424a2e6eb1d8a7fcd60f78fda49906e9d447eba"
SOURCE = "e72c04ab0bd80e39a4ddc9b3fa2fc34a5cefa097"
AUDIT = "4ed051c7c2de8e282490d90015521e80e1962a60"
ORIGINAL_PLAN = "56d033bef5f7f7e97ecf2b9a1b06cce3cd23cfd7"
ORIGINAL_CONTROLLER = "a9528350f43624a5467e77e2e13b26459aa1b3cf"
API = "https://api.github.com/repos/" + REPO
TOKEN = os.environ.pop("GH_TOKEN", "")
MAX_JSON = 8 * 1024 * 1024
MAX_MEMBERS = 512
MAX_MEMBER = 64 * 1024 * 1024
MAX_TOTAL = 256 * 1024 * 1024
MAX_MANIFEST = 1024 * 1024
RESULT = {
    "schema": "p196.d13.original-artifact-blob-intake.v1",
    "status": "PREPARING_DATA_ONLY",
    "original": {"run_id": ORIGINAL_RUN, "job_id": ORIGINAL_JOB,
                 "run_attempt": 1, "head": ORIGINAL_HEAD, "artifact_id": ARTIFACT,
                 "artifact_name": ARTIFACT_NAME, "source_blob": SOURCE,
                 "audit_blob": AUDIT, "plan_blob": ORIGINAL_PLAN,
                 "controller_blob": ORIGINAL_CONTROLLER},
    "zip": None, "members": [], "directories": [],
    "get_requests": 0, "blob_posts_requested": 0, "blob_posts_confirmed": 0,
    "payload_executions": 0, "native_requests": 0, "ref_mutations": 0,
    "source_or_receipt_rewrites": 0, "original_job_wire_log": "UNAVAILABLE_NOT_RECONSTRUCTED",
    "independent_blob_readback": "PENDING_ROOT_INTAKE",
    "native_acceptance": "NO_NEW_NATIVE_CLAIM_DATA_COPY_ONLY",
}
ALLOWED_GETS = set()
POSTED = {}
START = time.monotonic()

def check(condition, label):
    if not condition:
        raise RuntimeError(label)

def identity(raw):
    return {"blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}

def bounded_read(response, cap, label):
    raw = response.read(cap + 1)
    check(len(raw) <= cap, label)
    return raw

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

OPENER = urllib.request.build_opener(NoRedirect())

def headers():
    return {"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-d13-original-evidence01"}

def get_json(path):
    check(path in ALLOWED_GETS, "GET_NOT_ALLOWLISTED")
    RESULT["get_requests"] += 1
    request = urllib.request.Request(API + path, headers=headers(), method="GET")
    with OPENER.open(request, timeout=90) as response:
        check(response.status == 200, "GET_STATUS")
        raw = bounded_read(response, MAX_JSON, "METADATA_SIZE")
    return json.loads(raw)

def post_original_blob(raw, label):
    pin = identity(raw)
    if pin["blob"] in POSTED:
        check(POSTED[pin["blob"]] == pin, "DUPLICATE_BLOB_IDENTITY")
        return dict(pin, custody="POST_RESPONSE_SHA_CONFIRMED", reused_same_original_bytes=True)
    check(time.monotonic() - START <= 1080, "HELPER_TOTAL_TIME")
    body = json.dumps({"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")},
                      separators=(",", ":")).encode()
    RESULT["inflight_blob"] = {"label": label, **pin}
    RESULT["blob_posts_requested"] += 1
    request = urllib.request.Request(API + "/git/blobs", data=body, method="POST",
                                    headers={**headers(), "Content-Type": "application/json"})
    with OPENER.open(request, timeout=120) as response:
        check(response.status == 201, "BLOB_POST_STATUS")
        answer = json.loads(bounded_read(response, 1024 * 1024, "BLOB_RESPONSE_SIZE"))
    check(answer.get("sha") == pin["blob"], "BLOB_POST_SHA")
    RESULT["blob_posts_confirmed"] += 1
    POSTED[pin["blob"]] = pin
    RESULT.pop("inflight_blob", None)
    print("D13_ORIGINAL_BLOB " + json.dumps({"label": label, **pin}, separators=(",", ":")),
          flush=True)
    return dict(pin, custody="POST_RESPONSE_SHA_CONFIRMED", reused_same_original_bytes=False)

def local_json(path, cap):
    raw = Path(path).read_bytes()
    check(len(raw) <= cap, "LOCAL_JSON_SIZE")
    return raw, json.loads(raw)

def validate_context(plan):
    check(plan["schema"] == "p196.d13.original-artifact-data-only-plan.v1", "PLAN_SCHEMA")
    check(plan["repository"] == REPO and plan["branch"] == BRANCH and
          plan["workflow_path"] == WORKFLOW and plan["parent"] == PARENT, "PLAN_SCOPE")
    check(plan["original"]["run_id"] == ORIGINAL_RUN and plan["original"]["job_id"] == ORIGINAL_JOB
          and plan["original"]["head"] == ORIGINAL_HEAD and plan["original"]["run_attempt"] == 1,
          "ORIGINAL_SCOPE")
    check(plan["original"]["source"]["blob"] == SOURCE and
          plan["original"]["audit"]["blob"] == AUDIT and
          plan["original"]["plan"]["blob"] == ORIGINAL_PLAN and
          plan["original"]["controller"]["blob"] == ORIGINAL_CONTROLLER, "ORIGINAL_CONTROLS")
    check(plan["artifact"] == {"id": ARTIFACT, "name": ARTIFACT_NAME, "bytes": ZIP_SIZE,
                              "sha256": ZIP_SHA256}, "ARTIFACT_SCOPE")
    check(plan["limits"] == {"zip_members": MAX_MEMBERS, "member_bytes": MAX_MEMBER,
                             "total_uncompressed_bytes": MAX_TOTAL,
                             "manifest_bytes": MAX_MANIFEST, "workflow_minutes": 20},
          "REVIEWED_DATA_BOUNDS")
    check(identity(Path(__file__).read_bytes()) == plan["controller"], "CONTROLLER_IDENTITY")
    check(os.environ.get("GITHUB_REPOSITORY") == REPO and
          os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and
          os.environ.get("GITHUB_EVENT_NAME") == "push" and
          os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "HELPER_EVENT")
    _, event = local_json(os.environ["GITHUB_EVENT_PATH"], MAX_JSON)
    head = os.environ["GITHUB_SHA"]
    run_id = int(os.environ["GITHUB_RUN_ID"])
    check(re.fullmatch(r"[0-9a-f]{40}", head) and run_id > 0, "HELPER_ID_FORMAT")
    check(event.get("created") is True and event.get("deleted") is False and
          event.get("before") == "0" * 40 and event.get("after") == head, "FRESH_PUSH_ONLY")
    check(os.environ.get("GITHUB_WORKFLOW_SHA") == head and
          os.environ.get("GITHUB_WORKFLOW_REF") == REPO + "/" + WORKFLOW +
          "@refs/heads/" + BRANCH, "HELPER_WORKFLOW_BINDING")
    run_path = "/actions/runs/" + str(run_id)
    jobs_path = run_path + "/jobs?filter=latest&per_page=100"
    runs_path = "/actions/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&event=push&per_page=100"
    commit_path = "/git/commits/" + head
    ALLOWED_GETS.update({run_path, jobs_path, runs_path, commit_path,
                        "/actions/runs/" + str(ORIGINAL_RUN),
                        "/actions/jobs/" + str(ORIGINAL_JOB),
                        "/actions/artifacts/" + str(ARTIFACT)})
    commit = get_json(commit_path)
    check(commit.get("sha") == head and [p["sha"] for p in commit["parents"]] == [PARENT],
          "ROOT_BOUND_SOLE_PARENT")
    run = get_json(run_path)
    check(run["id"] == run_id and run["head_sha"] == head and run["head_branch"] == BRANCH
          and run["run_attempt"] == 1 and run["event"] == "push" and
          run["path"].split("@")[0] == WORKFLOW, "ACTUAL_HELPER_RUN")
    runs = get_json(runs_path)
    check(runs["total_count"] == 1 and len(runs["workflow_runs"]) == 1 and
          runs["workflow_runs"][0]["id"] == run_id, "ONE_ORIGINAL_HELPER_RUN")
    jobs = get_json(jobs_path)
    check(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "ONE_HELPER_JOB")
    job = jobs["jobs"][0]
    check(job["name"] == JOB and job["run_id"] == run_id and job["head_sha"] == head and
          job.get("run_attempt", 1) == 1, "HELPER_JOB_BINDING")
    RESULT["helper"] = {"run_id": run_id, "run_attempt": 1, "job_id": job["id"],
                        "head": head, "parent": PARENT, "branch": BRANCH}

def verify_original_metadata():
    run = get_json("/actions/runs/" + str(ORIGINAL_RUN))
    check(run["id"] == ORIGINAL_RUN and run["head_sha"] == ORIGINAL_HEAD and
          run["head_branch"] == "ci/d13-nine-deep-native04" and run["run_attempt"] == 1 and
          run["path"].split("@")[0] == ".github/workflows/d13-nine-deep-native04.yml" and
          run["status"] == "completed" and run["conclusion"] == "success", "ORIGINAL_RUN")
    job = get_json("/actions/jobs/" + str(ORIGINAL_JOB))
    check(job["id"] == ORIGINAL_JOB and job["run_id"] == ORIGINAL_RUN and
          job["head_sha"] == ORIGINAL_HEAD and job.get("run_attempt", 1) == 1 and
          job["name"] == "verify-nine-deep" and job["status"] == "completed" and
          job["conclusion"] == "success", "ORIGINAL_JOB")
    meta = get_json("/actions/artifacts/" + str(ARTIFACT))
    check(meta["id"] == ARTIFACT and meta["name"] == ARTIFACT_NAME and
          meta["size_in_bytes"] == ZIP_SIZE and meta["digest"] == "sha256:" + ZIP_SHA256 and
          meta["expired"] is False and meta["workflow_run"]["id"] == ORIGINAL_RUN and
          meta["workflow_run"]["head_sha"] == ORIGINAL_HEAD and
          meta["workflow_run"]["head_branch"] == "ci/d13-nine-deep-native04", "ORIGINAL_ARTIFACT")
    RESULT["original_metadata"] = {"run": "COMPLETED_SUCCESS", "job": "COMPLETED_SUCCESS",
                                   "artifact": "EXACT_UNEXPIRED_IDENTITY"}
    # Metadata success is not a newly executed or independently audited Lean result.

def download_zip():
    request = urllib.request.Request(API + "/actions/artifacts/" + str(ARTIFACT) + "/zip",
                                    headers=headers(), method="GET")
    response = None
    for hop in range(4):
        RESULT["get_requests"] += 1
        try:
            response = OPENER.open(request, timeout=120)
            check(response.status == 200, "ZIP_DOWNLOAD_STATUS")
            break
        except urllib.error.HTTPError as exc:
            code = exc.code
            location = exc.headers.get("Location", "")
            exc.close()
            check(code in (301, 302, 303, 307, 308) and hop < 3, "ZIP_REDIRECT_STATUS")
            parts = urllib.parse.urlsplit(location)
            host = parts.hostname or ""
            check(parts.scheme == "https" and parts.username is None and parts.password is None
                  and parts.port in (None, 443) and not parts.fragment and
                  any(host.endswith(suffix) for suffix in
                      (".blob.core.windows.net", ".githubusercontent.com", ".amazonaws.com")),
                  "ZIP_REDIRECT_HOST")
            # Authentication is never forwarded to the signed storage URL.
            request = urllib.request.Request(location, method="GET")
    check(response is not None, "ZIP_RESPONSE_MISSING")
    with response:
        raw = bounded_read(response, ZIP_SIZE, "ZIP_DOWNLOAD_SIZE")
    check(len(raw) == ZIP_SIZE and hashlib.sha256(raw).hexdigest() == ZIP_SHA256,
          "EXACT_ORIGINAL_ZIP")
    return raw

def safe_members(raw):
    prepared = []
    directories = []
    seen = set()
    total = 0
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        infos = archive.infolist()
        check(0 < len(infos) <= MAX_MEMBERS, "ZIP_MEMBER_COUNT")
        for ordinal, info in enumerate(infos):
            name = info.orig_filename
            check(name == info.filename and 0 < len(name.encode("utf-8")) <= 512 and
                  "\\" not in name and "\0" not in name and
                  all(ord(ch) >= 32 and ord(ch) != 127 for ch in name), "ZIP_MEMBER_NAME")
            is_dir = info.is_dir()
            canonical = name[:-1] if is_dir else name
            path = PurePosixPath(canonical)
            check(canonical and canonical != "." and not path.is_absolute() and str(path) == canonical and
                  all(part not in (".", "..") and ":" not in part for part in path.parts)
                  and canonical not in seen, "ZIP_MEMBER_CANONICAL_UNIQUE")
            seen.add(canonical)
            mode = info.external_attr >> 16
            kind = stat.S_IFMT(mode)
            check(not (info.flag_bits & 1) and info.compress_type in
                  (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "ZIP_MEMBER_ENCODING")
            check(0 <= info.file_size <= MAX_MEMBER and 0 <= info.compress_size <= ZIP_SIZE,
                  "ZIP_MEMBER_SIZE")
            row = {"ordinal": ordinal, "path": name, "unix_mode": mode,
                   "external_attributes": info.external_attr, "create_system": info.create_system,
                   "compressed_bytes": info.compress_size, "uncompressed_bytes": info.file_size,
                   "crc32": info.CRC, "compression_type": info.compress_type}
            if is_dir:
                check(kind in (0, stat.S_IFDIR) and info.file_size == 0, "ZIP_DIRECTORY_TYPE")
                directories.append(row)
                continue
            check(kind in (0, stat.S_IFREG) and not (info.external_attr & 0x10),
                  "ZIP_REGULAR_FILE_ONLY")
            total += info.file_size
            check(total <= MAX_TOTAL, "ZIP_UNCOMPRESSED_TOTAL")
            with archive.open(info, "r") as member:
                member_raw = bounded_read(member, info.file_size, "ZIP_MEMBER_READ_SIZE")
            check(len(member_raw) == info.file_size, "ZIP_MEMBER_EXACT_SIZE")
            # zipfile checks the member CRC while reading to EOF. Nothing is extracted or executed.
            prepared.append((row, member_raw))
    regular = {row["path"] for row, _ in prepared}
    check(all(not any(parent.as_posix() in regular for parent in PurePosixPath(name).parents
                      if parent.as_posix() != ".") for name in seen), "ZIP_FILE_DIRECTORY_CONFLICT")
    check(prepared, "ZIP_NO_REGULAR_MEMBERS")
    RESULT["zip_index"] = {"member_count": len(seen), "regular_count": len(prepared),
                            "directory_count": len(directories),
                            "total_uncompressed_bytes": total, "all_crc_reads_complete": True}
    RESULT["directories"] = directories
    return prepared

def main():
    check(len(sys.argv) == 2 and bool(TOKEN), "HELPER_ARGUMENT_TOKEN")
    raw_plan, plan = local_json(sys.argv[1], 1024 * 1024)
    check(hashlib.sha256(raw_plan).hexdigest() == os.environ["P196_PLAN_SHA256"], "PLAN_SHA256")
    RESULT["plan"] = identity(raw_plan)
    RESULT["controller"] = identity(Path(__file__).read_bytes())
    validate_context(plan)
    verify_original_metadata()
    raw = download_zip()
    prepared = safe_members(raw)
    RESULT["status"] = "EXACT_ORIGINAL_BYTES_VERIFIED_POSTS_PENDING"
    RESULT["zip"] = post_original_blob(raw, "ORIGINAL_ARTIFACT.zip")
    for row, member_raw in prepared:
        RESULT["members"].append({**row, **post_original_blob(member_raw, row["path"])})
    check(len(RESULT["members"]) == RESULT["zip_index"]["regular_count"],
          "ALL_ORIGINAL_MEMBERS_POSTED")
    RESULT["status"] = "PASS_DATA_ONLY_ORIGINAL_BYTES_IN_GIT_BLOBS"

if __name__ == "__main__":
    code = 0
    try:
        main()
    except BaseException as exc:
        code = 1
        RESULT["status"] = "FAILED_DATA_ONLY_INCOMPLETE"
        RESULT["exception_type"] = type(exc).__name__
        if type(exc) is RuntimeError and re.fullmatch(r"[A-Z0-9_]+", str(exc)):
            RESULT["failure_label"] = str(exc)
        if isinstance(exc, urllib.error.HTTPError):
            RESULT["http_status"] = exc.code
    finally:
        RESULT["elapsed_seconds"] = time.monotonic() - START
        raw_manifest = (json.dumps(RESULT, sort_keys=True, separators=(",", ":")) + "\n").encode()
        if len(raw_manifest) > MAX_MANIFEST:
            print("D13_ORIGINAL_INTAKE_MANIFEST_OVER_CAP", flush=True)
            code = 1
        else:
            print("D13_ORIGINAL_INTAKE " + raw_manifest.decode().rstrip("\n"), flush=True)
            print("D13_ORIGINAL_INTAKE_PIN " + json.dumps(identity(raw_manifest),
                                                         separators=(",", ":")), flush=True)
    sys.exit(code)
