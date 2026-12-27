#!/usr/bin/env python3
"""Preserve one existing Head13 artifact and the accepted Data transport without proof replay."""
import base64
import gzip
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
BRANCH = "ci/494839-head13-data-original-artifact-custody"
WORKFLOW = ".github/workflows/p196_head13_data_original_artifact_custody.yml"
GATE = "research/checkpoints/494839-head13-data-original-artifact-custody"
TARGET = {
  "run_id": 52151809222,
  "job_id": 161264242094,
  "run_attempt": 1,
  "head_sha": "4263787ef76f2c3e333a91a5e882c8bdee98a0f4",
  "branch": "ci/494839-head25-thirteen-cover-two-source-verification",
  "workflow": ".github/workflows/p196_head25_thirteen_cover_two_source_verification.yml",
  "artifact_id": 17993445260,
  "artifact_name": "p196-head25-thirteen-cover-two-source-52151809222-1",
  "archive_bytes": 112303913,
  "archive_sha256": "4b3db3ca478652b13fd47ac75f080ab57b8c0cc51b1da1d4aab9f32af62d93c1",
  "prior_artifact_acquisitions": 0,
  "current_transfer_ordinal": 1,
  "maximum_current_archive_acquisitions": 1,
  "data_module": "P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24",
  "data_source": {
    "bytes": 347592,
    "git_blob": "a7d58d0625dc8a6ec1dabdf0d8b2a353c5ee93a9",
    "sha256": "2803cfd1215bf917f156b542ffeecbfb2e8415737a9efff4f873b4e578f327d5"
  },
  "data_object": {
    "bytes": 46639024,
    "git_blob": "ee0882f387cffd727f911fd5e93841570b98aa15",
    "sha256": "5c7e61a1ae7b23eab56857a4fa73ee7ff9b19d41fb5864489bb890c8190c7a15"
  },
  "envelope_bytes": 14164362,
  "cover_module": "P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover",
  "cover_source": {
    "bytes": 5967,
    "git_blob": "264253b7588b9f458950a9e7e0db65d7d444795d",
    "sha256": "78903a8b16f6271d3bd905befdcad20613ceeba4f73cd6c6d7f7c796fdca6cf6"
  }
}
LIMITS = {
  "maximum_log_bytes": 134217728,
  "stream_wall_seconds": 180,
  "http_timeout_seconds": 30,
  "metadata_bytes": 2097152,
  "hash_wall_seconds": 60,
  "archive_compression_wall_seconds": 120,
  "address_space_bytes": 2147483648,
  "fixture_wall_seconds": 120,
  "outer_wall_minutes": 20,
  "job_wall_minutes": 30,
  "chunk_bytes": 65536,
  "maximum_archive_entries": 1024,
  "maximum_uncompressed_bytes": 134217728,
  "maximum_member_bytes": 67108864,
  "maximum_selected_member_bytes": 16777216,
  "maximum_compressed_archive_bytes": 67108864,
  "text_part_bytes": 2097152,
  "binary_part_bytes": 2097152,
  "maximum_git_blob_bytes": 16777216,
  "maximum_network_requests": 224,
  "maximum_git_blob_writes": 96,
  "maximum_blob_response_bytes": 33554432,
  "controller_wall_seconds": 1080
}
BINDINGS = {
  "ORIGINAL_RESULT.json": {
    "git_blob": "d46ecfc3168db9f9ab23b04eb57b78697b5846b7",
    "bytes": 115472,
    "sha256": "fb986882c6e2b78f0c7ad915d08a4bf03554903356c2b8f823ba083ea654718d"
  },
  "ORIGINAL_AUTHENTICATION.json": {
    "git_blob": "11f4a8bcbbf366d22e6cc95edf70c95667ca14c7",
    "bytes": 38182,
    "sha256": "1709f4a617541c0499f6fb4f056935495a3cff02cbd55276af2965977a0addf6"
  },
  "ORIGINAL_RUN.json": {
    "git_blob": "0b960ae6dc830456b130a6995813a2bd35626ee2",
    "bytes": 12627,
    "sha256": "e169de5c90eabf97ba550f3bcce929e01a2ffd956c163c39ef4a1b47c148cab1"
  },
  "ORIGINAL_JOBS.json": {
    "git_blob": "a1b3b84ceacffb848b0b537b9ddfbc599cd55d8b",
    "bytes": 2324,
    "sha256": "ae1a366ed0cfdfbfbf009db1329ba34ee1b72e943a77d7e28e41f5697bfb3941"
  },
  "ORIGINAL_ARTIFACT_METADATA.json": {
    "git_blob": "338b9e70c78f8c4a66c49d9992df7cd7fb81c890",
    "bytes": 811,
    "sha256": "551c1af812ef41c59c22770592ca2cec37c27fee7f2672d2574bf68ea1372588"
  },
  "ORIGINAL_INPUTS.json": {
    "git_blob": "a4ef0ce8906b98d7be26f38b2962d5e5815d4493",
    "bytes": 67943,
    "sha256": "49da724a06b23f458b1f80c27aa1c3f8103cbf8770b37ebcf4f7e54c76839672"
  },
  "ORIGINAL_HANDOFF.json": {
    "git_blob": "1e19b08bc29d0ac3552e7da47409c6b2054aa876",
    "bytes": 8032,
    "sha256": "eee5c9415ee2a8c2a09196c80270b405d7fbdb45ebb4c2d6ef9fdd3ab29b7586"
  },
  "ORIGINAL_DIAGNOSTICS.json": {
    "git_blob": "c8022655bf4f318ef02303ca11b69bdc057e8b93",
    "bytes": 7159,
    "sha256": "567fe950316dc552b8e4a6259ec5ba191175b17ed11c32934ee25e95ea31c2eb"
  }
}
EXPECTED_SELECTED = [
  "p196-head25-thirteen-cover-two-source-evidence/RESULT.json",
  "p196-head25-thirteen-cover-two-source-control/AST.json",
  "p196-head25-thirteen-cover-two-source-control/PROCESS.json",
  "p196-head25-thirteen-cover-two-source-fixtures/RESULT.json",
  "p196-head25-thirteen-cover-two-source-evidence/subjects/P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24/EXECUTION.json",
  "p196-head25-thirteen-cover-two-source-evidence/subjects/P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24/PROCESS.json",
  "p196-head25-thirteen-cover-two-source-evidence/subjects/P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24/STDOUT.txt",
  "p196-head25-thirteen-cover-two-source-evidence/subjects/P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24/STDERR.txt",
  "p196-head25-thirteen-cover-two-source-evidence/subjects/P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover/EXECUTION.json",
  "p196-head25-thirteen-cover-two-source-evidence/subjects/P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover/PROCESS.json",
  "p196-head25-thirteen-cover-two-source-evidence/subjects/P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover/STDOUT.txt",
  "p196-head25-thirteen-cover-two-source-evidence/subjects/P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover/STDERR.txt",
  "p196-head25-thirteen-cover-two-source-evidence/subjects/P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24/ORIGINAL_OBJECT.json"
]
ORIGINAL_OBJECT_PATHS = [
  "p196-head25-thirteen-cover-two-source-evidence/subjects/P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24/ORIGINAL.olean.bin",
  "p196-head25-thirteen-cover-two-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16FreshForcedTrees24.olean"
]
ALLOWED_ROOTS = [
  "p196-head25-thirteen-cover-two-source-evidence",
  "p196-head25-thirteen-cover-two-source-control",
  "p196-head25-thirteen-cover-two-source-fixtures",
  "p196-head25-thirteen-cover-two-source-work"
]
EVIDENCE_PREFIX = "p196-head25-thirteen-cover-two-source-evidence"
CONTROL_PREFIX = "p196-head25-thirteen-cover-two-source-control"
FIXTURE_PREFIX = "p196-head25-thirteen-cover-two-source-fixtures"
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
    require(cfg["schema"] == "p196-head13-data-original-artifact-custody-inputs-v1",
            "custody input schema")
    require(cfg["target"] == TARGET and cfg["limits"] == LIMITS, "fixed target and bounds")
    require(cfg["bindings"] == BINDINGS and cfg["required_synthetic_tests"] == 12,
            "exact eight bindings and fixed synthetic count")
    require(cfg["branch"] == BRANCH and cfg["workflow"] == WORKFLOW and
            cfg["owned_prefix"] == GATE and cfg["selected_members"] == EXPECTED_SELECTED,
            "fixed route and selected member inventory")
    require(cfg["current_archive_transfer_ordinal"] == 1 and
            cfg["maximum_current_archive_requests"] == 1 and
            cfg["original_job_log_requests"] == 0 and cfg["Lean_invocations"] == 0 and
            cfg["source_invocations"] == 0 and cfg["raw_object_gzip_decodes"] == 0 and
            cfg["object_installations"] == 0, "data-only first artifact transfer")
    records = {}
    for filename, expected in BINDINGS.items():
        raw = (gate / filename).read_bytes()
        verify_bytes(raw, expected)
        records[filename] = strict_json(raw)
    result = records["ORIGINAL_RESULT.json"]
    auth = records["ORIGINAL_AUTHENTICATION.json"]
    require(result["schema"] == "p196-head25-thirteen-cover-two-source-verification-result-v1" and
            result["status"] == "SUBJECT_FAILURES_PRESERVED" and
            result["activation"]["commit"] == TARGET["head_sha"] and
            result["activation"]["run_id"] == str(TARGET["run_id"]) and
            result["activation"]["run_attempt"] == 1, "exact original result identity")
    require(len(result["subjects"]) == 2 and result["native_invocations"] == 2 and
            result["completed_process_records"] == 2 and
            result["current_source_first_invocations"] == 1 and
            result["observed_failure_repair_invocations"] == 1, "complete original two-process history")
    data, cover = result["subjects"]
    require(data["module"] == TARGET["data_module"] and data["source"] == TARGET["data_source"] and
            data["source_git_blob"] == TARGET["data_source"]["git_blob"] and
            data["object"] == data["retained_original_object"] == TARGET["data_object"] and
            data["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
            data["execution"]["returncode"] == 0 and data["execution"]["termination"] is None and
            data["axioms"] == [], "authenticated successful Data source and empty planned audit")
    require(cover["module"] == TARGET["cover_module"] and cover["source"] == TARGET["cover_source"] and
            cover["status"] == "OFFICIAL_COMPILE_FAILED" and cover["execution"]["returncode"] == 1 and
            "object" not in cover and "axioms" not in cover, "original Cover failure retained")
    require(auth["status"] ==
            "AUTHENTICATED_ORIGINAL_SOURCE_PROCESS_DATA_PASS_COVER_OOM_NEW_DATA_OBJECT_CUSTODY_PENDING" and
            auth["original_result"] == BINDINGS["ORIGINAL_RESULT.json"] and
            auth["passed"] == 243 and auth["failed"] == [] and
            auth["successful_subjects"] == [data] and auth["failed_subjects"] == [cover] and
            auth["new_original_objects"] == [], "complete source/process authentication without reuse")
    require(result["restored_original_count"] == 57 and
            all(result[k] == 0 for k in ("old_source_compiles", "old_proof_replays",
                "accepted_original_recompiles", "native195_raw_objects_adopted")) and
            result["canonical_acceptance"] is False and result["ledger_changed"] is False,
            "unchanged original qualifications and no replay")
    original_run = records["ORIGINAL_RUN.json"]
    original_jobs = records["ORIGINAL_JOBS.json"]
    artifacts = records["ORIGINAL_ARTIFACT_METADATA.json"]
    require(artifacts["total_count"] == 1 and len(artifacts["artifacts"]) == 1,
            "single retained artifact")
    validate_live(original_run, artifacts["artifacts"][0])
    require(original_jobs["total_count"] == 1 and len(original_jobs["jobs"]) == 1,
            "single original job")
    job = original_jobs["jobs"][0]
    require(job["id"] == TARGET["job_id"] and job["run_id"] == TARGET["run_id"] and
            job["run_attempt"] == 1 and job["head_sha"] == TARGET["head_sha"] and
            job["status"] == "completed" and job["conclusion"] == "failure",
            "exact original failed job")
    expected_steps = {
        "Verify frozen files and run 37 synthetic controller cases": "success",
        "Restore57 exact original imports and verify two Head25 thirteen-cover sources": "failure",
        "Preserve all receipts, complete logs and original new outputs": "success"
    }
    for name, conclusion in expected_steps.items():
        selected = [step for step in job["steps"] if step["name"] == name]
        require(len(selected) == 1 and selected[0]["status"] == "completed" and
                selected[0]["conclusion"] == conclusion, "original step " + name)
    require(records["ORIGINAL_HANDOFF.json"]["authentication"] == BINDINGS["ORIGINAL_AUTHENTICATION.json"]
            and records["ORIGINAL_HANDOFF.json"]["artifact_requests"] == 0,
            "first artifact acquisition and complete original handoff")
    require(records["ORIGINAL_INPUTS.json"]["ready"] is True and
            records["ORIGINAL_INPUTS.json"]["required_synthetic_tests"] == 37,
            "original reviewed active inputs")
    return records


def validate_live(run, artifact):
    require(run["id"] == TARGET["run_id"] and run["run_attempt"] == 1 and
            run["head_sha"] == TARGET["head_sha"] and run["head_branch"] == TARGET["branch"] and
            run["path"] == TARGET["workflow"] and run["event"] == "push" and
            run["status"] == "completed" and run["conclusion"] == "failure",
            "exact completed original Head13 run")
    require(artifact["id"] == TARGET["artifact_id"] and
            artifact["name"] == TARGET["artifact_name"] and
            artifact["size_in_bytes"] == TARGET["archive_bytes"] and
            artifact["digest"] == "sha256:" + TARGET["archive_sha256"] and
            artifact["expired"] is False, "exact original artifact metadata")
    require(artifact["workflow_run"]["id"] == TARGET["run_id"] and
            artifact["workflow_run"]["head_sha"] == TARGET["head_sha"] and
            artifact["workflow_run"]["head_branch"] == TARGET["branch"],
            "artifact belongs to the exact original invocation")
    return True


def verify_archive(raw):
    require(isinstance(raw, bytes) and len(raw) == TARGET["archive_bytes"] and
            len(raw) <= LIMITS["maximum_log_bytes"], "exact archive byte length")
    require(hashlib.sha256(raw).hexdigest() == TARGET["archive_sha256"], "exact archive SHA256")
    return pin_bytes(raw)


def compress_archive(raw, path, deadline):
    require(time.monotonic() <= deadline, "archive compression start deadline")
    verify_archive(raw)
    compressed = gzip.compress(raw, compresslevel=6, mtime=0)
    require(time.monotonic() <= deadline and
            0 < len(compressed) <= LIMITS["maximum_compressed_archive_bytes"],
            "bounded complete archive compression")
    with path.open("xb") as handle:
        handle.write(compressed)
        handle.flush()
        os.fsync(handle.fileno())
    require(time.monotonic() <= deadline, "archive compression final deadline")
    return compressed


def retain_binary_parts(api, raw, prefix):
    parts = []
    for index, offset in enumerate(range(0, len(raw), LIMITS["binary_part_bytes"])):
        api.bound()
        chunk = raw[offset:offset + LIMITS["binary_part_bytes"]]
        name = prefix + "/part%04d.bin" % index
        pin = api.put_blob(chunk, name)
        parts.append({"index": index, "path": name, "offset": offset, **pin})
    require(sum(part["bytes"] for part in parts) == len(raw) and
            all(part["index"] == index and part["offset"] == index * LIMITS["binary_part_bytes"]
                for index, part in enumerate(parts)), "complete contiguous binary parts")
    api.bound()
    return {"whole": pin_bytes(raw), "parts": parts, "encoding": "RAW_BINARY_EXACT_CONTIGUOUS_PARTS"}


def read_members(raw, deadline):
    members = {}
    observations = []
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        entries = archive.infolist()
        require(len(entries) <= LIMITS["maximum_archive_entries"], "archive entry bound")
        require(len({entry.filename for entry in entries}) == len(entries), "unique archive paths")
        total = 0
        seen_objects = set()
        for entry in entries:
            require(time.monotonic() <= deadline, "archive inspection wall limit")
            name = entry.filename
            path = PurePosixPath(name)
            require(name and "\0" not in name and "\\" not in name and not path.is_absolute() and
                    all(part not in ("", ".", "..") for part in name.rstrip("/").split("/")) and
                    name.split("/")[0] in ALLOWED_ROOTS, "safe original archive path")
            kind = stat.S_IFMT(entry.external_attr >> 16)
            require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "no archive special file")
            require(not (entry.flag_bits & 1) and
                    entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    "unencrypted ordinary ZIP entry")
            if entry.is_dir():
                require(entry.file_size == 0, "empty archive directory")
                observations.append({"path": name, "directory": True})
                continue
            require(kind in (0, stat.S_IFREG) and
                    0 <= entry.file_size <= LIMITS["maximum_member_bytes"], "regular bounded member")
            total += entry.file_size
            require(total <= LIMITS["maximum_uncompressed_bytes"], "total uncompressed bound")
            row = {"path": name, "directory": False, "bytes": entry.file_size,
                   "compressed_bytes": entry.compress_size,
                   "compression": entry.compress_type, "CRC": entry.CRC,
                   "payload_read": False, "preserved_by_complete_archive": True}
            if name in ORIGINAL_OBJECT_PATHS:
                require(entry.file_size == TARGET["data_object"]["bytes"],
                        "reported original Data raw member length")
                seen_objects.add(name)
            if name in EXPECTED_SELECTED:
                require(entry.file_size <= LIMITS["maximum_selected_member_bytes"],
                        "selected metadata member bound")
                with archive.open(entry, "r") as handle:
                    data = handle.read(entry.file_size + 1)
                require(time.monotonic() <= deadline and len(data) == entry.file_size,
                        "complete bounded selected member")
                members[name] = data
                row.update(payload_read=True, pin=pin_bytes(data))
            observations.append(row)
        require(set(members) == set(EXPECTED_SELECTED), "all thirteen selected original members")
        require(seen_objects == set(ORIGINAL_OBJECT_PATHS), "both original raw copies remain archived")
    require(time.monotonic() <= deadline, "archive inspection final deadline")
    return members, observations


def validate_member_metadata(members, records):
    result = records["ORIGINAL_RESULT.json"]
    inputs = records["ORIGINAL_INPUTS.json"]
    verify_bytes(members[EVIDENCE_PREFIX + "/RESULT.json"], BINDINGS["ORIGINAL_RESULT.json"])
    require(strict_json(members[EVIDENCE_PREFIX + "/RESULT.json"]) == result,
            "byte-exact original final result")
    for row in result["subjects"]:
        prefix = EVIDENCE_PREFIX + "/subjects/" + row["module"] + "/"
        require(strict_json(members[prefix + "EXECUTION.json"]) == row and
                strict_json(members[prefix + "PROCESS.json"]) == row["execution"],
                "complete original subject and process records")
        for kind in ("stdout", "stderr"):
            verify_bytes(members[prefix + kind.upper() + ".txt"], row["execution"][kind])
    data = result["subjects"][0]
    envelope_raw = members[EVIDENCE_PREFIX + "/subjects/" + TARGET["data_module"] + "/ORIGINAL_OBJECT.json"]
    require(len(envelope_raw) == TARGET["envelope_bytes"], "reported original envelope byte length")
    envelope = strict_json(envelope_raw)
    require(set(envelope) == {"schema", "module", "source", "original_object", "encoding",
            "compressed_bytes", "compressed_sha256", "data", "execution", "old_object_recompiled",
            "canonical_acceptance", "inherited_research_distribution_qualification_preserved"},
            "complete original envelope fields")
    require(envelope["schema"] == "p196-cp114-original-official-object-v1" and
            envelope["module"] == TARGET["data_module"] and
            envelope["source"] == TARGET["data_source"] and
            envelope["original_object"] == TARGET["data_object"] and
            envelope["encoding"] == "gzip+base64" and
            envelope["execution"] == data["execution"], "original envelope source object process")
    require(envelope["old_object_recompiled"] is False and
            envelope["canonical_acceptance"] is False and
            envelope["inherited_research_distribution_qualification_preserved"] is True,
            "original envelope qualifications preserved")
    require(type(envelope["compressed_bytes"]) is int and
            0 < envelope["compressed_bytes"] <= LIMITS["maximum_git_blob_bytes"] and
            isinstance(envelope["data"], str) and
            len(envelope["data"]) == 4 * ((envelope["compressed_bytes"] + 2) // 3),
            "bounded canonical compressed payload declaration")
    compressed = base64.b64decode(envelope["data"], validate=True)
    require(base64.b64encode(compressed).decode("ascii") == envelope["data"] and
            len(compressed) == envelope["compressed_bytes"] and
            hashlib.sha256(compressed).hexdigest() == envelope["compressed_sha256"],
            "exact compressed payload without raw-object expansion")
    ast_record = strict_json(members[CONTROL_PREFIX + "/AST.json"])
    require(ast_record["schema"] == "p196-head25-thirteen-cover-two-hosted-ast-preflight-v1" and
            ast_record["status"] == "EXACT_TWO_FROZEN_PYTHON_SOURCES_PARSED" and
            ast_record["metadata_files"] == len(inputs["staged_metadata_bindings"]) and
            ast_record["controller_invocations"] == 0 and ast_record["lean_invocations"] == 0,
            "original AST preflight receipt")
    require(ast_record["records"] == [
        {"filename": filename, "bytes": inputs[field]["bytes"], "sha256": inputs[field]["sha256"]}
        for filename, field in (("controller.py", "controller"), ("tests.py", "tests"))],
        "exact original parsed Python files")
    fixtures = strict_json(members[FIXTURE_PREFIX + "/RESULT.json"])
    require(fixtures["schema"] == "p196-cp114-synthetic-controller-fixtures-v1" and
            fixtures["status"] == "PASS" and fixtures["tests_run"] == fixtures["required_tests"] == 37 and
            fixtures["failures"] == fixtures["errors"] == fixtures["skipped"] == [],
            "original complete fixed37 success")
    require(fixtures["controller"] == inputs["controller"] and fixtures["tests"] == inputs["tests"] and
            fixtures["restoration"] == inputs["restoration"] and
            all(fixtures[k] == 0 for k in ("original_payloads_read", "original_archives_opened",
                                           "network_requests", "Lean_invocations")),
            "original fixture identities and no real payload action")
    outer = strict_json(members[CONTROL_PREFIX + "/PROCESS.json"])
    require(outer["schema"] == "p196-cp114-outer-controller-process-v1" and
            outer["run_id"] == str(TARGET["run_id"]) and outer["run_attempt"] == "1" and
            outer["returncode"] == 1 and outer["stdout_tee_returncode"] == 0 and
            outer["wall_limit_minutes"] == 185 and outer["kill_grace_seconds"] == 15 and
            0 <= outer["elapsed_seconds"] <= 185 * 60, "original outer failure and preserved output")
    return {"original_result_exact": True, "original_subjects_exact": 2,
            "original_processes_exact": 2, "original_stdout_stderr_exact": 4,
            "original_AST_and_fixed37_exact": True, "original_outer_failure_preserved": True,
            "envelope": pin_bytes(envelope_raw), "compressed": pin_bytes(compressed),
            "Data_source": TARGET["data_source"], "Data_object_declared": TARGET["data_object"],
            "raw_object_gzip_decodes": 0, "raw_identity_verified": False,
            "object_installations": 0, "object_reusable": False}, compressed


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
        metadata = {prefix + "/actions/runs/" + str(TARGET["run_id"]),
                    prefix + "/actions/artifacts/" + str(TARGET["artifact_id"])}
        archive_path = prefix + "/actions/artifacts/" + str(TARGET["artifact_id"]) + "/zip"
        blob_prefix = prefix + "/git/blobs/"
        allowed = (method == "GET" and path in metadata) or (
            method == "POST" and path == prefix + "/git/blobs") or (
            method == "GET" and path.startswith(blob_prefix) and
            path[len(blob_prefix):] in self.expected_blobs)
        if method == "GET" and path == archive_path:
            require(self.archive_requests == 0, "single original Head13 artifact request")
            self.archive_requests = 1
            allowed = True
        require(allowed, "confined existing archive and Git blob endpoints")
        require((method == "POST") == (body is not None), "fixed request body policy")
        row = self.record({"method": method, "api_path": path, "kind": label,
                           "retry_count": 0, "status": "RESPONSE_PENDING"})
        request = urllib.request.Request("https://api.github.com" + path, data=body, method=method,
            headers={"Accept": "application/vnd.github+json", "Authorization": "Bearer " + self.token,
                     "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-head13-data-artifact-custody",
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
            response = self.request("GET", endpoint, "ORIGINAL_HEAD13_ARTIFACT_TRANSFER_ORDINAL1")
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
        row = self.record({"kind": "ORIGINAL_HEAD13_ARTIFACT_SIGNED_STORAGE",
                           "retry_count": 0, "authorization_forwarded": False,
                           "status": "RESPONSE_PENDING"})
        request = urllib.request.Request(location, headers={
            "Accept-Encoding": "identity", "User-Agent": "p196-head13-data-artifact-custody"})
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
        require(isinstance(data, bytes) and len(data) <= LIMITS["maximum_git_blob_bytes"],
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


def retain_members(api, members, observations, archive_record, metadata_checks, compressed,
                   activation, output):
    retained = []
    envelope_path = EVIDENCE_PREFIX + "/subjects/" + TARGET["data_module"] + "/ORIGINAL_OBJECT.json"
    envelope_parts = []
    for name in sorted(members):
        if name == envelope_path:
            raw = members[name]
            for index, part in enumerate(split_utf8(raw)):
                logical = "data_envelope_parts/part%04d.json.txt" % index
                pin = api.put_blob(part["data"], logical)
                envelope_parts.append({"index": index, "path": logical,
                                       "offset": part["offset"], **pin})
            require(sum(part["bytes"] for part in envelope_parts) == len(raw),
                    "complete exact envelope partition")
            retained.append({"path": name, **pin_bytes(raw), "whole_git_blob_created": False,
                             "transport": "EXACT_UTF8_PARTS", "parts": envelope_parts,
                             "remote_full_readback": all(part["remote_full_readback"]
                                                        for part in envelope_parts)})
        else:
            pin = api.put_blob(members[name], "selected/" + name)
            retained.append({"path": name, **pin})
    gzip_pin = api.put_blob(compressed, "data_original/ORIGINAL.olean.gz")
    require(gzip_pin["bytes"] == metadata_checks["compressed"]["bytes"] and
            gzip_pin["sha256"] == metadata_checks["compressed"]["sha256"] and
            gzip_pin["git_blob"] == metadata_checks["compressed"]["git_blob"],
            "retained original Data compressed identity")
    api.bound()
    manifest = {
        "schema": "p196-head13-data-original-artifact-custody-manifest-v1",
        "status": "EXACT_ORIGINAL_ARCHIVE_AND_DATA_COMPRESSED_BYTES_RETAINED_RAW_PENDING",
        "repository": REPOSITORY, "activation": activation, "target": TARGET,
        "original_archive": archive_record, "archive_entries": observations,
        "selected_members": retained, "selected_member_count": len(retained),
        "original_envelope": metadata_checks["envelope"], "envelope_parts": envelope_parts,
        "compressed_original_object": gzip_pin, "source": TARGET["data_source"],
        "raw_object_declared": TARGET["data_object"], "metadata_checks": metadata_checks,
        "original_job_log_endpoint_requests": 0, "original_artifact_acquisitions": api.archive_requests,
        "prior_artifact_acquisitions": 0, "current_transfer_ordinal": 1, "automatic_retries": 0,
        "native_subject_invocations": 0, "Lean_invocations": 0, "raw_object_gzip_decodes": 0,
        "raw_object_identity_verified": False, "object_installations": 0, "object_reusable": False,
        "canonical_acceptance": False, "ledger_adoption": False, "Git_ref_changes": 0,
        "whole_original_archive_preserved_losslessly": True,
        "unselected_archive_members_not_inflated": True,
        "publications_are_unreferenced_content_addressed_blobs_only": True,
        "network_requests_before_manifest_publication": len(HTTP_READS)
    }
    manifest_raw = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    require(len(manifest_raw) <= 524288, "bounded complete custody manifest")
    (output / "CUSTODY_MANIFEST.json").write_bytes(manifest_raw)
    manifest_pin = api.put_blob(manifest_raw, "CUSTODY_MANIFEST.json")
    return manifest, manifest_pin


def main():
    controller_deadline = time.monotonic() + LIMITS["controller_wall_seconds"]
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    output = Path(os.environ["RUNNER_TEMP"]) / "p196-head13-data-artifact-custody-evidence"
    require(not output.exists(), "existing custody output refused")
    output.mkdir(parents=True)
    archive_path = output / "ORIGINAL_ARCHIVE.zip"
    compressed_archive_path = output / "ORIGINAL_ARCHIVE.zip.gz"
    result = {
        "schema": "p196-head13-data-original-artifact-custody-result-v1", "status": "STARTED",
        "target": TARGET, "archive_acquisition_started": False, "archive_download_complete": False,
        "archive_identity_verified": False, "original_job_log_endpoint_requests": 0,
        "prior_original_artifact_acquisitions": 0, "current_original_artifact_acquisitions": 0,
        "current_archive_transfer_ordinal": 1, "automatic_retries": 0,
        "native_subject_invocations": 0, "Lean_invocations": 0,
        "raw_object_gzip_decodes": 0, "raw_object_identity_verified": False,
        "object_installations": 0, "object_reusable": False,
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
        phase = "AUTHENTICATE_EXISTING_ORIGINAL_HEAD13_ARTIFACT"
        run_raw, run = api.json_request("GET", "/repos/" + REPOSITORY + "/actions/runs/" +
                                       str(TARGET["run_id"]), "ORIGINAL_RUN_METADATA")
        artifact_raw, artifact = api.json_request("GET", "/repos/" + REPOSITORY + "/actions/artifacts/" +
                                                  str(TARGET["artifact_id"]), "ORIGINAL_ARTIFACT_METADATA")
        validate_live(run, artifact)
        (output / "LIVE_ORIGINAL_RUN.json").write_bytes(run_raw)
        (output / "LIVE_ORIGINAL_ARTIFACT_METADATA.json").write_bytes(artifact_raw)
        phase = "ONE_ORIGINAL_ARTIFACT_TRANSFER"
        latch = {"schema": "p196-head13-original-artifact-transfer-latch-v1",
                 "target": TARGET, "current_transfer_ordinal": 1, "current_request_limit": 1,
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
                "stable complete original archive and initial hash deadline")
        result["archive_identity_verified"] = True
        phase = "RETAIN_WHOLE_ORIGINAL_ARCHIVE_BEFORE_MEMBER_INTERPRETATION"
        compression_deadline = min(controller_deadline,
                                   time.monotonic() + LIMITS["archive_compression_wall_seconds"])
        archive_gzip = compress_archive(archive_bytes, compressed_archive_path, compression_deadline)
        compressed_parts = retain_binary_parts(api, archive_gzip, "original_archive_gzip_parts")
        archive_record = {
            "schema": "p196-lossless-original-artifact-gzip-parts-v1",
            "original": archive_pin, "original_artifact": TARGET["artifact_id"],
            "encoding": "gzip+exact-binary-parts", "compressed": compressed_parts,
            "whole_original_git_blob_created": False, "whole_compressed_git_blob_created": False,
            "all_parts_remote_full_readback": True,
            "raw_object_gzip_decodes": 0, "object_installations": 0
        }
        archive_record_raw = (json.dumps(archive_record, indent=2, sort_keys=True) + "\n").encode()
        (output / "ORIGINAL_ARCHIVE_CUSTODY.json").write_bytes(archive_record_raw)
        archive_record_pin = api.put_blob(archive_record_raw, "ORIGINAL_ARCHIVE_CUSTODY.json")
        result["original_archive_custody"] = archive_record_pin
        result["original_archive"] = archive_record
        atomic_json(output / "RESULT.json", result)
        phase = "VALIDATE_SELECTED_ORIGINAL_METADATA_AND_DATA_ENVELOPE"
        inspection_deadline = min(controller_deadline, time.monotonic() + LIMITS["hash_wall_seconds"])
        members, observations = read_members(archive_bytes, inspection_deadline)
        metadata_checks, compressed = validate_member_metadata(members, records)
        require(time.monotonic() <= inspection_deadline, "selected metadata final deadline")
        result["archive_member_count"] = len(observations)
        result["selected_member_count"] = len(members)
        result["original_metadata_checks"] = metadata_checks
        phase = "RETAIN_DATA_GZIP_AND_COMPLETE_ENVELOPE_PARTS"
        manifest, manifest_pin = retain_members(api, members, observations, archive_record,
            metadata_checks, compressed, result["activation"], output)
        result["custody_manifest"] = manifest_pin
        result["compressed_original_object"] = manifest["compressed_original_object"]
        result["original_envelope"] = manifest["original_envelope"]
        result["original_envelope_parts"] = len(manifest["envelope_parts"])
        api.bound()
        result["status"] = "COMPLETE_ORIGINAL_ARTIFACT_AND_DATA_GZIP_RETAINED_RAW_PENDING"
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
        result["current_original_artifact_acquisitions"] = 0 if api is None else api.archive_requests
        result["Git_blob_publications"] = [] if api is None else api.blob_rows
        result["http_request_count"] = len(HTTP_READS)
        result["custody_run_id"] = os.environ.get("GITHUB_RUN_ID")
        result["custody_run_attempt"] = os.environ.get("GITHUB_RUN_ATTEMPT")
        result["deadline_policy"] = {
            "cooperative_seconds": LIMITS["controller_wall_seconds"],
            "scope": "Whole main through final archive hash and receipt writes and serialization.",
            "archive_hash_seconds_per_pass": LIMITS["hash_wall_seconds"],
            "archive_compression_seconds": LIMITS["archive_compression_wall_seconds"],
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
        print("P196_HEAD13_DATA_ARTIFACT_CUSTODY_RESULT_BASE64=" + encoded, flush=True)
    return exit_code



if __name__ == "__main__":
    sys.exit(main())
