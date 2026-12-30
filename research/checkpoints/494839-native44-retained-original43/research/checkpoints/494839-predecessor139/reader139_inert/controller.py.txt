#!/usr/bin/env python3
"""Acquire one original artifact and preserve exactly 139 missing original envelopes."""
import base64
import datetime
import gzip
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

ROOT = Path(__file__).resolve().parent
OUT = None
CFG = {}
PLAN = {}
BINDINGS = {}
STATE = {}
OWNED_OUTPUT = False
DEADLINE = None
LAST_POST = 0.0
API_CALLS = []
TREE_CACHE = {}
LOG_BYTES = 0
MARKER = "P196_NATIVE218_OBJECT_CUSTODY_RECORD="
REPOSITORY = "taco-jpg/p196-algorithm"
READER_BRANCH = "ci/494839-native218-object-intake-51930360004"
WORKFLOW = ".github/workflows/p196_native218_object_intake_51930360004.yml"
PUBLICATION_BRANCH = "research/494839-z4579-phase27-objects-51930360004"
PUBLICATION_PARENT = "013ff580ee690bff84e5487c935193a054ea9f02"
PUBLICATION_PARENT_TREE = "cdc9440f5805568a04a12ec257265b3fb15c7fd4"
PUBLICATION_PREFIX = "research/checkpoints/494839-z4579-phase27-source-verification/evidence/51930360004/artifact-selected139"
PRIORITY_MODULE = "P196.W20ScalarT240.Terminal20TwelvePhase27Guard"
LIMITS = {
    "wall_seconds": 2700, "address_space_bytes": 6442450944, "cpu_seconds": 600,
    "archive_bytes": 805306368, "zip_members": 8192,
    "total_declared_uncompressed_bytes": 2147483648, "member_bytes": 67108864,
    "envelope_bytes": 33554432, "total_selected_envelope_bytes": 134217728,
    "raw_object_bytes": 67108864, "http_json_bytes": 50331648,
    "base64_log_bytes": 16777216, "part_bytes": 131072, "write_pacing_seconds": 1.1,
}
ORIGINAL = {
    "run_id": 51930360004, "job_id": 160557728687, "attempt": 1,
    "head_sha": "0cb3e542951f624aca802c853393e52693504dbe",
    "branch": "ci/494839-z4579-phase27-source-verification",
    "workflow": ".github/workflows/p196_z4579_phase27_source_verification.yml",
    "artifact_id": 17909489028,
    "artifact_name": "p196-z4579-phase27-source-51930360004-1",
    "artifact_bytes": 777785193,
    "artifact_sha256": "fc347929708c4a4f0b662c4cd1dcfccd7116a449418403bf629036526b60f248",
}
ENVELOPE_FIELDS = {
    "schema", "module", "source", "original_object", "encoding", "compressed_bytes",
    "compressed_sha256", "data", "execution", "old_object_recompiled",
    "canonical_acceptance", "inherited_research_distribution_qualification_preserved",
}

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
    return json.loads(raw, object_pairs_hook=pairs)

def pin_bytes(data):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
    }

def verify_bytes(data, expected, label):
    actual = pin_bytes(data)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            require(actual[key] == expected[key], label + ": " + key + " mismatch")
    return actual

def bounded_gzip(data, expected):
    with gzip.GzipFile(fileobj=io.BytesIO(data), mode="rb") as stream:
        raw = stream.read(expected["bytes"] + 1)
        require(len(raw) == expected["bytes"], "gzip output size mismatch")
        require(stream.read(1) == b"", "gzip output overflow")
    verify_bytes(raw, expected, "decompressed original")
    return raw

def full_pin(value):
    require(isinstance(value, dict) and set(value) == {"git_blob", "bytes", "sha256"},
            "exact three-field identity")
    require(type(value["bytes"]) is int and value["bytes"] >= 0, "identity size")
    require(isinstance(value["git_blob"], str) and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]),
            "Git object identity")
    require(isinstance(value["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", value["sha256"]),
            "SHA256 identity")
    return value

def dump(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def deadline():
    require(DEADLINE is None or time.monotonic() < DEADLINE, "controller wall deadline")

def relative(name):
    require(isinstance(name, str) and 0 < len(name) <= 700, "path length")
    require("\\" not in name and "\0" not in name and ":" not in name, "path characters")
    require(not name.startswith("/") and not name.endswith("/"), "regular relative path")
    require(all(part not in ("", ".", "..") for part in name.split("/")), "path traversal")
    require(str(PurePosixPath(name)) == name, "path normalization")
    return name

def output_path(name):
    relative(name)
    require(OUT is not None, "output not initialized")
    path = OUT.joinpath(*name.split("/"))
    require(path.resolve().is_relative_to(OUT.resolve()), "confined output")
    return path

def write_new(name, data):
    path = output_path(name)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    require(pin_bytes(path.read_bytes()) == pin_bytes(data), "saved output readback")
    return pin_bytes(data)

def save_json(name, value):
    path = output_path(name)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = dump(value)
    temporary = path.with_name(path.name + ".pending")
    with temporary.open("wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)
    return raw

def save_state(status=None):
    if status is not None:
        STATE["status"] = status
    STATE["api_call_count"] = len(API_CALLS)
    STATE["api_calls"] = list(API_CALLS)
    return save_json("ACQUISITION.json", STATE)

def emit(kind, name, data):
    global LOG_BYTES
    require(len(data) <= LIMITS["part_bytes"], "log part bound")
    record = {"kind": kind, "name": name, "pin": pin_bytes(data),
              "base64": base64.b64encode(data).decode("ascii")}
    line = MARKER + json.dumps(record, sort_keys=True, separators=(",", ":"))
    LOG_BYTES += len(line.encode()) + 1
    require(LOG_BYTES <= LIMITS["base64_log_bytes"], "complete log bound")
    print(line, flush=True)

def emit_parts(kind, name, data):
    parts = []
    for offset in range(0, max(1, len(data)), LIMITS["part_bytes"]):
        raw = data[offset:offset + LIMITS["part_bytes"]]
        number = len(parts)
        emit(kind + "-part", name + "/" + str(number).zfill(4), raw)
        parts.append({"number": number, "offset": offset, **pin_bytes(raw)})
    descriptor = dump({"kind": kind, "name": name, "whole": pin_bytes(data), "parts": parts})
    emit("complete-parts-descriptor", name, descriptor)
    return {"whole": pin_bytes(data), "parts": parts}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("unexpected metadata redirect")

class ArtifactRedirect(urllib.request.HTTPRedirectHandler):
    def __init__(self):
        super().__init__()
        self.count = 0

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        self.count += 1
        parsed = urllib.parse.urlparse(newurl)
        host = (parsed.hostname or "").lower()
        allowed = (host == "api.github.com" or host.endswith(".blob.core.windows.net")
                   or host.endswith(".actions.githubusercontent.com")
                   or host.endswith(".s3.amazonaws.com")
                   or host.endswith(".githubusercontent.com"))
        require(self.count <= 3 and parsed.scheme == "https" and allowed
                and parsed.username is None and parsed.password is None,
                "artifact redirect boundary")
        return urllib.request.Request(newurl, headers={"User-Agent": "p196-original-object-custody",
                                                       "Accept": "application/octet-stream"})

def api_json(path, method="GET", body=None, absent_ok=False):
    global LAST_POST
    deadline()
    require(path.startswith("/") and "://" not in path and "\n" not in path, "API path")
    read_ok = (
        re.fullmatch(r"/git/(?:commits|trees|blobs)/[0-9a-f]{40}", path) is not None
        or path in {"/git/ref/heads/" + READER_BRANCH,
                    "/git/ref/heads/" + PUBLICATION_BRANCH}
        or path in {"/actions/runs/" + str(ORIGINAL["run_id"]),
                    "/actions/jobs/" + str(ORIGINAL["job_id"]),
                    "/actions/artifacts/" + str(ORIGINAL["artifact_id"])}
        or path == "/actions/workflows/" + WORKFLOW.rsplit("/", 1)[-1] + "/runs?branch="
                    + urllib.parse.quote(READER_BRANCH, safe="") + "&event=push&per_page=100")
    write_ok = path in {"/git/blobs", "/git/trees", "/git/commits", "/git/refs"}
    require((method == "GET" and body is None and read_ok)
            or (method == "POST" and isinstance(body, dict) and write_ok), "API operation scope")
    require(not absent_ok or (method == "GET" and path == "/git/ref/heads/" + PUBLICATION_BRANCH),
            "only the new evidence ref may be absent")
    if method == "POST":
        wait = LIMITS["write_pacing_seconds"] - (time.monotonic() - LAST_POST)
        if wait > 0:
            time.sleep(wait)
        deadline()
        LAST_POST = time.monotonic()
    require(len(API_CALLS) < 600, "API request count bound")
    row = {"number": len(API_CALLS) + 1, "method": method, "path": path, "status": "REQUEST_STARTED"}
    API_CALLS.append(row)
    save_state()
    raw = None if body is None else json.dumps(body, separators=(",", ":")).encode()
    headers = {"Authorization": "Bearer " + os.environ["GH_TOKEN"],
               "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
               "User-Agent": "p196-original-object-custody"}
    if raw is not None:
        headers["Content-Type"] = "application/json"
    request = urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + path,
                                     data=raw, headers=headers, method=method)
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=60) as response:
            require(response.status == (201 if method == "POST" else 200), "unexpected API status")
            data = response.read(LIMITS["http_json_bytes"] + 1)
            require(len(data) <= LIMITS["http_json_bytes"], "API response size")
            row.update(status="RESPONSE_RECEIVED", http_status=response.status, response=pin_bytes(data))
            save_state()
            deadline()
            return strict_json(data)
    except urllib.error.HTTPError as exc:
        row.update(status="HTTP_ERROR", http_status=exc.code)
        save_state()
        if absent_ok and exc.code == 404:
            return None
        raise RuntimeError("GitHub HTTP status " + str(exc.code) + "; no automatic retry") from None
    except urllib.error.URLError:
        row["status"] = "TRANSPORT_OUTCOME_UNKNOWN"
        save_state()
        raise RuntimeError("GitHub transport outcome unknown; no automatic retry") from None

def git_blob_publish(data):
    require(len(data) <= LIMITS["envelope_bytes"], "published blob size")
    identity = pin_bytes(data)
    created = api_json("/git/blobs", "POST",
                       {"content": base64.b64encode(data).decode("ascii"), "encoding": "base64"})
    require(created.get("sha") == identity["git_blob"], "created blob identity")
    back = api_json("/git/blobs/" + identity["git_blob"])
    require(back.get("sha") == identity["git_blob"] and back.get("size") == len(data)
            and back.get("encoding") == "base64", "blob readback metadata")
    encoded = back.get("content")
    require(isinstance(encoded, str) and len(encoded) <= LIMITS["http_json_bytes"], "blob content bound")
    compact = re.sub(r"[ \t\r\n]", "", encoded)
    copied = base64.b64decode(compact, validate=True)
    require(base64.b64encode(copied).decode("ascii") == compact and pin_bytes(copied) == identity,
            "complete blob byte readback")
    return identity

def git_tree(sha):
    require(re.fullmatch(r"[0-9a-f]{40}", sha) is not None, "tree identity syntax")
    if sha in TREE_CACHE:
        return TREE_CACHE[sha]
    value = api_json("/git/trees/" + sha)
    require(value.get("sha") == sha and value.get("truncated") is False, "complete raw tree")
    entries = value.get("tree")
    require(isinstance(entries, list) and len(entries) <= 100000, "tree entry count")
    names = [row["path"] for row in entries]
    require(len(names) == len(set(names)), "duplicate tree entries")
    require(all(isinstance(name, str) and "/" not in name and name not in ("", ".", "..")
                for name in names), "raw tree entry path")
    result = {row["path"]: row for row in entries}
    TREE_CACHE[sha] = result
    return result

def check_tree_delta(before, after, expected):
    require(len(expected) == len({row["path"] for row in expected}), "duplicate expected path")
    by_path = {row["path"]: row for row in expected}
    changes, walks = [], []
    def walk(old, new, prefix):
        if old == new:
            return
        require(len(walks) < 64, "changed tree count")
        left = {} if old is None else git_tree(old)
        right = git_tree(new)
        walks.append({"prefix": prefix, "before": old, "after": new})
        for name in sorted(set(left) | set(right)):
            a, b = left.get(name), right.get(name)
            path = prefix + name
            if a is not None and b is not None and all(a.get(k) == b.get(k) for k in ("sha", "type", "mode")):
                continue
            if b is not None and b["type"] == "tree" and (a is None or a["type"] == "tree"):
                require(b["mode"] == "040000" and any(p.startswith(path + "/") for p in by_path),
                        "unexpected changed directory")
                walk(None if a is None else a["sha"], b["sha"], path + "/")
                continue
            row = by_path.get(path)
            status = "added" if a is None else "removed" if b is None else "modified"
            require(row is not None and row["status"] == status and b is not None
                    and b["type"] == "blob" and b["mode"] == "100644"
                    and b["sha"] == row["git_blob"] and b["size"] == row["bytes"],
                    "unexpected changed leaf")
            if a is not None:
                require(row.get("before_git_blob") == a["sha"], "old leaf identity")
            changes.append({"path": path, "status": status, "before": a, "after": b})
    walk(before, after, "")
    require(len(changes) == len(expected) and {row["path"] for row in changes} == set(by_path),
            "complete exact changed path set")
    return {"walks": walks, "changes": changes}

def require_absent_prefix(tree, prefix):
    parts = relative(prefix).split("/")
    current = tree
    for number, name in enumerate(parts):
        entry = git_tree(current).get(name)
        if entry is None:
            return
        require(entry["type"] == "tree" and number < len(parts) - 1,
                "evidence prefix already exists")
        current = entry["sha"]
    raise RuntimeError("evidence prefix already exists")

def validate_context():
    require(CFG["schema"] == "p196-native218-missing139-custody-inputs-v1", "configuration schema")
    require(CFG["ready"] is True, "inert configuration")
    require(CFG["repository"] == REPOSITORY and CFG["branch"] == READER_BRANCH
            and CFG["workflow"] == WORKFLOW, "fixed reader scope")
    require(CFG["original"] == ORIGINAL and CFG["limits"] == LIMITS, "fixed original and limits")
    require(CFG["publication"] == {
        "branch": PUBLICATION_BRANCH, "parent": PUBLICATION_PARENT,
        "parent_tree": PUBLICATION_PARENT_TREE, "owned_prefix": PUBLICATION_PREFIX,
        "original_envelopes": 139, "priority_raw_objects": 1, "priority_module": PRIORITY_MODULE,
        "create_once": True, "skip_ci": True}, "fixed publication boundary")
    require(CFG["ownership"] == {"original_artifact_acquisitions_before_activation": 0,
            "original_job_log_requests_before_activation": 1,
            "first_artifact_intake_owner": "runtime_setup"}, "original acquisition ownership")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "repository environment")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "push event only")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + READER_BRANCH, "reserved reader ref")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "reader rerun refused")
    require(os.environ.get("GITHUB_WORKFLOW_REF") ==
            REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + READER_BRANCH, "workflow environment")
    require(os.environ.get("GITHUB_RUN_ID", "").isdigit()
            and int(os.environ["GITHUB_RUN_ID"]) != ORIGINAL["run_id"], "separate custody run")
    require(re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")) is not None,
            "activation identity")
    require(bool(os.environ.get("GH_TOKEN")), "scoped GitHub token absent")
    require(pin_bytes(Path(__file__).read_bytes()) == full_pin(CFG["controller"]), "controller bytes")
    require(pin_bytes((ROOT / "tests.py").read_bytes()) == full_pin(CFG["tests"]), "fixture bytes")
    require(CFG["required_synthetic_tests"] == 20, "fixed synthetic case count")
    expected_names = {
        "SELECTION.json", "ORIGINAL_RESULT.json", "ORIGINAL_RESTORATION.json",
        "INLINE_AUTHENTICATION.json", "INLINE_OUTCOME_AUTHENTICATION.json",
        "INLINE_RECORDS.json", "INLINE_RETENTION.json", "INLINE_PUBLICATION.json",
        "ORIGINAL_INPUTS.json", "ORIGINAL_WORKFLOW.yml.txt",
    }
    require(set(CFG["bindings"]) == expected_names, "exact local authentication inputs")
    for name in sorted(expected_names):
        raw = (ROOT / name).read_bytes()
        require(pin_bytes(raw) == full_pin(CFG["bindings"][name]), "bound input bytes: " + name)
        BINDINGS[name] = raw if name.endswith(".txt") else strict_json(raw)
    require(CFG["workflow_shape_sha256"] == hashlib.sha256(
        (Path(os.environ["GITHUB_WORKSPACE"]) / WORKFLOW).read_bytes().replace(
            hashlib.sha256((ROOT / "INPUTS.json").read_bytes()).hexdigest().encode(),
            b"INPUTS_SHA256_PLACEHOLDER")).hexdigest(), "frozen normalized workflow shape")

def authenticate_activation():
    head = os.environ["GITHUB_SHA"]
    current = api_json("/git/commits/" + head)
    require(current.get("sha") == head and len(current["parents"]) == 1, "activation commit")
    inert_id = current["parents"][0]["sha"]
    inert = api_json("/git/commits/" + inert_id)
    require(inert.get("sha") == inert_id and len(inert["parents"]) == 1, "inert parent")
    stage = CFG["source_stage"]
    require(set(stage) == {"commit", "tree", "sole_parent"} and stage["sole_parent"] == PUBLICATION_PARENT
            and inert["parents"][0]["sha"] == stage["commit"], "source-stage ancestry")
    source = api_json("/git/commits/" + stage["commit"])
    require(source["sha"] == stage["commit"] and source["tree"]["sha"] == stage["tree"]
            and len(source["parents"]) == 1 and source["parents"][0]["sha"] == PUBLICATION_PARENT,
            "immutable source stage")
    raw = (ROOT / "INPUTS.json").read_bytes()
    require(raw.count(b'"ready": true') == 1, "single activation ready literal")
    old_raw = raw.replace(b'"ready": true', b'"ready": false', 1)
    workflow_raw = (Path(os.environ["GITHUB_WORKSPACE"]) / WORKFLOW).read_bytes()
    active_hash = hashlib.sha256(raw).hexdigest().encode()
    require(workflow_raw.count(active_hash) == 1, "single bootstrap digest")
    old_workflow = workflow_raw.replace(active_hash, hashlib.sha256(old_raw).hexdigest().encode(), 1)
    relative_root = ROOT.resolve().relative_to(Path(os.environ["GITHUB_WORKSPACE"]).resolve()).as_posix()
    expected = [
        {"path": relative_root + "/INPUTS.json", "status": "modified", **pin_bytes(raw),
         "before_git_blob": pin_bytes(old_raw)["git_blob"]},
        {"path": WORKFLOW, "status": "modified", **pin_bytes(workflow_raw),
         "before_git_blob": pin_bytes(old_workflow)["git_blob"]},
    ]
    boundary = check_tree_delta(inert["tree"]["sha"], current["tree"]["sha"], expected)
    require(api_json("/git/ref/heads/" + READER_BRANCH)["object"]["sha"] == head, "reader ref lease")
    parent = api_json("/git/commits/" + PUBLICATION_PARENT)
    require(parent["sha"] == PUBLICATION_PARENT and parent["tree"]["sha"] == PUBLICATION_PARENT_TREE
            and len(parent["parents"]) == 1
            and parent["parents"][0]["sha"] == ORIGINAL["head_sha"], "original inline custody parent")
    require_absent_prefix(PUBLICATION_PARENT_TREE, PUBLICATION_PREFIX)
    require(api_json("/git/ref/heads/" + PUBLICATION_BRANCH, absent_ok=True) is None,
            "evidence ref already exists before acquisition")
    value = {"schema": "p196-native218-custody-activation-boundary-v1",
        "activation": head, "inert_parent": inert_id, "source_stage": stage,
        "publication_parent": PUBLICATION_PARENT, "publication_parent_tree": PUBLICATION_PARENT_TREE,
        "exact_activation_delta": boundary, "new_evidence_ref_observed_absent": True}
    save_json("ACTIVATION_BOUNDARY.json", value)
    return value

def authenticate_metadata():
    path = "/actions/workflows/" + WORKFLOW.rsplit("/", 1)[-1] + "/runs?branch="
    path += urllib.parse.quote(READER_BRANCH, safe="") + "&event=push&per_page=100"
    readers = api_json(path)
    save_json("READER_RUNS.json", readers)
    require(readers["total_count"] == 1 and len(readers["workflow_runs"]) == 1,
            "prior reader run exists")
    reader = readers["workflow_runs"][0]
    require(str(reader["id"]) == os.environ["GITHUB_RUN_ID"] and reader["run_attempt"] == 1
            and reader["head_sha"] == os.environ["GITHUB_SHA"], "sole original reader run")
    run = api_json("/actions/runs/" + str(ORIGINAL["run_id"]))
    save_json("ORIGINAL_RUN.json", run)
    require(run["id"] == ORIGINAL["run_id"] and run["run_attempt"] == 1
            and run["head_sha"] == ORIGINAL["head_sha"] and run["head_branch"] == ORIGINAL["branch"]
            and run["path"] == ORIGINAL["workflow"] and run["status"] == "completed"
            and run["conclusion"] == "failure", "original completed run")
    job = api_json("/actions/jobs/" + str(ORIGINAL["job_id"]))
    save_json("ORIGINAL_JOB.json", job)
    require(job["id"] == ORIGINAL["job_id"] and job["run_id"] == ORIGINAL["run_id"]
            and job["status"] == "completed" and job["conclusion"] == "failure", "original completed job")
    steps = {row["name"]: row for row in job["steps"]}
    expected = {
        "Verify frozen files and run 37 synthetic controller cases": "success",
        "Restore exact original imports and verify only the 218 frozen z4, z5, z7, z9 and Phase27 subjects": "failure",
        "Preserve all receipts, complete logs and original new outputs": "success",
    }
    require(all(steps.get(name, {}).get("conclusion") == status for name, status in expected.items()),
            "original fixture/controller/upload outcomes")
    artifact = api_json("/actions/artifacts/" + str(ORIGINAL["artifact_id"]))
    save_json("ORIGINAL_ARTIFACT.json", artifact)
    require(artifact["id"] == ORIGINAL["artifact_id"] and artifact["name"] == ORIGINAL["artifact_name"]
            and artifact["size_in_bytes"] == ORIGINAL["artifact_bytes"] and artifact["expired"] is False
            and artifact["digest"] == "sha256:" + ORIGINAL["artifact_sha256"], "original artifact identity")
    require(artifact["workflow_run"]["id"] == ORIGINAL["run_id"]
            and artifact["workflow_run"]["head_sha"] == ORIGINAL["head_sha"], "original artifact provenance")

def stream_file_pin(path, expected_bytes):
    digest = hashlib.sha256()
    git_digest = hashlib.sha1(b"blob " + str(expected_bytes).encode() + b"\0")
    total = 0
    with path.open("rb") as stream:
        while True:
            deadline()
            block = stream.read(1024 * 1024)
            if not block:
                break
            total += len(block)
            require(total <= expected_bytes, "retained archive grew")
            digest.update(block)
            git_digest.update(block)
    require(total == expected_bytes, "retained archive size")
    return {"git_blob": git_digest.hexdigest(), "bytes": total, "sha256": digest.hexdigest()}

def acquire_once():
    require(STATE["original_artifact_acquisitions"] == 0, "second original acquisition refused")
    latch = dump({"schema": "p196-native218-original-artifact-acquisition-latch-v1",
                  "original": ORIGINAL, "reader_run_id": os.environ["GITHUB_RUN_ID"],
                  "reader_head": os.environ["GITHUB_SHA"], "original_artifact_acquisitions": 1})
    write_new("ORIGINAL_ACQUISITION_LATCH.json", latch)
    STATE["original_artifact_acquisitions"] = 1
    STATE["download_bytes_observed"] = 0
    emit("original-acquisition-started", "ORIGINAL_ACQUISITION_LATCH.json", latch)
    save_state("ORIGINAL_DOWNLOAD_STARTED")
    url = "https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/"
    url += str(ORIGINAL["artifact_id"]) + "/zip"
    request = urllib.request.Request(url, headers={
        "Authorization": "Bearer " + os.environ["GH_TOKEN"],
        "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "p196-original-object-custody"})
    digest = hashlib.sha256()
    git_digest = hashlib.sha1(b"blob " + str(ORIGINAL["artifact_bytes"]).encode() + b"\0")
    total = 0
    next_progress = 8 * 1024 * 1024
    try:
        with urllib.request.build_opener(ArtifactRedirect()).open(request, timeout=60) as response:
            require(response.status == 200, "original archive HTTP status")
            with output_path("original.zip").open("xb") as destination:
                while True:
                    deadline()
                    chunk = response.read(min(1024 * 1024, LIMITS["archive_bytes"] + 1 - total))
                    if not chunk:
                        break
                    destination.write(chunk)
                    digest.update(chunk)
                    git_digest.update(chunk)
                    total += len(chunk)
                    STATE["download_bytes_observed"] = total
                    require(total <= LIMITS["archive_bytes"], "original archive response bound")
                    if total >= next_progress:
                        destination.flush()
                        os.fsync(destination.fileno())
                        save_state()
                        print("P196_NATIVE218_DOWNLOAD_PROGRESS_BYTES=" + str(total), flush=True)
                        next_progress += 8 * 1024 * 1024
                destination.flush()
                os.fsync(destination.fileno())
    except urllib.error.HTTPError as exc:
        raise RuntimeError("Original artifact HTTP status " + str(exc.code) + "; no retry") from None
    except urllib.error.URLError:
        raise RuntimeError("Original artifact transport outcome unknown; partial bytes kept; no retry") from None
    require(total == ORIGINAL["artifact_bytes"] and digest.hexdigest() == ORIGINAL["artifact_sha256"],
            "original archive streamed identity")
    identity = {"git_blob": git_digest.hexdigest(), "bytes": total, "sha256": digest.hexdigest()}
    require(stream_file_pin(output_path("original.zip"), total) == identity, "complete retained archive readback")
    STATE["original_zip"] = identity
    save_state("ORIGINAL_ZIP_AUTHENTICATED")
    return output_path("original.zip")

def member_name(name):
    relative(name)
    require(not any(ord(char) < 32 or ord(char) == 127 for char in name), "member control characters")
    allowed = ("p196-z4579-phase27-source-fixtures/", "p196-z4579-phase27-source-control/",
               "p196-z4579-phase27-source-evidence/", "p196-z4579-phase27-source-work/new-lib/")
    require(name.startswith(allowed), "member outside original upload scope")
    return name

def inspect_directory(archive, selected):
    infos = archive.infolist()
    require(0 < len(infos) <= LIMITS["zip_members"], "original ZIP member count")
    entries, seen, by_name = [], set(), {}
    total = 0
    for info in infos:
        deadline()
        name = member_name(info.filename)
        require(name not in seen, "duplicate original ZIP member")
        seen.add(name)
        mode = info.external_attr >> 16
        require(not info.is_dir() and stat.S_IFMT(mode) in (0, stat.S_IFREG), "nonregular ZIP member")
        require(not (info.flag_bits & 1), "encrypted ZIP member")
        require(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "ZIP compression method")
        require(0 <= info.file_size <= LIMITS["member_bytes"], "declared ZIP member bound")
        require(0 <= info.compress_size <= ORIGINAL["artifact_bytes"], "declared compressed member bound")
        total += info.file_size
        require(total <= LIMITS["total_declared_uncompressed_bytes"], "declared ZIP total bound")
        entries.append({"path": name, "zip_crc32": info.CRC, "zip_mode": mode,
                        "compression": info.compress_type, "declared_bytes": info.file_size,
                        "declared_compressed_bytes": info.compress_size, "payload_hash_computed_in_this_directory_record": False})
        by_name[name] = info
    require(len(selected) == 139 and len({row["archive_path"] for row in selected}) == 139,
            "exact selected archive paths")
    require(all(row["archive_path"] in by_name and
                by_name[row["archive_path"]].file_size == row["declared_envelope_bytes"]
                for row in selected), "selected original envelope presence and size")
    value = {"schema": "p196-native218-original-zip-directory-metadata-v1",
        "original": ORIGINAL, "zip": STATE["original_zip"], "member_count": len(entries),
        "declared_total_bytes": total, "files": entries,
        "qualification": "Only central-directory metadata is recorded here. Unread members have no computed payload hash or authentication claim."}
    save_json("ZIP_DIRECTORY.json", value)
    return by_name, value

def authenticate_envelope(data, selected):
    require(len(data) == selected["declared_envelope_bytes"]
            and len(data) <= LIMITS["envelope_bytes"], "selected envelope length")
    value = strict_json(data)
    require(set(value) == ENVELOPE_FIELDS, "exact original envelope fields")
    require(value["schema"] == "p196-cp114-original-official-object-v1"
            and value["module"] == selected["module"]
            and value["source"] == selected["source"]
            and value["execution"] == selected["execution"]
            and value["original_object"] == selected["original_object"], "original envelope provenance")
    require(value["encoding"] == "gzip+base64" and value["old_object_recompiled"] is False
            and value["canonical_acceptance"] is False
            and value["inherited_research_distribution_qualification_preserved"] is True,
            "original envelope qualifications")
    expected = full_pin(value["original_object"])
    require(0 < expected["bytes"] <= LIMITS["raw_object_bytes"], "original raw object bound")
    require(type(value["compressed_bytes"]) is int and 0 < value["compressed_bytes"] <= LIMITS["raw_object_bytes"]
            and isinstance(value["data"], str) and len(value["data"]) <= LIMITS["envelope_bytes"],
            "compressed envelope bound")
    compressed = base64.b64decode(value["data"], validate=True)
    require(base64.b64encode(compressed).decode("ascii") == value["data"]
            and len(compressed) == value["compressed_bytes"]
            and hashlib.sha256(compressed).hexdigest() == value["compressed_sha256"],
            "original compressed bytes")
    raw = bounded_gzip(compressed, expected)
    require(pin_bytes(raw) == expected, "all raw identity fields")
    checked = {"module": selected["module"], "archive_path": selected["archive_path"],
        "original_envelope": pin_bytes(data), "source": value["source"], "execution": value["execution"],
        "original_object": expected, "compressed": pin_bytes(compressed),
        "original_axioms": selected["axioms"],
        "bounded_gzip_verified": True, "raw_object_identity_verified": True,
        "old_object_recompiled": False, "canonical_acceptance": False, "raw_object_installed": False,
        "inherited_research_distribution_qualification_preserved": True}
    return checked, raw

def extract_and_preserve(archive_path, selected):
    require(STATE["original_zip_opens"] == 0, "second original ZIP open refused")
    STATE["original_zip_opens"] = 1
    save_state("ORIGINAL_ZIP_DIRECTORY_READ_STARTED")
    completed = []
    selected_total = 0
    raw_total = 0
    with zipfile.ZipFile(archive_path, "r") as archive:
        by_name, directory = inspect_directory(archive, selected)
        STATE["zip_directory"] = pin_bytes(output_path("ZIP_DIRECTORY.json").read_bytes())
        save_state("SELECTED_ORIGINAL_ENVELOPE_PASS_STARTED")
        for number, row in enumerate(selected):
            deadline()
            require((number == 0) == (row["module"] == PRIORITY_MODULE), "priority original order")
            name = row["archive_path"]
            STATE["selected_member_reads_started"].append(name)
            save_state()
            info = by_name[name]
            with archive.open(info, "r") as stream:
                data = stream.read(row["declared_envelope_bytes"] + 1)
                require(stream.read(1) == b"", "selected member overflow")
            require(len(data) == row["declared_envelope_bytes"], "selected member exact size")
            selected_total += len(data)
            require(selected_total <= LIMITS["total_selected_envelope_bytes"], "selected total bound")
            local_name = "selected/" + row["module"] + ".ORIGINAL_OBJECT.json"
            write_new(local_name, data)
            checked, raw = authenticate_envelope(data, row)
            raw_total += len(raw)
            checked["zip_crc32"] = info.CRC
            checked["local_path"] = local_name
            checked["publication_path"] = "envelopes/" + row["module"] + ".ORIGINAL_OBJECT.json"
            if number == 0:
                priority_name = "priority/" + PRIORITY_MODULE + ".olean.bin"
                identity = write_new(priority_name, raw)
                require(identity == row["original_object"], "priority retained raw identity")
                STATE["priority_original"] = {
                    "module": PRIORITY_MODULE, "source": row["source"], "execution": row["execution"],
                    "object": identity, "local_path": priority_name, "publication_path": priority_name,
                    "original_envelope": checked["original_envelope"],
                    "bounded_gzip_verified": True, "raw_object_installed": False,
                    "scope_completion_independent": True}
                save_state("PRIORITY_ORIGINAL_RAW_BYTES_VERIFIED")
                STATE["priority_original"]["log_copy"] = emit_parts(
                    "priority-original-raw-object", PRIORITY_MODULE, raw)
                raw_blob = git_blob_publish(raw)
                require(raw_blob == identity, "priority raw Git readback")
                STATE["priority_original"]["standalone_git_blob_readback"] = raw_blob
                priority_receipt = save_json("PRIORITY_ORIGINAL_AUTHENTICATION.json",
                    {"schema": "p196-native218-priority-original-authentication-v1",
                     "original": ORIGINAL, "reader_head": os.environ["GITHUB_SHA"],
                     "reader_run_id": os.environ["GITHUB_RUN_ID"],
                     "priority": STATE["priority_original"],
                     "qualification": "This exact raw original is verified independently of whether later selected-envelope publication completes.",
                     "new_compiler_invocations": 0, "old_object_recompiled": False,
                     "raw_object_installed": False, "canonical_acceptance": False})
                emit_parts("priority-original-authentication", "PRIORITY_ORIGINAL_AUTHENTICATION.json",
                           priority_receipt)
            del raw
            published = git_blob_publish(data)
            require(published == checked["original_envelope"], "original envelope Git identity")
            checked["complete_git_blob_readback"] = True
            completed.append(checked)
            STATE["completed_selected_objects"] = completed
            STATE["selected_envelope_bytes"] = selected_total
            STATE["verified_raw_object_bytes"] = raw_total
            save_json("SELECTED_PROGRESS.json", {
                "schema": "p196-native218-selected-envelope-progress-v1",
                "status": "INCOMPLETE_UNTIL_ALL_139_VERIFIED", "completed": completed,
                "expected_objects": 139, "completed_objects": len(completed),
                "original_acquisition_attempts": 1, "original_zip_opens": 1})
            save_state("SELECTED_ORIGINAL_ENVELOPES_IN_PROGRESS")
            emit("selected-original-envelope-authenticated", row["module"], dump({
                "module": row["module"], "original_envelope": checked["original_envelope"],
                "original_object": checked["original_object"],
                "complete_git_blob_readback": True, "bounded_gzip_verified": True,
                "objects_completed": len(completed), "objects_expected": 139,
                "new_compiler_invocations": 0, "raw_object_installed": False}))
    require(len(completed) == 139 and selected_total == 99932351 and raw_total == 324162736,
            "complete fixed selected-object totals")
    value = {
        "schema": "p196-native218-missing139-original-object-authentication-v1",
        "status": "ALL_139_ORIGINAL_ENVELOPES_AND_RAW_IDENTITIES_VERIFIED",
        "original": ORIGINAL, "reader_head": os.environ["GITHUB_SHA"],
        "reader_run_id": os.environ["GITHUB_RUN_ID"], "selection": CFG["bindings"]["SELECTION.json"],
        "original_result": CFG["bindings"]["ORIGINAL_RESULT.json"],
        "inline_authentication": CFG["bindings"]["INLINE_OUTCOME_AUTHENTICATION.json"],
        "completed_objects": completed, "object_count": 139,
        "original_envelope_bytes": selected_total, "verified_raw_object_bytes": raw_total,
        "priority_original": STATE["priority_original"],
        "excluded_inline_envelopes": 19, "excluded_inline_raw_decodes": 0,
        "original_artifact_acquisitions": 1, "original_zip_opens": 1,
        "selected_envelope_reads": 139, "bounded_raw_gzip_decodes": 139,
        "new_compiler_invocations": 0, "old_source_compiles": 0, "old_proof_replays": 0,
        "old_kernel_object_keys_recomputed": 0, "raw_object_installations": 0,
        "canonical_acceptance": False, "ledger_changed": False,
        "qualification": "All 139 selected envelopes are exact original archived bytes. Their raw contents match the previously authenticated original-result identities. Only Phase27 has a standalone raw Git copy; every other raw object remains available through its exact lossless original envelope.",
    }
    raw = save_json("AUTHENTICATION.json", value)
    STATE["authentication"] = pin_bytes(raw)
    save_state("ALL_139_ORIGINAL_OBJECTS_AUTHENTICATED")
    return value

def publish_complete(authentication):
    require(authentication["object_count"] == 139 and len(STATE["completed_selected_objects"]) == 139,
            "incomplete selection cannot publish a complete evidence ref")
    require(STATE["original_artifact_acquisitions"] == 1 and STATE["original_zip_opens"] == 1,
            "exact acquisition boundary")
    require(STATE["reference_create_attempts"] == 0, "evidence ref already attempted")
    require(api_json("/git/ref/heads/" + READER_BRANCH)["object"]["sha"] == os.environ["GITHUB_SHA"],
            "reader ref advanced before publication")
    require(api_json("/git/ref/heads/" + PUBLICATION_BRANCH, absent_ok=True) is None,
            "publication ref no longer absent")
    copies = {
        "SELECTION.json": (ROOT / "SELECTION.json").read_bytes(),
        "ORIGINAL_RESULT.json": (ROOT / "ORIGINAL_RESULT.json").read_bytes(),
        "INLINE_AUTHENTICATION.json": (ROOT / "INLINE_AUTHENTICATION.json").read_bytes(),
        "INLINE_OUTCOME_AUTHENTICATION.json": (ROOT / "INLINE_OUTCOME_AUTHENTICATION.json").read_bytes(),
        "INLINE_PUBLICATION.json": (ROOT / "INLINE_PUBLICATION.json").read_bytes(),
        "INPUTS.reader.json": (ROOT / "INPUTS.json").read_bytes(),
        "controller.py.txt": Path(__file__).read_bytes(),
        "tests.py.txt": (ROOT / "tests.py").read_bytes(),
    }
    for name, data in copies.items():
        write_new("publication/" + name, data)
    STATE["status"] = "ALL_ORIGINAL_BYTES_VERIFIED_PREPARING_COMPLETE_PUBLICATION"
    write_new("publication/ACQUISITION.before-publication.json", dump(STATE))
    generated = [
        "ORIGINAL_RUN.json", "ORIGINAL_JOB.json", "ORIGINAL_ARTIFACT.json",
        "ORIGINAL_ACQUISITION_LATCH.json", "ACTIVATION_BOUNDARY.json", "ZIP_DIRECTORY.json",
        "AUTHENTICATION.json", "PRIORITY_ORIGINAL_AUTHENTICATION.json",
    ]
    files = []
    for checked in STATE["completed_selected_objects"]:
        files.append({"path": checked["publication_path"], **checked["original_envelope"],
                      "kind": "exact-original-envelope"})
    priority = STATE["priority_original"]
    files.append({"path": priority["publication_path"], **priority["object"],
                  "kind": "exact-original-priority-raw-object"})
    for name in sorted(copies):
        data = output_path("publication/" + name).read_bytes()
        files.append({"path": name, **git_blob_publish(data),
                      "kind": "exact-frozen-source-or-original-record"})
    data = output_path("publication/ACQUISITION.before-publication.json").read_bytes()
    files.append({"path": "ACQUISITION.before-publication.json", **git_blob_publish(data),
                  "kind": "new-acquisition-snapshot-before-reference-publication"})
    for name in generated:
        files.append({"path": name, **git_blob_publish(output_path(name).read_bytes()),
                      "kind": "new-data-only-authentication-record"})
    require(len(files) == 157 and len({row["path"] for row in files}) == 157,
            "exact complete evidence files before manifest")
    require({row["path"] for row in files if row["kind"] == "exact-original-envelope"} ==
            {"envelopes/" + row["module"] + ".ORIGINAL_OBJECT.json"
             for row in STATE["completed_selected_objects"]}, "exact139 publication set")
    manifest = {
        "schema": "p196-native218-selected139-permanent-retention-v1",
        "status": "COMPLETE_ORIGINAL_ENVELOPE_BYTES_AND_RAW_IDENTITIES_AUTHENTICATED",
        "repository": REPOSITORY, "original": ORIGINAL,
        "source_reader_head": os.environ["GITHUB_SHA"], "source_reader_run_id": os.environ["GITHUB_RUN_ID"],
        "parent": PUBLICATION_PARENT, "parent_tree": PUBLICATION_PARENT_TREE,
        "reference": "refs/heads/" + PUBLICATION_BRANCH, "owned_prefix": PUBLICATION_PREFIX,
        "files": sorted(files, key=lambda row: row["path"]), "files_before_self": 157,
        "total_files_including_self": 158, "selected_original_envelopes": 139,
        "standalone_priority_raw_objects": 1, "all_published_blobs_full_readback": True,
        "bounded_gzip_verifications": 139, "original_artifact_acquisitions": 1,
        "original_zip_opens": 1, "new_compiler_invocations": 0, "raw_object_installations": 0,
        "canonical_acceptance": False, "ledger_changed": False,
        "final_ref_publication_receipt_location": "The exact final commit/ref readback is emitted in the reader log and retained in the reader artifact after this immutable manifest is created.",
        "original_zip_retention": "The original ZIP and partial-progress files remain in the always-upload reader artifact. The ZIP is not copied into this Git tree.",
    }
    manifest_data = save_json("MANIFEST.json", manifest)
    manifest_pin = git_blob_publish(manifest_data)
    files.append({"path": "MANIFEST.json", **manifest_pin, "kind": "complete-retention-manifest"})
    expected = [{"path": PUBLICATION_PREFIX + "/" + relative(row["path"]),
                 "status": "added", **{key: row[key] for key in ("git_blob", "bytes", "sha256")}}
                for row in files]
    require(len(expected) == 158, "exact final evidence leaf count")
    STATE["publication_files"] = expected
    STATE["permanent_manifest"] = manifest_pin
    save_state("COMPLETE_EVIDENCE_TREE_CREATE_STARTED")
    tree = api_json("/git/trees", "POST", {"base_tree": PUBLICATION_PARENT_TREE,
        "tree": [{"path": row["path"], "mode": "100644", "type": "blob", "sha": row["git_blob"]}
                 for row in expected]})
    require(re.fullmatch(r"[0-9a-f]{40}", tree.get("sha", "")) is not None, "created tree identity")
    boundary = check_tree_delta(PUBLICATION_PARENT_TREE, tree["sha"], expected)
    STATE["candidate_tree"] = tree["sha"]
    save_state("COMPLETE_EVIDENCE_COMMIT_CREATE_STARTED")
    message = ("Preserve exact Native218 selected original envelopes [skip ci]\n\n"
        + "Original run: 51930360004; one original artifact acquisition; zero compiler invocations.\n"
        + "Selection: 139 previously unretained original envelopes; Phase27 raw original retained.\n"
        + "Manifest Git blob: " + manifest_pin["git_blob"] + "\n"
        + "Reader head: " + os.environ["GITHUB_SHA"])
    commit = api_json("/git/commits", "POST",
                     {"message": message, "tree": tree["sha"], "parents": [PUBLICATION_PARENT]})
    commit_id = commit.get("sha", "")
    require(re.fullmatch(r"[0-9a-f]{40}", commit_id) is not None, "created commit identity")
    back = api_json("/git/commits/" + commit_id)
    require(back["sha"] == commit_id and back["tree"]["sha"] == tree["sha"]
            and len(back["parents"]) == 1 and back["parents"][0]["sha"] == PUBLICATION_PARENT
            and back["message"].rstrip("\n") == message, "complete publication commit readback")
    boundary_record = {"schema": "p196-native218-selected139-publication-boundary-v1",
        "commit": commit_id, "tree": tree["sha"], "sole_parent": PUBLICATION_PARENT,
        "parent_tree": PUBLICATION_PARENT_TREE, "delta": boundary,
        "files": expected, "all_blob_readbacks_exact": True, "added": 158,
        "modified": 0, "deleted": 0}
    boundary_data = save_json("PUBLICATION_BOUNDARY.json", boundary_record)
    STATE["candidate_commit"] = commit_id
    STATE["publication_boundary"] = pin_bytes(boundary_data)
    require(api_json("/git/ref/heads/" + READER_BRANCH)["object"]["sha"] == os.environ["GITHUB_SHA"],
            "reader ref advanced at final publication boundary")
    require(api_json("/git/ref/heads/" + PUBLICATION_BRANCH, absent_ok=True) is None,
            "evidence ref became present; no update permitted")
    STATE["reference_create_attempts"] = 1
    save_state("ONE_EVIDENCE_REFERENCE_CREATE_STARTED")
    created = api_json("/git/refs", "POST", {"ref": "refs/heads/" + PUBLICATION_BRANCH, "sha": commit_id})
    require(created["ref"] == "refs/heads/" + PUBLICATION_BRANCH
            and created["object"]["type"] == "commit" and created["object"]["sha"] == commit_id,
            "created reference response")
    final = api_json("/git/ref/heads/" + PUBLICATION_BRANCH)
    require(final["ref"] == "refs/heads/" + PUBLICATION_BRANCH and final["object"]["type"] == "commit"
            and final["object"]["sha"] == commit_id, "final exact reference readback")
    receipt = {
        "schema": "p196-native218-selected139-reference-publication-v1",
        "status": "PUBLISHED_CREATE_ONCE_EXACT_REFERENCE_READBACK",
        "repository": REPOSITORY, "reference": final["ref"], "commit": commit_id,
        "tree": tree["sha"], "sole_parent": PUBLICATION_PARENT, "owned_prefix": PUBLICATION_PREFIX,
        "added_paths": 158, "modified_paths": 0, "deleted_paths": 0,
        "manifest": manifest_pin, "authentication": pin_bytes(output_path("AUTHENTICATION.json").read_bytes()),
        "boundary": pin_bytes(boundary_data), "reader_head": os.environ["GITHUB_SHA"],
        "reader_run_id": os.environ["GITHUB_RUN_ID"], "reference_create_requests": 1,
        "fresh_absence_observed": True, "exact_ref_readback": True, "force_or_update_requests": 0,
        "original_artifact_acquisitions": 1, "original_zip_opens": 1,
        "selected_original_envelopes": 139, "bounded_original_raw_verifications": 139,
        "standalone_priority_raw_objects": 1, "new_compiler_invocations": 0,
        "old_proof_replays": 0, "object_installations": 0,
        "canonical_acceptance": False, "ledger_changed": False,
    }
    raw = save_json("PUBLICATION.json", receipt)
    STATE["publication"] = receipt
    save_state("PASS_ALL139_ORIGINAL_CUSTODY_PUBLISHED")
    emit_parts("publication-boundary", "PUBLICATION_BOUNDARY.json", boundary_data)
    emit_parts("publication-receipt", "PUBLICATION.json", raw)
    return receipt

def bind_selection():
    global PLAN
    PLAN = BINDINGS["SELECTION.json"]
    result = BINDINGS["ORIGINAL_RESULT.json"]
    restoration = BINDINGS["ORIGINAL_RESTORATION.json"]
    inline = BINDINGS["INLINE_AUTHENTICATION.json"]
    authenticated = BINDINGS["INLINE_OUTCOME_AUTHENTICATION.json"]
    records = BINDINGS["INLINE_RECORDS.json"]
    retention = BINDINGS["INLINE_RETENTION.json"]
    publication = BINDINGS["INLINE_PUBLICATION.json"]
    original_inputs = BINDINGS["ORIGINAL_INPUTS.json"]
    require(PLAN["schema"] == "p196-native218-artifact-only-object-selection-v1"
            and PLAN["status"] == "FROZEN_METADATA_ONLY_139_ENVELOPE_SELECTION"
            and PLAN["repository"] == REPOSITORY, "selection schema/status/repository")
    require(PLAN["original_run"] == {
        "id": ORIGINAL["run_id"], "job_id": ORIGINAL["job_id"], "attempt": 1,
        "head_sha": ORIGINAL["head_sha"], "branch": ORIGINAL["branch"],
        "status": "completed", "conclusion": "failure"}, "selection original run")
    artifact = PLAN["artifact"]
    require(artifact["id"] == ORIGINAL["artifact_id"] and artifact["name"] == ORIGINAL["artifact_name"]
            and artifact["bytes"] == ORIGINAL["artifact_bytes"]
            and artifact["sha256"] == ORIGINAL["artifact_sha256"]
            and artifact["acquired_by_plan_author"] is False
            and artifact["original_acquisitions_at_bound_snapshot"] == 0, "selection artifact")
    require(PLAN["scope"] == {
        "selected_artifact_only_envelopes": 139, "excluded_authenticated_inline_envelopes": 19,
        "successful_original_subjects": 158, "failed_original_subjects": 5,
        "blocked_original_subjects": 55, "total_original_subjects": 218,
        "recorded_original_native_invocations": 163, "restored_original_dependencies": 232,
        "source_or_proof_invocations_added": 0}, "selection exact scope")
    for field, filename in (("result", "ORIGINAL_RESULT.json"), ("restoration", "ORIGINAL_RESTORATION.json"),
                            ("workflow", "ORIGINAL_WORKFLOW.yml.txt"), ("inline_auth", "INLINE_AUTHENTICATION.json")):
        require(PLAN["provenance"][field] == CFG["bindings"][filename], "selection input provenance")
    require(PLAN["provenance"]["controller"] == original_inputs["controller"]
            == authenticated["source_binding"]["controller"], "original controller provenance")
    require(authenticated["schema"] == "p196-native218-inline-custody-authentication-v1"
            and authenticated["status"] == "ORIGINAL_OUTCOMES_AND_ALL_INLINE_BYTES_AUTHENTICATED_PARTIAL_OBJECT_CUSTODY"
            and authenticated["original"]["result"] == CFG["bindings"]["ORIGINAL_RESULT.json"]
            and authenticated["inline_authentication"] == CFG["bindings"]["INLINE_AUTHENTICATION.json"]
            and authenticated["inline_index"] == CFG["bindings"]["INLINE_RECORDS.json"],
            "complete original inline authentication")
    require(authenticated["original"]["run"] == ORIGINAL["run_id"]
            and authenticated["original"]["job"] == ORIGINAL["job_id"]
            and authenticated["original"]["head"] == ORIGINAL["head_sha"]
            and authenticated["source_binding"]["inputs"] == CFG["bindings"]["ORIGINAL_INPUTS.json"]
            and authenticated["source_binding"]["restoration"] == CFG["bindings"]["ORIGINAL_RESTORATION.json"],
            "original source and run binding")
    require(inline["failures"] == 0 and inline["complete_groups"] == 345
            and inline["exact_stdio_copies"] == 326 and inline["actual_success_axiom_records"] == 273
            and inline["exact_inline_envelopes"] == 19 and inline["artifact_only_envelopes"] == 139
            and inline["gzip_inflations"] == 0, "prior compressed-only authentication")
    require(publication["status"] == "PUBLISHED_CREATE_ONCE_EXACT_REFERENCE_READBACK"
            and publication["commit"] == PUBLICATION_PARENT and publication["tree"] == PUBLICATION_PARENT_TREE
            and publication["sole_parent"] == ORIGINAL["head_sha"]
            and publication["added_paths"] == 372 and publication["modified_paths"] == 0
            and publication["deleted_paths"] == 0 and publication["ref_readback_exact"] is True
            and publication["authentication"] == CFG["bindings"]["INLINE_OUTCOME_AUTHENTICATION.json"]
            and publication["retention"] == CFG["bindings"]["INLINE_RETENTION.json"],
            "published inline custody boundary")
    retained = {row["path"]: row for row in retention["files"]}
    for path, filename in (
            ("RESULT.original.json", "ORIGINAL_RESULT.json"),
            ("INLINE_AUTHENTICATION.json", "INLINE_AUTHENTICATION.json"),
            ("AUTHENTICATION.json", "INLINE_OUTCOME_AUTHENTICATION.json"),
            ("INLINE_RECORDS.json", "INLINE_RECORDS.json"),
            ("source-binding/INPUTS.json", "ORIGINAL_INPUTS.json"),
            ("source-binding/RESTORATION.json", "ORIGINAL_RESTORATION.json")):
        require({key: retained[path][key] for key in ("git_blob", "bytes", "sha256")}
                == CFG["bindings"][filename], "inline manifest input identity")
    require(result["schema"] == "p196-z4579-phase27-source-verification-result-v1"
            and result["status"] == "SUBJECT_FAILURES_PRESERVED"
            and result["official_subjects"] == 218 and result["native_invocations"] == 163,
            "original result scope")
    require(result["activation"]["commit"] == ORIGINAL["head_sha"]
            and result["activation"]["run_id"] == str(ORIGINAL["run_id"])
            and result["activation"]["run_attempt"] == 1, "original result activation")
    require(result["canonical_acceptance"] is False and result["ledger_changed"] is False
            and result["old_source_compiles"] == 0 and result["old_proof_replays"] == 0
            and result["old_kernel_object_keys_recomputed"] == 0
            and result["restored_original_count"] == 232, "original result qualifications")
    subjects = result["subjects"]
    sources = restoration["subjects"]
    require(len(subjects) == len(sources) == 218 and
            [row["module"] for row in subjects] == [row["module"] for row in sources],
            "exact original218 order")
    source_by_module = {row["module"]: row for row in sources}
    indexed = {row["module"]: (number, row) for number, row in enumerate(subjects)}
    require(len(indexed) == 218 and sum("execution" in row for row in subjects) == 163,
            "original subject uniqueness and completed invocations")
    successes = [row for row in subjects if row["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"]
    failed = [row for row in subjects if row["status"] == "OFFICIAL_COMPILE_FAILED"]
    blocked = [row for row in subjects if row["status"] == "BLOCKED_BY_FAILED_SUBJECT"]
    require((len(successes), len(failed), len(blocked)) == (158, 5, 55)
            and result["successful_subjects"] == sorted(row["module"] for row in successes),
            "original success/failure/block partition")
    inline_by_module = {row["module"]: row for row in inline["compressed_objects"]}
    require(len(inline_by_module) == 19, "nineteen distinct prior inline envelopes")
    record_envelopes = {row["module"]: row for row in records["records"]
                        if row["kind"] == "original_object_envelope"}
    require(set(record_envelopes) == set(inline_by_module), "inline record exclusion coverage")
    missing = []
    for row in successes:
        module = row["module"]
        require(re.fullmatch(r"P196\.W20ScalarT240\.[A-Za-z0-9_]+", module) is not None, "module syntax")
        source = source_by_module[module]
        require(row["source"] == source["source"] and row["source_git_blob"] == source["source"]["git_blob"],
                "successful original source identity")
        full_pin(row["source"])
        full_pin(row["object"])
        require(row["object"] == row["retained_original_object"] and
                0 < row["object"]["bytes"] <= LIMITS["raw_object_bytes"], "successful original object")
        execution = row["execution"]
        require(execution["returncode"] == 0 and execution["termination"] is None
                and execution["wall_limit_seconds"] == 1200
                and execution["address_space_limit_bytes"] == 6442450944, "successful original process")
        require(len(row["axioms"]) == len(source["axiom_commands"]), "original successful audit count")
        for audit, command in zip(row["axioms"], source["axiom_commands"]):
            require(set(audit["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
                    and (audit["declaration"] == command or audit["declaration"].endswith("." + command)),
                    "original successful audit identity")
        emission = [item for item in row["retained_log_copies"] if item["kind"] == "original_object_envelope"]
        require(len(emission) == 1, "one original envelope emission record")
        emission = emission[0]
        if emission["log_emitted"] is True:
            require(module in inline_by_module and emission["whole"] == inline_by_module[module]["envelope"]
                    and {key: record_envelopes[module][key] for key in ("git_blob", "bytes", "sha256")}
                        == emission["whole"], "existing inline envelope identity")
        else:
            require(emission["log_emitted"] is False and module not in inline_by_module
                    and emission["status"] == "COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY",
                    "artifact-only original envelope")
            missing.append(module)
    expected_order = [PRIORITY_MODULE] + [module for module in missing if module != PRIORITY_MODULE]
    selected = PLAN["selected"]
    require(len(selected) == 139 and [row["module"] for row in selected] == expected_order,
            "phase27-first exact missing139 order")
    expected_fields = {
        "selection_index", "original_result_subject_index", "module", "original_status", "prior_status",
        "source_changed", "source_git_blob", "source", "execution", "original_object",
        "retained_original_object", "axioms", "expected_axiom_commands",
        "archive_relative_envelope_path", "declared_envelope_bytes", "envelope_git_blob",
        "envelope_sha256", "envelope_identity_status", "original_emission_record",
    }
    normalized = []
    for number, row in enumerate(selected):
        module = row["module"]
        index, original = indexed[module]
        source = source_by_module[module]
        emission = next(item for item in original["retained_log_copies"]
                        if item["kind"] == "original_object_envelope")
        require(set(row) == expected_fields and row["selection_index"] == number
                and row["original_result_subject_index"] == index, "selected record fields/order")
        require(row["original_status"] == original["status"]
                and row["prior_status"] == original["prior_status"]
                and row["source_changed"] == original["source_changed"], "selected original statuses")
        for field in ("source_git_blob", "source", "execution", "retained_original_object", "axioms"):
            require(row[field] == original[field], "selected original " + field)
        require(row["original_object"] == original["object"]
                and row["expected_axiom_commands"] == source["axiom_commands"]
                and row["original_emission_record"] == emission, "selected complete original identities")
        path = "p196-z4579-phase27-source-evidence/subjects/" + module + "/ORIGINAL_OBJECT.json"
        require(row["archive_relative_envelope_path"] == path
                and row["declared_envelope_bytes"] == emission["bytes"]
                and 0 < row["declared_envelope_bytes"] <= LIMITS["envelope_bytes"],
                "selected source-derived archive path and size")
        require(row["envelope_git_blob"] is None and row["envelope_sha256"] is None
                and row["envelope_identity_status"] == "UNOBSERVED_UNTIL_AUTHENTICATED_ARTIFACT_MEMBER_READ",
                "unknown whole envelope hashes preserved")
        normalized.append({**row, "archive_path": path})
    excluded = PLAN["excluded_inline"]
    require(len(excluded) == 19 and {row["module"] for row in excluded} == set(inline_by_module),
            "exact inline exclusion")
    for row in excluded:
        require(row["read_from_artifact"] is False
                and row["reason"] == "EXCLUDED_ALREADY_AUTHENTICATED_INLINE_COMPRESSED_ENVELOPE"
                and row["authentication_record"] == inline_by_module[row["module"]]
                and row["original_result_subject_index"] == indexed[row["module"]][0],
                "prior inline exclusion metadata")
    expected_failed = [{"original_result_subject_index": number, "module": row["module"],
                        "original_status": row["status"], "source_git_blob": row["source_git_blob"]}
                       for number, row in enumerate(subjects) if row["status"] != "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"]
    require(PLAN["excluded_failed_or_blocked"] == expected_failed, "all original failures/blocks retained")
    require(sum(row["declared_envelope_bytes"] for row in selected) == 99932351
            and max(row["declared_envelope_bytes"] for row in selected) == 17300450
            and sum(row["original_object"]["bytes"] for row in selected) == 324162736
            and max(row["original_object"]["bytes"] for row in selected) == 56604880,
            "exact selected envelope and raw totals")
    STATE["selection_authenticated"] = {
        "selection": CFG["bindings"]["SELECTION.json"], "selected": 139, "excluded_inline": 19,
        "original_successes": 158, "original_failures": 5, "original_blocks": 55,
        "original_completed_invocations": 163, "phase27_first": True,
        "new_original_artifact_requests": 0, "new_compiler_invocations": 0}
    save_json("SELECTION_AUTHENTICATION.json", STATE["selection_authenticated"])
    save_state()
    return normalized

def interrupted(signum, frame):
    raise RuntimeError("Controller interrupted by signal " + str(signum) + "; original state preserved")

def main():
    global CFG, PLAN, OUT, STATE, OWNED_OUTPUT, DEADLINE
    os.umask(0o077)
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"], LIMITS["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"], LIMITS["cpu_seconds"]))
    resource.setrlimit(resource.RLIMIT_FSIZE, (1073741824, 1073741824))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    DEADLINE = time.monotonic() + LIMITS["wall_seconds"]
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    CFG = strict_json((ROOT / "INPUTS.json").read_bytes())
    runner = Path(os.environ["RUNNER_TEMP"]).resolve()
    OUT = runner / "p196-native218-original-object-custody"
    require(OUT.parent == runner, "runner output confinement")
    OUT.mkdir(exist_ok=False)
    OWNED_OUTPUT = True
    STATE = {
        "schema": "p196-native218-original-artifact-custody-process-v1",
        "status": "AUTHENTICATING_FROZEN_CONTEXT", "original": ORIGINAL,
        "reader_run_id": os.environ.get("GITHUB_RUN_ID"),
        "reader_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "reader_head": os.environ.get("GITHUB_SHA"),
        "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "original_artifact_acquisitions": 0, "original_zip_opens": 0,
        "reference_create_attempts": 0, "selected_member_reads_started": [],
        "completed_selected_objects": [], "new_compiler_invocations": 0,
        "old_source_compiles": 0, "old_proof_replays": 0,
        "old_kernel_object_keys_recomputed": 0, "object_installations": 0,
        "canonical_acceptance": False, "ledger_changed": False,
    }
    save_state()
    validate_context()
    selected = bind_selection()
    authenticate_activation()
    authenticate_metadata()
    archive = acquire_once()
    authentication = extract_and_preserve(archive, selected)
    publish_complete(authentication)
    STATE["ended_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    final = save_state("PASS_ALL139_ORIGINAL_CUSTODY_PUBLISHED")
    emit_parts("complete-original-authentication", "AUTHENTICATION.json",
               output_path("AUTHENTICATION.json").read_bytes())
    emit_parts("complete-acquisition-receipt", "ACQUISITION.json", final)
    print("P196_NATIVE218_OBJECT_CUSTODY_COMPLETE=PASS", flush=True)

if __name__ == "__main__":
    try:
        main()
    except BaseException as exc:
        if OWNED_OUTPUT and OUT is not None and OUT.is_dir():
            STATE["status"] = "FAILED_WITH_ORIGINAL_AND_PUBLICATION_STATE_PRESERVED"
            STATE["error_type"] = type(exc).__name__
            STATE["error"] = str(exc)[:1000] if isinstance(exc, RuntimeError) else type(exc).__name__
            STATE["ended_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
            try:
                failure = save_state()
                emit_parts("custody-failure-receipt", "ACQUISITION.json", failure)
            except BaseException:
                print("P196_NATIVE218_OBJECT_CUSTODY_FAILURE_RECEIPT_INCOMPLETE=1", flush=True)
        raise SystemExit(1)
