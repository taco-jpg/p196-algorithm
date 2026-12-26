#!/usr/bin/env python3
"""DATA-only custody of one already-identified, still-unacquired successful QFour/QOneTwo retry1 artifact.

No Lean, checker, controller, project helper, model, archived script, subprocess,
job-log endpoint, ref endpoint, or provider-original retry is permitted.
This source is inactive until root binds the complete terminal metadata and a
genuine independent collector review. Custody never admits a theorem.
"""
import base64
import binascii
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPOSITORY
ORIGINAL_HEAD = "beaf48ce6dd3a6a18bd5ada80135e8153851e3b1"
ORIGINAL_RUN = 51960905267
ORIGINAL_JOB = 160653707097
ORIGINAL_ARTIFACT = 17916748435
FORBIDDEN_RUNS = (51902583816, 51908317653, 51925860684, 51926026278, 51949006588, 51935118968, 51934462967)
REQUIRED_REVIEW = "PASS_QFOUR_QONETWO_RETRY1_46_ORIGINAL_DATA_COLLECTOR_INACTIVE"
CHECKS = []
NETWORK = {"metadata_requests": 0, "original_artifact_requests": 0,
           "original_artifact_completed_transfers": 0, "job_log_requests": 0,
           "git_reads": 0, "git_object_writes": 0, "ref_requests": 0}

def check(label, value, detail=None):
    row = {"check": label, "passed": bool(value)}
    if detail is not None:
        row["detail"] = detail
    CHECKS.append(row)
    if not value:
        raise RuntimeError(label)

def digest(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob_sha1": hashlib.sha1(
            b"blob " + str(len(data)).encode("ascii") + b"\0" + data
        ).hexdigest(),
        "crc32": "%08x" % (binascii.crc32(data) & 0xffffffff),
    }

def identity(label, data, expected, fields=("bytes", "sha256")):
    actual = digest(data)
    check(label, all(actual[k] == expected[k] for k in fields),
          {"actual": actual, "expected": {k: expected[k] for k in fields}})
    return actual

def unique_pairs(rows):
    result = {}
    for key, value in rows:
        if key in result:
            check("duplicate JSON key: " + key, False)
        result[key] = value
    return result

def decode_json(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_pairs)

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")

def canonical_json(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")

def safe_name(name):
    check("path is a nonempty string", isinstance(name, str) and bool(name))
    path = PurePosixPath(name)
    check("safe relative path: " + name,
          not path.is_absolute() and str(path) == name
          and all(p not in ("", ".", "..") for p in name.split("/"))
          and "\\" not in name and ":" not in name
          and all(ord(c) >= 32 and ord(c) != 127 for c in name)
          and all(p.upper() != "TRANSFER_PRIVATE.JSON" for p in path.parts))
    return name

def read_regular(path, cap):
    check("safe local filename", all(p.upper() != "TRANSFER_PRIVATE.JSON" for p in path.parts))
    check("bounded regular local input: " + path.name,
          path.is_file() and not path.is_symlink() and path.stat().st_size <= cap)
    return path.read_bytes()

def git_tree_sha(entries):
    ordered = sorted(entries, key=lambda x: (x["path"] + ("/" if x["type"] == "tree" else "")).encode("utf-8"))
    raw = b"".join(
        ("40000" if x["type"] == "tree" else x["mode"]).encode("ascii")
        + b" " + x["path"].encode("utf-8") + b"\0" + bytes.fromhex(x["sha"])
        for x in ordered)
    return hashlib.sha1(b"tree " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()

def git_subtree_from_files(rows):
    root = {}
    for row in rows:
        node = root
        pieces = safe_name(row["path"]).split("/")
        for name in pieces[:-1]:
            node = node.setdefault(name, {})
            check("directory cannot collide with a blob", "_blob" not in node)
        check("unique Git tree input: " + row["path"], pieces[-1] not in node)
        node[pieces[-1]] = {"_blob": row}
    def build(node):
        entries = []
        for name, value in node.items():
            if "_blob" in value:
                row = value["_blob"]
                entries.append({"path": name, "mode": row["mode"], "type": "blob", "sha": row["git_blob_sha1"]})
            else:
                entries.append({"path": name, "mode": "040000", "type": "tree", "sha": build(value)})
        return git_tree_sha(entries)
    return build(root)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None

class GitHub:
    def __init__(self, token, max_json):
        check("ephemeral GitHub token supplied", isinstance(token, str) and bool(token))
        self.token = token
        self.max_json = max_json
        self.opener = urllib.request.build_opener(NoRedirect())

    def request(self, method, path, payload=None):
        check("allowlisted API method", method in ("GET", "POST"))
        if method == "GET":
            allowed_metadata = {"/actions/runs/" + str(ORIGINAL_RUN),
                "/actions/jobs/" + str(ORIGINAL_JOB),
                "/actions/artifacts/" + str(ORIGINAL_ARTIFACT)}
            allowed_git = bool(re.fullmatch(r"/git/(?:blobs|trees|commits)/[0-9a-f]{40}(?:\?recursive=1)?", path))
            check("allowlisted DATA GET", path in allowed_metadata or allowed_git)
            NETWORK["metadata_requests" if path in allowed_metadata else "git_reads"] += 1
        else:
            check("only detached Git object writes", path in ("/git/blobs", "/git/trees", "/git/commits"))
            NETWORK["git_object_writes"] += 1
        headers = {"Accept": "application/vnd.github+json",
                   "Authorization": "Bearer " + self.token,
                   "X-GitHub-Api-Version": "2022-11-28",
                   "User-Agent": "p196-qfour-qonetwo-data-custody",
                   "Accept-Encoding": "identity"}
        data = None if payload is None else canonical_json(payload)
        if data is not None:
            headers["Content-Type"] = "application/json"
        request = urllib.request.Request(API + path, data=data, headers=headers, method=method)
        try:
            with self.opener.open(request, timeout=120) as response:
                raw = response.read(self.max_json + 1)
                check("bounded GitHub JSON response", len(raw) <= self.max_json)
                check("successful GitHub JSON response", response.status in (200, 201))
        except urllib.error.HTTPError as exc:
            raise RuntimeError("GitHub DATA API returned HTTP " + str(exc.code)) from None
        return raw, decode_json(raw)

    def download_original_once(self, cfg, out):
        check("original artifact transfer has not been attempted", NETWORK["original_artifact_requests"] == 0)
        latch = out / "ACQUISITION_ATTEMPT.json"
        with latch.open("xb") as stream:
            stream.write(json_bytes({"artifact_id": ORIGINAL_ARTIFACT, "run_id": ORIGINAL_RUN,
                "requests_attempted": 1, "automatic_retries": 0, "job_log_requests": 0}))
            stream.flush()
            os.fsync(stream.fileno())
        NETWORK["original_artifact_requests"] = 1
        url = API + "/actions/artifacts/" + str(ORIGINAL_ARTIFACT) + "/zip"
        redirects = []
        limit = cfg["original"]["outer"]["bytes"]
        destination = out / "ORIGINAL_ARTIFACT.zip"
        headers = {"Accept": "application/vnd.github+json", "Authorization": "Bearer " + self.token,
                   "User-Agent": "p196-qfour-qonetwo-data-custody", "Accept-Encoding": "identity"}
        for hop in range(4):
            parsed = urllib.parse.urlsplit(url)
            check("HTTPS artifact route", parsed.scheme == "https" and parsed.username is None
                  and parsed.password is None and parsed.port in (None, 443))
            if hop:
                host = (parsed.hostname or "").lower()
                check("approved signed artifact storage host",
                      host.endswith(".blob.core.windows.net")
                      or host.endswith(".githubusercontent.com")
                      or host.endswith(".amazonaws.com"))
                headers = {"User-Agent": "p196-qfour-qonetwo-data-custody", "Accept-Encoding": "identity"}
            request = urllib.request.Request(url, headers=headers, method="GET")
            try:
                response = self.opener.open(request, timeout=120)
            except urllib.error.HTTPError as exc:
                if exc.code in (301, 302, 303, 307, 308):
                    location = exc.headers.get("Location")
                    check("bounded redirect has a location", bool(location) and hop < 3)
                    redirects.append({"status": exc.code,
                        "destination_host": urllib.parse.urlsplit(location).hostname,
                        "location_sha256": hashlib.sha256(location.encode("utf-8")).hexdigest()})
                    url = location
                    continue
                raise RuntimeError("Original artifact request returned HTTP " + str(exc.code)) from None
            with response, destination.open("xb") as stream:
                check("successful original artifact transfer response", response.status == 200)
                length = response.headers.get("Content-Length")
                check("original transfer header length", length is None or int(length) == limit)
                total = 0
                while True:
                    block = response.read(min(1048576, limit - total + 1))
                    if not block:
                        break
                    stream.write(block)
                    total += len(block)
                    check("exact outer transfer bound", total <= limit)
                stream.flush()
                os.fsync(stream.fileno())
            check("complete original transfer length", total == limit)
            raw = read_regular(destination, limit)
            identity("root-bound original outer archive", raw, cfg["original"]["outer"])
            NETWORK["original_artifact_completed_transfers"] = 1
            (out / "TRANSFER_RECEIPT.json").write_bytes(json_bytes({
                "original_artifact_requests": 1, "completed_transfers": 1,
                "redirects": redirects, "outer": digest(raw), "job_log_requests": 0}))
            return raw
        raise RuntimeError("Original artifact redirect bound reached; no retry is permitted")

def preflight(packet):
    cfg_raw = read_regular(packet / "INPUTS.json", 8388608)
    cfg = decode_json(cfg_raw)
    check("enabled only after genuine root finalization", cfg.get("enabled") is True)
    check("exact DATA collector schema", cfg["schema"] == "p196-qfour-qonetwo-r1-original-data-collector-v1")
    check("exact first push collector context",
          os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
          and os.environ.get("GITHUB_EVENT_NAME") == "push"
          and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
          and os.environ.get("GITHUB_REF") == "refs/heads/" + cfg["proposed_branch"])
    original = cfg["original"]
    check("the only permitted new original identity",
          original["run_id"] == ORIGINAL_RUN and ORIGINAL_RUN not in FORBIDDEN_RUNS
          and original["job_id"] == ORIGINAL_JOB and original["attempt"] == 1
          and original["artifact_id"] == ORIGINAL_ARTIFACT
          and original["artifact_name"] == "f86-eight17-qfour-qonetwo-retry1-51960905267-1"
          and original["head"] == ORIGINAL_HEAD
          and original["branch"] == "research/f86-eight17-qfour-qonetwo-retry1-native-20261225"
          and original["conclusion"] == original["job_conclusion"] == "success"
          and type(original["workflow_id"]) is int and original["workflow_id"] == 469247729)
    check("only the observed outer archive identity is prebound",
          original["outer"] == {"bytes": 26098133,
              "sha256": "e44f20ac2ab952157f44d915ff869ef72ed31900c9bfffbb58c7558a8078005c"}
          and original["inner_expected"] is None
          and cfg["unknown_before_acquisition"] == {
              "inner_identity": None, "member_inventory": None,
              "stage_seconds": None, "stage_log_identities": None,
              "new_object_identities": None, "console_projection": None})
    check("spent unavailable log remains outside collector scope",
          cfg["root_counters"] == {"new_artifact_requests_before_collector": 0,
              "new_joblog_requests_before_collector": 1, "new_joblog_requests_by_collector": 0}
          and cfg["acquisition"] == {"artifact_endpoint_invocations": 1,
              "automatic_retries": 0, "job_log_requests": 0, "proof_execution": 0,
              "archived_code_execution": False})
    check("all non-target originals remain forbidden",
          cfg["scope_exclusions"] == {
              "other_artifacts": "ALL_FORBIDDEN",
              "all_joblog_endpoints": "FORBIDDEN_INCLUDING_SELECTED_ORIGINAL",
              "Twenty19_original": "OUTSIDE_SCOPE",
              "prior_native_or_model_reexecution": False,
              "prior_QFour_failed_original": "OUTSIDE_SCOPE_LOG1_ART0"})
    check("fixed DATA expansion and publication bounds", cfg["bounds"] == {
        "metadata_bytes": 8388608, "archive_bytes": 67108864,
        "member_count": 4096, "member_bytes": 33554432,
        "expanded_bytes": 268435456, "chunk_bytes": 4194304,
        "api_json_bytes": 67108864})
    immutable = cfg["immutable_files"]
    check("nonempty exact immutable packet map", isinstance(immutable, dict) and bool(immutable))
    for name, wanted in immutable.items():
        path = packet / safe_name(name)
        check("valid immutable SHA256", bool(re.fullmatch(r"[0-9a-f]{64}", wanted)))
        raw = read_regular(path, cfg["bounds"]["api_json_bytes"])
        check("complete immutable DATA body: " + name, hashlib.sha256(raw).hexdigest() == wanted)
    check("exact two-field review descriptor", set(cfg["review"]) == {"file", "sha256"})
    review_name = safe_name(cfg["review"]["file"])
    review_raw = read_regular(packet / review_name, cfg["bounds"]["metadata_bytes"])
    check("exact genuine independent review bytes",
          hashlib.sha256(review_raw).hexdigest() == cfg["review"]["sha256"])
    review = decode_json(review_raw)
    projection = {k: v for k, v in cfg.items() if k not in ("enabled", "review")}
    check("actual independent collector approval",
          review["schema"] == 1 and review["status"] == REQUIRED_REVIEW
          and review["data_only_intake_approved"] is True
          and review["native_proof_execution_approved"] is False
          and review["approved_immutable_input_sha256"] == immutable
          and review["approved_input_projection_sha256"]
              == hashlib.sha256(canonical_json(projection)).hexdigest()
          and review["approved_original"] == original
          and review["approved_code_sha256"] == {"collect_original.py": immutable["collect_original.py"]})
    check("only detached DATA publication is approved",
          cfg["publication"]["parent_commit"] == ORIGINAL_HEAD
          and cfg["publication"]["parent_tree"] == "006122bccec1a2192e237f2ad96e18eb1ee57f5c"
          and cfg["publication"]["output_root"]
              == "research/checkpoints/f86-qfour-qonetwo-retry1-original-archive-custody-20261225/actual_51960905267_1"
          and cfg["publication"]["git_object_writes_only"] is True
          and cfg["publication"]["ref_updates"] == 0
          and cfg["publication"]["full_blob_readbacks"] is True
          and cfg["publication"]["raw_archive_chunks"] is True)
    active = Path(cfg["workflow"])
    check("active workflow exactly equals reviewed DATA source",
          read_regular(active, 1048576) == read_regular(packet / "WORKFLOW.yml", 1048576))
    target_raw = read_regular(packet / cfg["target_bindings"]["file"], 8388608)
    check("exact immutable target authority", hashlib.sha256(target_raw).hexdigest() == cfg["target_bindings"]["sha256"])
    target = decode_json(target_raw)
    check("complete actual original bootstrap authority",
          target["head"] == ORIGINAL_HEAD and len(target["bootstrap_files"]) == 1774
          and target["scope"] == {"accepted_inputs": 46, "new_modules": 2, "new_endpoints": 2, "native_stages": 6}
          and git_subtree_from_files(target["bootstrap_files"]) == target["packet_tree"]
          and target["workflow_id"] == original["workflow_id"])
    check("two exact original public telescopes",
          len(target["targets"]) == len(target["endpoints"]) == 2
          and all(ep["original_binders"] == 17 and ep["original_premises"] == 14
                  and ep["conclusion_implications"] == 5 for ep in target["endpoints"])
          and [ep["module"] for ep in target["endpoints"]] == [row["module"] for row in target["targets"]])
    check("no invented original object or log identity",
          target["unknown_original_identity_fields"] == cfg["unknown_before_acquisition"])
    return cfg, target, review

def validate_provider_metadata(cfg, run, job, artifact, saved_root_job=False):
    o = cfg["original"]
    check("terminal original provider run identity",
          run["id"] == o["run_id"] and run["run_attempt"] == 1
          and run["head_sha"] == ORIGINAL_HEAD and run["head_branch"] == o["branch"]
          and run["event"] == "push" and run["status"] == "completed"
          and run["conclusion"] == "success" and run["workflow_id"] == o["workflow_id"])
    steps = {row["number"]: row for row in job["steps"]}
    check("terminal original job identity",
          job["id"] == o["job_id"] and job["run_id"] == o["run_id"]
          and job["name"] == "verify" and job["status"] == "completed"
          and job["conclusion"] == "success"
          and len(steps) == len(job["steps"]) == 9
          and all(row["status"] == "completed" and row["conclusion"] == "success"
                  for row in job["steps"]))
    if saved_root_job:
        check("exact original returned root job schema without invented fields",
              set(job) == {"id", "name", "status", "conclusion", "run_id", "logs_url", "steps"}
              and job["logs_url"] is None
              and all(set(row) == {"name", "status", "conclusion", "number"} for row in job["steps"]))
    else:
        check("fresh provider job independently binds head branch and attempt",
              job["head_sha"] == ORIGINAL_HEAD and job["head_branch"] == o["branch"]
              and job["run_attempt"] == 1)
    expected_names = {
        "Preserve and verify exact forty-six-input bootstrap": "success",
        "Restore the exact previously exported runtime": "success",
        "Verify QFour then QOneTwo: two new modules and two complete endpoints": "success",
        "Preserve every actual input and diagnostic": "success",
    }
    for name, conclusion in expected_names.items():
        found = [row for row in job["steps"] if row["name"] == name]
        check("actual terminal step: " + name,
              len(found) == 1 and found[0]["status"] == "completed" and found[0]["conclusion"] == conclusion)
    check("actual terminal original artifact metadata",
          artifact["id"] == o["artifact_id"] and artifact["name"] == o["artifact_name"]
          and artifact["size_in_bytes"] == o["outer"]["bytes"]
          and artifact["digest"] == "sha256:" + o["outer"]["sha256"]
          and artifact["expired"] is False
          and artifact["workflow_run"]["id"] == o["run_id"]
          and artifact["workflow_run"]["head_sha"] == ORIGINAL_HEAD)
    return True

def acquire_metadata(client, cfg, packet, out):
    files = cfg["original"]["terminal_metadata_files"]
    check("complete root terminal metadata bindings supplied",
          isinstance(files, dict) and set(files) == {"run", "job", "artifact"})
    paths = {"run": "/actions/runs/" + str(ORIGINAL_RUN),
             "job": "/actions/jobs/" + str(ORIGINAL_JOB),
             "artifact": "/actions/artifacts/" + str(ORIGINAL_ARTIFACT)}
    original, fresh, raw_fresh = {}, {}, {}
    for kind in ("run", "job", "artifact"):
        spec = files[kind]
        raw = read_regular(packet / safe_name(spec["file"]), cfg["bounds"]["metadata_bytes"])
        identity("root supplied terminal " + kind, raw, spec)
        original[kind] = decode_json(raw)
        if kind == "job":
            check("root job wrapper is exact and singular",
                  set(original[kind]) == {"jobs"} and len(original[kind]["jobs"]) == 1)
            original[kind] = original[kind]["jobs"][0]
        elif kind == "artifact":
            check("root artifact wrapper is exact and singular", set(original[kind]) == {"artifacts"} and len(original[kind]["artifacts"]) == 1)
            original[kind] = original[kind]["artifacts"][0]
        raw_fresh[kind], fresh[kind] = client.request("GET", paths[kind])
        (out / ("PROVIDER_" + kind.upper() + ".json")).write_bytes(raw_fresh[kind])
    validate_provider_metadata(cfg, original["run"], original["job"], original["artifact"], saved_root_job=True)
    validate_provider_metadata(cfg, fresh["run"], fresh["job"], fresh["artifact"])
    return raw_fresh

def archive_inventory(archive, label, bounds):
    infos = archive.infolist()
    check(label + " member count bound", 0 < len(infos) <= bounds["member_count"])
    result, expanded = {}, 0
    for info in infos:
        name = safe_name(info.filename)
        mode = info.external_attr >> 16
        check(label + " exact safe regular member: " + name,
              info.orig_filename == info.filename and name not in result
              and not info.is_dir() and not (info.external_attr & 0x10)
              and stat.S_IFMT(mode) in (0, stat.S_IFREG)
              and not (info.flag_bits & 1)
              and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
              and 0 <= info.file_size <= bounds["member_bytes"]
              and 0 <= info.compress_size <= bounds["archive_bytes"])
        expanded += info.file_size
        check(label + " expanded byte bound", expanded <= bounds["expanded_bytes"])
        result[name] = info
    return result

def bounded_member(archive, info, cap):
    check("bounded declared member size", info.file_size <= cap)
    chunks, total = [], 0
    with archive.open(info, "r") as stream:
        while True:
            data = stream.read(min(65536, cap - total + 1))
            if not data:
                break
            total += len(data)
            check("bounded streamed member size", total <= cap)
            chunks.append(data)
    data = b"".join(chunks)
    check("complete streamed member size", len(data) == info.file_size)
    check("full original member CRC", (binascii.crc32(data) & 0xffffffff) == info.CRC)
    return data

def runtime_guard(label, observed, target, expected_records_sha):
    check(label + " original full runtime guard",
          observed["status"] == "passed"
          and observed["manifest_sha256"] == target["runtime"]["inventory"]["sha256"]
          and observed["declared_records"] == 5145 and observed["actual_entries"] == 5151
          and observed["declared_regular_files"] == 4672
          and observed["expected_records_sha256"] == observed["actual_records_sha256"] == expected_records_sha
          and all(observed[k] == [] for k in ("missing", "extra", "changed"))
          and len(observed["hydrator_parent_directories"]) == 6)

def verify_missing_original_log(packet, cfg):
    spec = cfg["original"]["root_joblog"]["failure_record"]
    raw = read_regular(packet / safe_name(spec["file"]), 8388608)
    identity("root's exact spent original log failure record", raw, spec)
    record = decode_json(raw)
    check("one spent original joblog request produced no bytes",
          record["status"] == "ORIGINAL_JOB_LOG_REQUEST_SPENT_WITHOUT_BYTES"
          and record["run"] == ORIGINAL_RUN and record["job"] == ORIGINAL_JOB
          and record["attempt"] == 1 and record["head"] == ORIGINAL_HEAD
          and record["original_job_log_requests"] == 1
          and record["original_log_bytes_received"] is False
          and record["retry_permitted"] is False
          and record["original_archive_requests"] == 0
          and "Transport closed" in record["actual_tool_error"])
    check("no log or projection transport is claimed",
          cfg["original"]["root_joblog"]["requests_already_spent"] == 1
          and cfg["original"]["root_joblog"]["collector_requests"] == 0
          and cfg["original"]["root_joblog"]["bytes_received"] is False
          and cfg["original"]["root_joblog"]["original_log_identity"] is None)
    return raw, {
        "status": "UNAVAILABLE_ORIGINAL_LOG_ATTEMPT_SPENT",
        "original_joblog_requests": 1, "bytes_received": False,
        "collector_joblog_requests": 0, "projection_verified": False,
        "failure_record": digest(raw),
        "qualification": "No original job-log bytes or console projection were received. Archive members are authenticated against the prebound original outer digest and exact active code/source authority; their first observed inner/member identities are computed from this archive and still require subsequent independent full review."
    }

def verify_successful_native_record(packet, target, files, modes):
    prefix = target["native_prefix"]
    run_path = prefix + "evidence/run.json"
    check("the complete original native receipt is present", run_path in files)
    run_raw = files[run_path]
    run = decode_json(run_raw)
    targets = target["targets"]
    modules = [row["module"] for row in targets]
    order = [(module, stage) for module in modules
             for stage in ("compile", "official_replay", "imported_audit")]
    check("exact original successful six-stage scope",
          run["schema"] == "p196-r64-eight17-qfour-qonetwo-native-v1-receipt"
          and run["source_commit"] == ORIGINAL_HEAD
          and run["pins_sha256"] == target["pins_sha256"]
          and run["scope"] == target["scope"] and run["status"] == "passed"
          and run["native_processes_started"] == run["native_launch_attempts"] == 6
          and len(run["stages"]) == 6 and len(run["targets"]) == 2
          and [(row["module"], row["stage"]) for row in run["stages"]] == order
          and [row["module"] for row in run["targets"]] == modules)
    check("old proof and ledger operations remain zero",
          run["old_source_compilations"] == run["old_replays"] == run["canonical_key_updates"] == run["version_probes"] == 0
          and run["canonical_activation"] is False
          and all(key not in run for key in ("failure", "failure_postcheck", "failure_import_modes", "failure_runtime_postcheck")))
    project_root = PurePosixPath(run["lean_path"])
    check("original project root is a single absolute new-object root",
          project_root.is_absolute() and ".." not in project_root.parts
          and project_root.name == "objects"
          and project_root.parent.name == "r64-eight17-qfour-qonetwo-native"
          and str(project_root) == run["lean_path"]
          and run["project_lean_roots"] == [str(project_root)]
          and run["source_graph"] == target["source_graph"])
    work_root = project_root.parent
    source_root = work_root / "lean"
    compiler = target["compiler_path"]
    checker = target["checker_path"]
    flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    original_objects, object_paths, target_records, log_records = {}, set(), [], []
    for index, item in enumerate(targets):
        module = item["module"]
        relative = module.replace(".", "/")
        label = module.split(".")[-1]
        endpoint = item["endpoints"][0]
        ep = target["endpoints"][index]
        source_path = prefix + "lean/" + relative + ".lean"
        audit_path = prefix + "lean/Audits/" + label + ".lean"
        object_path = prefix + "objects/" + relative + ".olean"
        check("complete source/audit/object triple is present: " + module,
              all(path in files for path in (source_path, audit_path, object_path)))
        identity("actual exact source: " + module, files[source_path],
                 {"bytes": item["source_bytes"], "sha256": item["source_sha256"]})
        identity("actual exact full imported audit: " + module, files[audit_path],
                 {"bytes": item["audit_bytes"], "sha256": item["audit_sha256"]})
        source_raw = read_regular(packet / item["authority_source_file"], 8388608)
        audit_raw = read_regular(packet / item["authority_audit_file"], 8388608)
        check("unchanged complete source and literal audit: " + module,
              files[source_path] == source_raw and files[audit_path] == audit_raw
              and modes[source_path] == modes[audit_path] == 0o644)
        check("complete original17/14 declaration and full audit: " + module,
              ep["module"] == module and ep["endpoint"] == endpoint
              and ("theorem " + endpoint.split(".")[-1] + ep["literal_type"] + " := by") in source_raw.decode("utf-8")
              and ep["audit_literal_type"] in audit_raw.decode("utf-8")
              and hashlib.sha256(ep["literal_type"].encode("utf-8")).hexdigest() == ep["literal_type_sha256"]
              and hashlib.sha256(ep["audit_literal_type"].encode("utf-8")).hexdigest() == ep["audit_literal_type_sha256"])
        object_pin = digest(files[object_path])
        check("nonempty actual new object and original regular mode: " + module,
              object_pin["bytes"] > 0 and modes[object_path] == 0o644)
        original_objects[relative + ".olean"] = object_pin["sha256"]
        object_paths.add(object_path)
        observed_axioms = {}
        expected_commands = {
            "compile": [compiler, *flags, "-o", str(project_root / (relative + ".olean")), relative + ".lean"],
            "official_replay": [checker, module],
            "imported_audit": [compiler, *flags, "Audits/" + label + ".lean"],
        }
        for offset, stage_name in enumerate(("compile", "official_replay", "imported_audit")):
            stage = run["stages"][3 * index + offset]
            check("original successful stage command and metadata: " + module + "/" + stage_name,
                  stage["module"] == module and stage["stage"] == stage_name
                  and stage["status"] == "passed" and stage["returncode"] == 0
                  and type(stage["seconds"]) in (int, float) and stage["seconds"] > 0
                  and stage["command"] == expected_commands[stage_name]
                  and stage["cwd"] == str(source_root)
                  and stage["log"] == label + "." + stage_name + ".log"
                  and all(key not in stage for key in ("timeout", "launch_error", "failure")))
            path = prefix + "evidence/" + stage["log"]
            check("complete original stage log exists: " + path, path in files)
            raw = files[path]
            pin = digest(raw)
            check("original stage log receipt hash and mode: " + path,
                  pin["sha256"] == stage["log_sha256"] and modes[path] == 0o644)
            if stage_name == "official_replay":
                check("official same-object replay log is empty: " + module, raw == b"")
            else:
                text = raw.decode("utf-8")
                pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
                reports = list(re.finditer(pattern, text))
                check("one complete original endpoint axiom report: " + module + "/" + stage_name,
                      len(reports) == 1 and reports[0].group(1) == endpoint
                      and "sorryAx" not in text and "error:" not in text
                      and "INTERNAL PANIC" not in text)
                axioms = [part.strip() for part in (reports[0].group(2) or "").split(",") if part.strip()]
                check("only actual allowed axioms: " + module + "/" + stage_name,
                      len(axioms) == len(set(axioms)) and set(axioms) <= allowed_axioms)
                if stage_name == "imported_audit":
                    check("full imported audit has no unrelated output: " + module,
                          text[:reports[0].start()].strip() == "" and text[reports[0].end():].strip() == "")
                observed_axioms[stage_name] = axioms
            log_records.append({"module": module, "stage": stage_name, "path": path,
                                **pin, "original_zip_mode": modes[path]})
            guard = stage["postcheck"]
            check("complete46 preservation and every earlier new object after " + module + "/" + stage_name,
                  guard["status"] == "passed"
                  and guard["accepted_import_count"] == guard["actual_link_count"] == 46
                  and guard["new_object_hashes"] == original_objects
                  and guard["failures"] == [] and guard["mode_failures"] == []
                  and guard["restored_objects"] == {"status": "passed", "count": 46})
        check("compile and full audit report the same actual endpoint axioms: " + module,
              observed_axioms["compile"] == observed_axioms["imported_audit"])
        expected_record = {
            "module": module, "status": "passed",
            "source_sha256": item["source_sha256"], "audit_sha256": item["audit_sha256"],
            "object_sha256": object_pin["sha256"], "trace_sha256": None,
            "canonical_replay_key": None, "endpoint_axioms": {endpoint: observed_axioms["imported_audit"]}}
        check("exact original passed target record: " + module, run["targets"][index] == expected_record)
        target_records.append({"module": module, "source_path": source_path, "audit_path": audit_path,
            "object_path": object_path, "object": object_pin, "original_object_mode": modes[object_path],
            "record": expected_record, "full_type": ep["literal_type"], "full_literal_audit_type": ep["audit_literal_type"]})
    check("only the two selected original new objects are exported",
          {name for name in files if name.startswith(prefix + "objects/")} == object_paths)
    bootstrap = target["bootstrap_prefix"]
    imported = decode_json(files[bootstrap + "accepted_imports.json"])
    expected = imported["imports"]
    check("exact46 accepted input records",
          len(expected) == 46 and len({row["module"] for row in expected}) == 46)
    intake_raw = files[prefix + "evidence/imports/intake.json"]
    check("actual whole intake receipt pin", hashlib.sha256(intake_raw).hexdigest() == run["intake_sha256"])
    intake = decode_json(intake_raw)
    check("original DATA restoration before the six native stages",
          intake["status"] == "passed" and intake["native_commands_run"] == 0 and len(intake["modules"]) == 46)
    actual = {row["module"]: row for row in intake["modules"]}
    snapshot, links = run["accepted_import_snapshot"], run["accepted_import_links"]
    check("exact46 source/object/link identities",
          len(actual) == len(snapshot) == len(links) == 46 and run["accepted_import_count"] == 46
          and set(actual) == {row["module"] for row in expected}
          and set(snapshot) == set(links) == {row["module"].replace(".", "/") + ".olean" for row in expected})
    for row in expected:
        rel = row["module"].replace(".", "/")
        source = prefix + "evidence/imports/" + rel + ".lean"
        check("actual restored accepted source exists: " + row["module"], source in files)
        identity("original restored accepted source: " + row["module"], files[source], row["source"])
        check("actual restored source mode0444: " + row["module"], modes[source] == 0o444)
        check("original object/link/acceptance unchanged: " + row["module"],
              snapshot[rel + ".olean"] == row["object"]["sha256"]
              and links[rel + ".olean"]["object_sha256"] == row["object"]["sha256"]
              and actual[row["module"]]["original_acceptance"] == row["original_acceptance"]
              and links[rel + ".olean"]["target"] == str(work_root.parent / "r64-eight17-qfour-qonetwo-native-imports" / (rel + ".olean")))
    check("all historical accepted cohorts and unknown fields retained",
          (run["original35_count"], run["accepted91_count"], run["accepted_prior_ten_count"],
           run["accepted_boundary_count"], run["accepted_eight_count"], run["accepted_eight17_count"],
           run["accepted_eleventh33_count"], run["accepted_twenty_count"], run["accepted_nineteen_count"])
              == (35, 3, 2, 1, 1, 1, 1, 1, 1)
          and run["original_compiler_binary_sha256"] is None
          and run["original_full_std_inventory"] is None
          and run["original_unknown_runtime_fields_preserved"] is True
          and run["original_acceptance_authority"] == imported["authority"]
          and run["runtime"] == target["runtime"])
    runtime_raw = files[bootstrap + "runtime_manifest.json"]
    check("exact original complete runtime manifest",
          hashlib.sha256(runtime_raw).hexdigest() == target["runtime"]["inventory"]["sha256"])
    rows = decode_json(runtime_raw)["files"]
    counts = {kind: sum(row["type"] == kind for row in rows) for kind in ("file", "directory", "symlink")}
    check("all original runtime records and unknown symlink modes retained",
          len(rows) == 5145 and len({row["path"] for row in rows}) == 5145
          and counts == {"file": 4672, "directory": 461, "symlink": 12}
          and all("mode" not in row for row in rows if row["type"] == "symlink"))
    expected_records_sha = hashlib.sha256(json.dumps(
        {row["path"]: row for row in rows}, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    runtime_guard("before native", run["runtime_inventory_before_native"], target, expected_records_sha)
    for stage in run["stages"]:
        runtime_guard("after original " + stage["module"] + "/" + stage["stage"],
                      stage["postcheck"]["runtime"], target, expected_records_sha)
    check("latest preservation equals the final full-audit postcheck",
          run["latest_postcheck"] == run["stages"][-1]["postcheck"])
    return {
        "original_run_status": "passed", "original_new_native_processes": 6,
        "original_stage_order": [{"module": module, "stage": stage} for module, stage in order],
        "original_stages": [{key: stage[key] for key in ("module", "stage", "returncode", "seconds", "log_sha256")}
                            for stage in run["stages"]],
        "observed_run_receipt": {"path": run_path, **digest(run_raw), "original_zip_mode": modes[run_path]},
        "observed_target_records": target_records, "observed_log_records": log_records,
        "same_original_objects_preserved_after_every_later_stage": True,
        "all46_original_input_receipts_passed": True, "all5151_runtime_receipts_passed": True,
        "recovered_sorryAx_accepted": False, "native_acceptance_claimed": False,
        "subsequent_independent_full_review_required": True,
        "qualification": "Inner/member/log/object identities and durations were first measured from this exact original archive, not predicted or reconstructed from a missing job log. Old physical object/runtime roots were not exported; their complete original guard receipts and code bindings are authenticated, without fresh physical-root rehashes. Custody is not theorem admission."
    }

def stage_original_selection(target, files, modes, rows, out):
    """Preserve physically verified original bytes before any archive JSON semantics."""
    prefix = target["native_prefix"]
    requested = set(target["top_level_export_paths"])
    requested.add(prefix + "evidence/run.json")
    requested.update(("runtime-evidence/runtime_manifest.json",
                      "runtime-evidence/export_receipt.json", "runtime-evidence/job_outcomes.json"))
    for item in target["targets"]:
        relative = item["module"].replace(".", "/")
        label = item["module"].split(".")[-1]
        requested.update((prefix + "lean/" + relative + ".lean",
                          prefix + "lean/Audits/" + label + ".lean",
                          prefix + "objects/" + relative + ".olean"))
        requested.update(prefix + "evidence/" + label + "." + stage + ".log"
                         for stage in ("compile", "official_replay", "imported_audit"))
    observed = {name for name in files if name.startswith(prefix + "evidence/")
                and ("/imports/" not in name or name.endswith("/imports/intake.json"))}
    chosen = sorted((requested | observed) & set(files))
    stage_root = out / "STAGED_ORIGINALS"
    stage_root.mkdir(exist_ok=False)
    inventory = {"schema": 1, "status": "PHYSICAL_ZIP_BYTES_ONLY",
                 "semantic_acceptance": None, "members": rows}
    (out / "ORIGINAL_MEMBER_INVENTORY.json").write_bytes(json_bytes(inventory))
    record = {"schema": 1, "status": "STAGED_ORIGINAL_BYTES_NOT_SEMANTIC_ACCEPTANCE",
              "semantic_checks_started_when_staged": False,
              "requested_members": sorted(requested),
              "missing_requested_members": sorted(requested - set(files)),
              "staged": [], "original_member_inventory": digest(json_bytes(inventory))}
    manifest_path = out / "STAGED_ORIGINALS.json"
    manifest_path.write_bytes(json_bytes(record))
    for index, name in enumerate(chosen):
        safe_name(name)
        body = files[name]
        staged_path = "STAGED_ORIGINALS/member_%05d.bin" % index
        destination = out / staged_path
        with destination.open("xb") as stream:
            stream.write(body)
            stream.flush()
            os.fsync(stream.fileno())
        check("exact pre-semantic selected-byte readback: " + name,
              read_regular(destination, len(body)) == body)
        record["staged"].append({"path": name, "staged_path": staged_path,
            **digest(body), "original_zip_mode": modes[name]})
        manifest_path.write_bytes(json_bytes(record))
    return record


def recover_staged_selection(out, bounds):
    manifest_path = out / "STAGED_ORIGINALS.json"
    if not manifest_path.exists():
        return {}, None
    raw = read_regular(manifest_path, bounds["metadata_bytes"])
    record = decode_json(raw)
    check("staged originals never claim semantic acceptance",
          record["status"] == "STAGED_ORIGINAL_BYTES_NOT_SEMANTIC_ACCEPTANCE"
          and record["semantic_checks_started_when_staged"] is False)
    selected = {}
    for index, row in enumerate(record["staged"]):
        path = safe_name(row["path"])
        expected_path = "STAGED_ORIGINALS/member_%05d.bin" % index
        check("exact numbered staging path and distinct original member",
              row["staged_path"] == expected_path and "selected_originals/" + path not in selected)
        body = read_regular(out / expected_path, bounds["member_bytes"])
        identity("retained pre-semantic original: " + path, body, row,
                 ("bytes", "sha256", "git_blob_sha1", "crc32"))
        selected["selected_originals/" + path] = body
    inventory = read_regular(out / "ORIGINAL_MEMBER_INVENTORY.json", bounds["metadata_bytes"])
    identity("retained complete physical member inventory", inventory, record["original_member_inventory"])
    selected["STAGED_ORIGINALS.json"] = raw
    selected["ORIGINAL_MEMBER_INVENTORY.json"] = inventory
    return selected, record


def verify_archive(packet, cfg, target, outer_raw, out):
    bounds = cfg["bounds"]
    identity("whole original outer archive", outer_raw, cfg["original"]["outer"])
    with zipfile.ZipFile(io.BytesIO(outer_raw), "r") as archive:
        entries = archive_inventory(archive, "outer", bounds)
        check("only the workflow's original inner member", set(entries) == {target["inner_member"]})
        inner_raw = bounded_member(archive, entries[target["inner_member"]], bounds["archive_bytes"])
    check("inner identity was not fabricated before original acquisition", cfg["original"]["inner_expected"] is None)
    (out / "ORIGINAL_INNER.zip").write_bytes(inner_raw)
    files, rows, modes = {}, [], {}
    with zipfile.ZipFile(io.BytesIO(inner_raw), "r") as archive:
        entries = archive_inventory(archive, "inner", bounds)
        for name, info in entries.items():
            body = bounded_member(archive, info, bounds["member_bytes"])
            value = digest(body)
            files[name] = body
            modes[name] = stat.S_IMODE(info.external_attr >> 16)
            rows.append({"path": name, **value, "zip_unix_mode": modes[name],
                "zip_type_bits": stat.S_IFMT(info.external_attr >> 16),
                "compressed_bytes": info.compress_size, "compression_method": info.compress_type})
    stage_original_selection(target, files, modes, rows, out)
    check("the complete original export manifest is present", target["export_member"] in files)
    export_raw = files[target["export_member"]]
    export = decode_json(export_raw)
    object_names = sorted(target["native_prefix"] + "objects/" + row["module"].replace(".", "/") + ".olean"
                          for row in target["targets"])
    check("every actual original member is covered exactly once",
          export["schema"] == target["export_schema"] and export["job_status"] == "success"
          and set(export["members"]) == set(files) - {target["export_member"]}
          and len(export["members"]) + 1 == len(files)
          and export["old_import_roots_exported"] is False
          and export["provider_cache_exported"] is False
          and export["runtime_binary_archive_exported"] is False
          and export["allowed_new_objects"] == object_names)
    for name, spec in export["members"].items():
        identity("complete export hash: " + name, files[name], spec)
    prefix = target["bootstrap_prefix"]
    native_prefix = target["native_prefix"]
    top_level = set(target["top_level_export_paths"])
    check("all members stay in the exact workflow-exported roots",
          all(name.startswith(prefix) or name.startswith(native_prefix)
              or name in top_level or name in {"runtime-evidence/runtime_manifest.json",
                  "runtime-evidence/export_receipt.json", "runtime-evidence/job_outcomes.json"}
              for name in files))
    expected_bootstrap = {row["path"]: row for row in target["bootstrap_files"]}
    actual_bootstrap = {name[len(prefix):]: name for name in files if name.startswith(prefix)}
    omitted = target["expected_omissions"]
    check("exact one deliberately omitted historical object",
          len(omitted) == 1
          and export["omitted_regular_files"] == [{"path": omitted[0]["export_path"], "reason": "not_the_new_object"}]
          and omitted[0]["export_path"] not in files)
    omitted_paths = {row["packet_path"] for row in omitted}
    check("complete exported1773 bootstrap plus exact retained omission",
          len(expected_bootstrap) == 1774 and len(actual_bootstrap) == 1773
          and set(actual_bootstrap) == set(expected_bootstrap) - omitted_paths)
    for path, name in actual_bootstrap.items():
        row = expected_bootstrap[path]
        identity("actual original bootstrap body: " + path, files[name], row,
                 ("bytes", "sha256", "git_blob_sha1"))
        check("actual original bootstrap mode: " + path, modes[name] == int(row["mode"][-3:], 8))
    for row in omitted:
        expected = expected_bootstrap[row["packet_path"]]
        provider = row["original_provider"]
        check("omitted object exact immutable original provider binding",
              expected["git_blob_sha1"] == provider["git_blob"]
              and expected["bytes"] == provider["bytes"]
              and expected["sha256"] == provider["sha256"]
              and int(expected["mode"][-3:], 8) == provider["original_mode"])
    pins_raw = files[prefix + "gate_pins.json"]
    check("actual original enabled pins", hashlib.sha256(pins_raw).hexdigest() == target["pins_sha256"])
    pins = decode_json(pins_raw)
    check("original gate exact46/2/2/6 scope and unchanged limits",
          pins["enabled"] is True and pins["new_scope"] == target["scope"]
          and pins["limits"] == target["limits"] and len(pins["files"]) == 1773)
    check("every operative pin has an authenticated bootstrap row",
          set(pins["files"]) == set(expected_bootstrap) - {"gate_pins.json"}
          and omitted_paths <= set(pins["files"]))
    omission_by_path = {row["packet_path"]: row for row in omitted}
    present_pin_count = 0
    for path, sha in pins["files"].items():
        check("original operative immutable pin: " + path,
              path in expected_bootstrap and expected_bootstrap[path]["sha256"] == sha)
        if path in omitted_paths:
            row = expected_bootstrap[path]
            omission = omission_by_path[path]
            provider = omission["original_provider"]
            check("exact omitted operative pin retains original authority: " + path,
                  omission["export_path"] == prefix + path
                  and prefix + path not in files and path not in actual_bootstrap
                  and row["sha256"] == provider["sha256"] == sha
                  and row["git_blob_sha1"] == provider["git_blob"]
                  and row["bytes"] == provider["bytes"]
                  and int(row["mode"][-3:], 8) == provider["original_mode"])
        else:
            check("present operative pin has original exported bytes: " + path,
                  path in actual_bootstrap and prefix + path in files)
            check("original operative exported-byte pin: " + path,
                  hashlib.sha256(files[prefix + path]).hexdigest() == sha)
            present_pin_count += 1
    check("all1773 operative pins verified with exactly1772 exported-byte hashes",
          len(pins["files"]) == 1773 and present_pin_count == 1772
          and len(set(pins["files"]) & omitted_paths) == 1)
    review_raw = files[prefix + "INDEPENDENT_CONTROL_REVIEW.json"]
    check("original genuine control approval binding",
          hashlib.sha256(review_raw).hexdigest() == target["control_review"]["sha256"]
          and pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
                                       "sha256": target["control_review"]["sha256"]})
    review = decode_json(review_raw)
    immutable = {name: sha for name, sha in pins["files"].items() if name != "INDEPENDENT_CONTROL_REVIEW.json"}
    check("original genuine1772 immutable-input approval",
          review["status"] == target["control_review"]["status"]
          and review["approved_immutable_input_sha256"] == immutable
          and len(immutable) == 1772 and review["approved_scope"] == target["scope"]
          and review["approved_limits"] == target["limits"])
    for path, sha in review["approved_code_sha256"].items():
        check("original independently reviewed code: " + path,
              hashlib.sha256(files[prefix + path]).hexdigest() == sha)
    failure_raw, absence = verify_missing_original_log(packet, cfg)
    native = verify_successful_native_record(packet, target, files, modes)
    selected, staged = recover_staged_selection(out, bounds)
    selected["ORIGINAL_LOG_ACQUISITION_FAILURE.json"] = failure_raw
    report = {
        "schema": 1, "status": "PASS_ORIGINAL_SUCCESSFUL_CHAIN_ARCHIVE_CUSTODY_DATA_ONLY",
        "original_run_id": ORIGINAL_RUN, "original_job_id": ORIGINAL_JOB,
        "original_attempt": 1, "original_head": ORIGINAL_HEAD,
        "original_artifact_id": ORIGINAL_ARTIFACT,
        "outer": digest(outer_raw), "inner": digest(inner_raw),
        "inner_members": len(rows), "manifest_members": len(export["members"]),
        "all_member_hashes_and_CRCs_checked": True,
        "original_archive_member_map": rows, "exported_bootstrap_files": len(actual_bootstrap),
        "original_bootstrap_files": 1774, "retained_omissions": omitted,
        "omitted_objects_reacquired": 0, "console_projection": None,
        "missing_original_log": absence, "first_observed_identity_source": "THIS_ORIGINAL_ARCHIVE",
        "pre_semantic_staging": staged,
        "native_result": native, "new_proof_acceptance_claimed": False,
        "native_acceptance": None, "library_custody": "not_performed_by_collector",
        "subsequent_independent_full_review_required": True,
        "old_physical_roots_rehashed": False, "original_joblog_provider_requests_by_collector": 0,
        "new_Lean_checker_controller_helper_model_processes": 0,
        "P196_status": "UNDECIDED"}
    return inner_raw, selected, report

class DetachedPublisher:
    def __init__(self, client):
        self.client = client
        self.rows = {}
        self.readbacks = []

    def add_bytes(self, path, data):
        safe_name(path)
        check("unique detached publication file: " + path, path not in self.rows)
        pin = digest(data)
        unused, result = self.client.request("POST", "/git/blobs",
            {"content": base64.b64encode(data).decode("ascii"), "encoding": "base64"})
        check("new immutable Git blob identity: " + path, result["sha"] == pin["git_blob_sha1"])
        unused, restored = self.client.request("GET", "/git/blobs/" + result["sha"])
        check("complete Git blob representation: " + path,
              restored["sha"] == pin["git_blob_sha1"] and restored["size"] == len(data)
              and restored["encoding"] == "base64")
        text = "".join(restored["content"].split())
        readback = base64.b64decode(text, validate=True)
        check("complete Git blob bytes read back: " + path, readback == data)
        self.rows[path] = {"path": path, "mode": "100644", "type": "blob",
                          "sha": pin["git_blob_sha1"], "bytes": len(data), "sha256": pin["sha256"]}
        self.readbacks.append({"path": path, **pin, "full_readback": True})
        return pin

    def add_chunks(self, directory, raw, chunk_bytes):
        chunks = []
        for index, offset in enumerate(range(0, len(raw), chunk_bytes)):
            body = raw[offset:offset + chunk_bytes]
            path = directory + "/chunk_%05d.bin" % index
            chunks.append({"index": index, "offset": offset, "path": path,
                           **self.add_bytes(path, body)})
        check("complete chunk coverage: " + directory,
              sum(row["bytes"] for row in chunks) == len(raw))
        return {"full_original": digest(raw), "chunk_bytes": chunk_bytes, "chunks": chunks,
                "reassembly": "Concatenate exact raw chunk blobs in increasing index order; do not decode or normalize."}

    def post_tree(self, entries):
        expected = git_tree_sha(entries)
        payload = [{k: row[k] for k in ("path", "mode", "type", "sha")} for row in entries]
        unused, result = self.client.request("POST", "/git/trees", {"tree": payload})
        check("complete immutable Git tree identity", result["sha"] == expected)
        return expected

    def build_directory(self, files):
        nodes = {}
        for path, row in files.items():
            node = nodes
            parts = path.split("/")
            for name in parts[:-1]:
                node = node.setdefault(name, {})
            check("unambiguous new directory entry: " + path, parts[-1] not in node)
            node[parts[-1]] = {"_file": row}
        def build(node):
            entries = []
            for name, value in node.items():
                if "_file" in value:
                    entries.append({"path": name, "mode": "100644", "type": "blob", "sha": value["_file"]["sha"]})
                else:
                    entries.append({"path": name, "mode": "040000", "type": "tree", "sha": build(value)})
            return self.post_tree(entries)
        return build(nodes)

    def finish(self, cfg, parent_trees):
        prefix = safe_name(cfg["publication"]["output_root"])
        pieces = prefix.split("/")
        check("exact new checkpoint-only publication path",
              pieces[:2] == ["research", "checkpoints"] and len(pieces) == 4)
        root_rows = parent_trees["root"]["tree"]
        research_rows = parent_trees["research"]["tree"]
        checkpoint_rows = parent_trees["checkpoints"]["tree"]
        for label, rows in (("root", root_rows), ("research", research_rows), ("checkpoints", checkpoint_rows)):
            check("complete retained parent tree: " + label,
                  parent_trees[label]["truncated"] is False
                  and git_tree_sha(rows) == parent_trees[label]["sha"])
        check("exact original parent tree hierarchy",
              parent_trees["root"]["sha"] == cfg["publication"]["parent_tree"]
              and next(r for r in root_rows if r["path"] == "research")["sha"] == parent_trees["research"]["sha"]
              and next(r for r in research_rows if r["path"] == "checkpoints")["sha"] == parent_trees["checkpoints"]["sha"]
              and all(r["path"] != pieces[2] for r in checkpoint_rows))
        unused, parent = self.client.request("GET", "/git/commits/" + cfg["publication"]["parent_commit"])
        check("actual immutable publication parent",
              parent["sha"] == ORIGINAL_HEAD and parent["tree"]["sha"] == parent_trees["root"]["sha"])
        output_tree = self.build_directory(self.rows)
        checkpoint_subtree = self.post_tree([{"path": pieces[3], "mode": "040000", "type": "tree", "sha": output_tree}])
        new_checkpoints = list(checkpoint_rows) + [
            {"path": pieces[2], "mode": "040000", "type": "tree", "sha": checkpoint_subtree}]
        checkpoints_sha = self.post_tree(new_checkpoints)
        new_research = [{**row, "sha": checkpoints_sha} if row["path"] == "checkpoints" else row
                        for row in research_rows]
        research_sha = self.post_tree(new_research)
        new_root = [{**row, "sha": research_sha} if row["path"] == "research" else row for row in root_rows]
        tree_sha = self.post_tree(new_root)
        unused, commit = self.client.request("POST", "/git/commits", {
            "message": "DATA only: preserve exact QFour/QOneTwo retry1 original 51960905267 attempt 1; original job log unavailable",
            "tree": tree_sha, "parents": [ORIGINAL_HEAD]})
        check("detached custody commit identity",
              bool(re.fullmatch(r"[0-9a-f]{40}", commit["sha"]))
              and commit["tree"]["sha"] == tree_sha
              and [p["sha"] for p in commit["parents"]] == [ORIGINAL_HEAD])
        unused, readback_commit = self.client.request("GET", "/git/commits/" + commit["sha"])
        check("complete detached commit readback",
              readback_commit["sha"] == commit["sha"]
              and readback_commit["tree"]["sha"] == tree_sha
              and [p["sha"] for p in readback_commit["parents"]] == [ORIGINAL_HEAD])
        unused, tree = self.client.request("GET", "/git/trees/" + output_tree + "?recursive=1")
        check("complete new publication subtree readback",
              tree["sha"] == output_tree and tree["truncated"] is False)
        actual = {row["path"]: (row["mode"], row["sha"], row["size"])
                  for row in tree["tree"] if row["type"] == "blob"}
        expected = {path: (row["mode"], row["sha"], row["bytes"]) for path, row in self.rows.items()}
        check("every published mode/blob/byte binding is exact", actual == expected)
        check("only ordinary directory or file entries published",
              all(row["type"] in ("blob", "tree") for row in tree["tree"]))
        return {"commit": commit["sha"], "tree": tree_sha, "sole_parent": ORIGINAL_HEAD,
                "output_root": prefix, "subtree": output_tree, "files": len(self.rows),
                "complete_blob_readbacks": len(self.readbacks),
                "all_previous_tree_entries_unchanged": True, "ref_updates": 0}

def publish_custody(client, cfg, packet, outer, inner, selected, report, out):
    publisher = DetachedPublisher(client)
    chunks = {"schema": 1, "original_run_id": ORIGINAL_RUN, "normalization": "NONE",
              "outer_transfer_complete": digest(outer)["sha256"] == cfg["original"]["outer"]["sha256"]
                  and len(outer) == cfg["original"]["outer"]["bytes"],
              "partial_transfer_qualification": report.get("partial_transfer_only", False),
              "outer": publisher.add_chunks("raw_outer", outer, cfg["bounds"]["chunk_bytes"])}
    if inner is not None:
        chunks["inner"] = publisher.add_chunks("raw_inner", inner, cfg["bounds"]["chunk_bytes"])
    publisher.add_bytes("ARCHIVE_CHUNKS.json", json_bytes(chunks))
    for path, body in sorted(selected.items()):
        publisher.add_bytes(path, body)
    for name in ("ORIGINAL_LOG_ACQUISITION_FAILURE.json", "ORIGINAL_TOOL_ERROR.json"):
        if name not in selected:
            publisher.add_bytes(name, read_regular(packet / "authority" / name, 8388608))
    for name in ("PROVIDER_RUN.json", "PROVIDER_JOB.json", "PROVIDER_ARTIFACT.json",
                 "ACQUISITION_ATTEMPT.json", "TRANSFER_RECEIPT.json"):
        path = out / name
        if path.is_file() and not path.is_symlink():
            publisher.add_bytes(name, path.read_bytes())
    publisher.add_bytes("COLLECTOR_INPUTS.json", read_regular(packet / "INPUTS.json", 8388608))
    publisher.add_bytes("COLLECTOR_REVIEW.json", read_regular(packet / cfg["review"]["file"], 8388608))
    publisher.add_bytes("COLLECTOR_SOURCE.py", read_regular(packet / "collect_original.py", 8388608))
    publisher.add_bytes("TARGET_BINDINGS.json", read_regular(packet / "TARGET_BINDINGS.json", 8388608))
    publisher.add_bytes("DATA_VERIFICATION.json", json_bytes(report))
    publisher.add_bytes("DATA_CHECKS.json", json_bytes({
        "schema": 1, "checks": list(CHECKS),
        "passed": sum(row["passed"] for row in CHECKS),
        "failed": [row for row in CHECKS if not row["passed"]],
        "scope": "DATA checks completed before immutable publication tree construction"}))
    publisher.add_bytes("BLOB_READBACKS.json", json_bytes({
        "schema": 1, "completed_original_and_receipt_blob_readbacks": list(publisher.readbacks),
        "qualification": "This record predates its own blob/tree/commit writes. Final commit/tree verification is emitted separately; no self-referential readback is fabricated."}))
    parent_trees = decode_json(read_regular(packet / "PARENT_TREES.json", 8388608))
    result = publisher.finish(cfg, parent_trees)
    return result

def main():
    check("exact DATA collector arguments", len(sys.argv) == 3)
    packet = Path(sys.argv[1]).absolute()
    out = Path(sys.argv[2]).absolute()
    check("DATA output is outside the checked-out packet", out != packet and packet not in out.parents)
    check("fresh output directory", not out.exists())
    out.mkdir(parents=True, exist_ok=False)
    report = {"schema": 1, "status": "FAILED_OR_INCOMPLETE_DATA_CUSTODY",
              "original_run_id": ORIGINAL_RUN, "original_job_id": ORIGINAL_JOB,
              "original_artifact_id": ORIGINAL_ARTIFACT, "native_acceptance": None,
              "new_proof_acceptance_claimed": False, "P196_status": "UNDECIDED"}
    cfg = None
    client = None
    original_raw = None
    inner_raw = None
    selected = {}
    publication = None
    publication_attempted = False
    exit_code = 1
    try:
        cfg, target, review = preflight(packet)
        client = GitHub(os.environ.get("GITHUB_TOKEN"), cfg["bounds"]["api_json_bytes"])
        unused, activation = client.request("GET", "/git/commits/" + os.environ["GITHUB_SHA"])
        check("sole-parent root activation of the reviewed collector",
              activation["sha"] == os.environ["GITHUB_SHA"]
              and [row["sha"] for row in activation["parents"]] == [review["candidate"]["commit"]])
        acquire_metadata(client, cfg, packet, out)
        original_raw = client.download_original_once(cfg, out)
        try:
            inner_raw, selected, report = verify_archive(packet, cfg, target, original_raw, out)
        except Exception as exc:
            report["verification_error"] = {"type": type(exc).__name__,
                "message": str(exc) if isinstance(exc, RuntimeError) else "Archive DATA verification failed; original bytes are retained."}
            try:
                selected, staged = recover_staged_selection(out, cfg["bounds"])
                report["pre_semantic_staging"] = staged
            except Exception as preservation:
                report["selected_preservation_error"] = {"type": type(preservation).__name__,
                    "message": str(preservation) if isinstance(preservation, RuntimeError) else "Selected DATA staging readback failed; raw original archives remain retained."}
            candidate = out / "ORIGINAL_INNER.zip"
            if candidate.is_file() and not candidate.is_symlink():
                inner_raw = read_regular(candidate, cfg["bounds"]["archive_bytes"])
        report["network_before_publication"] = dict(NETWORK)
        report["collector_source_commit"] = os.environ["GITHUB_SHA"]
        report["new_Lean_checker_controller_helper_model_processes"] = 0
        (out / "DATA_VERIFICATION.json").write_bytes(json_bytes(report))
        publication_attempted = True
        publication = publish_custody(client, cfg, packet, original_raw, inner_raw, selected, report, out)
        if report["status"] == "PASS_ORIGINAL_SUCCESSFUL_CHAIN_ARCHIVE_CUSTODY_DATA_ONLY":
            exit_code = 0
    except Exception as exc:
        report["collector_error"] = {"type": type(exc).__name__,
            "message": str(exc) if isinstance(exc, RuntimeError) else "DATA collector operation failed; no automatic retry."}
        partial = out / "ORIGINAL_ARTIFACT.zip"
        if client is not None and cfg is not None and not publication_attempted and NETWORK["original_artifact_requests"] == 1:
            try:
                original_raw = read_regular(partial, cfg["bounds"]["archive_bytes"]) if partial.is_file() else b""
                report["partial_transfer_only"] = True
                report["captured_outer_bytes"] = digest(original_raw)
                report["root_expected_outer"] = cfg["original"]["outer"]
                publication_attempted = True
                publication = publish_custody(client, cfg, packet, original_raw, None, {}, report, out)
            except Exception as extra:
                report["failure_preservation_error"] = {"type": type(extra).__name__,
                    "message": str(extra) if isinstance(extra, RuntimeError) else "Detached failure preservation failed; local diagnostics remain for wrapper upload."}
    finally:
        report["final_network_counts"] = dict(NETWORK)
        report["complete_archive_custody"] = report["status"] == "PASS_ORIGINAL_SUCCESSFUL_CHAIN_ARCHIVE_CUSTODY_DATA_ONLY"
        report["publication"] = publication
        report["checks_count"] = len(CHECKS)
        report["failed_checks"] = [row for row in CHECKS if not row["passed"]]
        report["native_acceptance"] = None
        report["new_proof_acceptance_claimed"] = False
        (out / "FINAL_DATA_RESULT.json").write_bytes(json_bytes(report))
        (out / "ALL_DATA_CHECKS.json").write_bytes(json_bytes(CHECKS))
        print("P196_QFOUR_QONETWO_RETRY1_46_DATA_CUSTODY_JSON=" + json.dumps({
            "status": report["status"], "publication": publication,
            "original_run_id": ORIGINAL_RUN, "original_artifact_id": ORIGINAL_ARTIFACT,
            "network": NETWORK, "check_count": len(CHECKS),
            "failed_checks": len(report["failed_checks"]),
            "native_acceptance": None, "new_proof_acceptance_claimed": False,
            "new_Lean_checker_controller_helper_model_processes": 0,
            "exit_code": exit_code}, separators=(",", ":")), flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
