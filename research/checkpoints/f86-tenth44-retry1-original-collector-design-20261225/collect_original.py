#!/usr/bin/env python3
"""DATA-only custody of one already-identified, still-unacquired failed R1 artifact.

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
ORIGINAL_HEAD = "08c3c0950e8b6447b3857c948879241699f42885"
PUBLICATION_PARENT = "cc6b268aed3605de1c861801f4d5173c83ac34d5"
ORIGINAL_RUN = 51912925737
ORIGINAL_JOB = 160502129630
ORIGINAL_ARTIFACT = 17898770774
FORBIDDEN_RUN = 51902585021
REQUIRED_REVIEW = "PASS_TENTH44_R1_ORIGINAL_DATA_COLLECTOR_INACTIVE"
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
                   "User-Agent": "p196-tenth44-data-custody",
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
                   "User-Agent": "p196-tenth44-data-custody", "Accept-Encoding": "identity"}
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
                headers = {"User-Agent": "p196-tenth44-data-custody", "Accept-Encoding": "identity"}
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
    check("exact DATA collector schema", cfg["schema"] == "p196-tenth44-r1-original-data-collector-v1")
    check("exact first push collector context",
          os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
          and os.environ.get("GITHUB_EVENT_NAME") == "push"
          and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
          and os.environ.get("GITHUB_REF") == "refs/heads/" + cfg["proposed_branch"])
    original = cfg["original"]
    check("the only permitted new original identity",
          original["run_id"] == ORIGINAL_RUN != FORBIDDEN_RUN
          and original["job_id"] == ORIGINAL_JOB and original["attempt"] == 1
          and original["artifact_id"] == ORIGINAL_ARTIFACT
          and original["artifact_name"] == "f86-eight18-tenth-51912925737-1"
          and original["head"] == ORIGINAL_HEAD
          and original["branch"] == "research/f86-eight18-tenth-correlated-retry1-native-20261225"
          and original["conclusion"] == original["job_conclusion"] == "failure"
          and type(original["workflow_id"]) is int and original["workflow_id"] > 0)
    check("root supplied exact original archive identities",
          original["outer"] == {"bytes": 14048818,
              "sha256": "03484573b1f582516847e0803bd8caf88663691bf9fc9f18bc0e39a34b5ae296"}
          and original["inner_expected"] == {"bytes": 14400034,
              "sha256": "44789edd101c0c27f6df76ccf5c4a4773c583fec123daa92e99617c89632cad6"})
    check("root spent job log remains outside collector scope",
          cfg["root_counters"] == {"new_artifact_requests_before_collector": 0,
              "new_joblog_requests_before_collector": 1, "new_joblog_requests_by_collector": 0}
          and cfg["acquisition"] == {"artifact_endpoint_invocations": 1,
              "automatic_retries": 0, "job_log_requests": 0, "proof_execution": 0,
              "archived_code_execution": False})
    check("previous failed original remains absolutely forbidden",
          cfg["prior_originals"] == [{"run_id": 51902585021, "job_id": 160469260665,
              "artifact_requests_already_spent": 1, "joblog_requests_already_spent": 1,
              "forbidden": True}])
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
          cfg["publication"]["parent_commit"] == PUBLICATION_PARENT
          and cfg["publication"]["parent_tree"] == "66195361ae641cd92ec781b1611006a8057079e8"
          and cfg["publication"]["output_root"]
              == "research/checkpoints/f86-tenth44-retry1-original-archive-custody-20261225/actual_51912925737_1"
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
    check("complete actual R1 bootstrap authority",
          target["head"] == ORIGINAL_HEAD and len(target["bootstrap_files"]) == 1357
          and target["scope"] == {"accepted_inputs": 44, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
          and git_subtree_from_files(target["bootstrap_files"]) == target["packet_tree"])
    check("recorded original public telescope and literal alternatives",
          target["endpoints"]["original_binders"] == 17
          and target["endpoints"]["original_premises"] == 14
          and len(target["endpoints"]["literal_support"]) == 33)
    return cfg, target, review

def validate_provider_metadata(cfg, run, job, artifact):
    o = cfg["original"]
    check("terminal original provider run identity",
          run["id"] == o["run_id"] and run["run_attempt"] == 1
          and run["head_sha"] == ORIGINAL_HEAD and run["head_branch"] == o["branch"]
          and run["event"] == "push" and run["status"] == "completed"
          and run["conclusion"] == "failure" and run["workflow_id"] == o["workflow_id"])
    steps = {row["number"]: row for row in job["steps"]}
    check("terminal original job identity",
          job["id"] == o["job_id"] and job["run_id"] == o["run_id"]
          and job["name"] == "verify" and job["status"] == "completed"
          and job["conclusion"] == "failure" and len(steps) == len(job["steps"]))
    expected_names = {
        "Preserve and verify exact forty-four-input bootstrap": "success",
        "Restore the exact previously exported runtime": "success",
        "Verify exactly one new Eight18 tenth-correlated module and one complete endpoint": "failure",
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
            check("root job wrapper is exact and singular", set(original[kind]) == {"jobs"} and len(original[kind]["jobs"]) == 1)
            original[kind] = original[kind]["jobs"][0]
        elif kind == "artifact":
            check("root artifact wrapper is exact and singular", set(original[kind]) == {"artifacts"} and len(original[kind]["artifacts"]) == 1)
            original[kind] = original[kind]["artifacts"][0]
        raw_fresh[kind], fresh[kind] = client.request("GET", paths[kind])
        (out / ("PROVIDER_" + kind.upper() + ".json")).write_bytes(raw_fresh[kind])
    validate_provider_metadata(cfg, original["run"], original["job"], original["artifact"])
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

def projection_from_saved_root_log(packet, cfg, target, files, modes):
    raw = read_regular(packet / "authority/ROOT_ORIGINAL_JOB_LOG.txt", 8388608)
    identity("exact root-spent original job log supplied as immutable DATA", raw, cfg["original"]["root_joblog"])
    frames = []
    regex = re.compile(r"^\ufeff?\d{4}-\d{2}-\d{2}T[0-9:.]+Z P196_EVIDENCE_JSON (\{.*\})$")
    for line in raw.decode("utf-8").split("\n"):
        match = regex.match(line)
        if match:
            frames.append(decode_json(match.group(1).encode("utf-8")))
    announced = [r for r in frames if r["kind"] == "file"]
    chunks = [r for r in frames if r["kind"] == "chunk"]
    done = [r for r in frames if r["kind"] == "complete"]
    check("all original console frames retained", len(frames) == 20 and len(announced) == 3
          and len(chunks) == 16 and len(done) == 1 and frames[-1] == done[0])
    check("unique complete original projected paths", len({r["path"] for r in announced}) == 3
          and all(r["path"] in {x["path"] for x in announced} for r in chunks))
    for row in announced:
        path = safe_name(row["path"])
        parts = sorted((r for r in chunks if r["path"] == path), key=lambda r: r["index"])
        check("original projected chunk count", len(parts) == row["chunks"])
        body, offset = [], 0
        for index, part in enumerate(parts):
            data = base64.b64decode(part["base64"], validate=True)
            check("canonical projected base64", base64.b64encode(data).decode("ascii") == part["base64"])
            check("original projected chunk offset", part["index"] == index and part["offset"] == offset)
            identity("original projected chunk", data, part)
            check("original bounded chunk extent", len(data) == min(24576, row["bytes"] - offset))
            body.append(data)
            offset += len(data)
        data = b"".join(body)
        identity("original projected whole member: " + path, data, row, ("bytes", "sha256", "crc32"))
        check("console bytes and mode equal complete original archive: " + path,
              path in files and data == files[path] and modes[path] == row["original_zip_mode"])
    complete = done[0]
    expected_missing = [
        target["native_prefix"] + "evidence/" + target["target"]["module"].split(".")[-1] + "." + suffix
        for suffix in ("compile.log", "imported_audit.log", "official_replay.log")]
    expected_missing.extend([
        target["native_prefix"] + "lean/Audits/" + target["target"]["module"].split(".")[-1] + ".lean",
        target["native_prefix"] + "lean/" + target["target"]["module"].replace(".", "/") + ".lean",
        target["native_prefix"] + "objects/" + target["target"]["module"].replace(".", "/") + ".olean"])
    check("authentic failed-run projection does not invent later stages or an object",
          complete["files"] == [{k: v for k, v in row.items() if k != "kind"} for row in announced]
          and set(complete["expected_paths"]) == {row["path"] for row in announced} | set(expected_missing)
          and complete["transport_complete"] is True and complete["all_expected_members_present"] is False
          and complete["recorded_job_status"] == "failure"
          and complete["original_inner_archive"] == cfg["original"]["inner_expected"]
          and sorted(r["path"] for r in complete["missing_files"]) == sorted(expected_missing)
          and all(p not in files for p in expected_missing)
          and complete["native_acceptance_claimed"] is False
          and complete["projected_partial_objects_are_not_accepted"] is True
          and all(complete[k] == 0 for k in (
              "native_proof_processes", "extractor_network_requests",
              "hosted_same_artifact_downloads", "original_provider_acquisition_requests")))
    return raw, {"frames": 20, "files": 3, "chunks": 16, "completion": complete}

def verify_failed_native_record(packet, target, files, modes):
    prefix = target["native_prefix"]
    bootstrap = target["bootstrap_prefix"]
    module = target["target"]["module"]
    relative = module.replace(".", "/")
    label = module.split(".")[-1]
    run_raw = files[prefix + "evidence/run.json"]
    original_run_raw = read_regular(packet / "authority/PROJECTED_RUN.json", 8388608)
    check("whole original stage-zero receipt equals saved console", run_raw == original_run_raw)
    run = decode_json(run_raw)
    check("exact failed44 receipt before any native launch",
          run["schema"] == "p196-r64-eight18-tenth-native-v1-receipt"
          and run["source_commit"] == ORIGINAL_HEAD
          and run["pins_sha256"] == target["pins_sha256"]
          and run["scope"] == target["scope"] and run["status"] == "failed"
          and run["targets"] == [] and run["stages"] == []
          and run["native_processes_started"] == 0
          and run["failure"] == "GitHub read failed with HTTP 404")
    check("no old proof or canonical-ledger operation",
          run["old_source_compilations"] == run["old_replays"] == run["canonical_key_updates"] == 0
          and run["canonical_activation"] is False)
    not_reached = ("native_launch_attempts", "version_probes", "accepted_import_snapshot",
        "accepted_import_links", "accepted_import_count", "intake_sha256",
        "runtime_inventory_before_native", "latest_postcheck", "failure_postcheck",
        "failure_import_modes", "failure_runtime_postcheck")
    check("unreached restoration and preservation fields are not fabricated",
          all(key not in run for key in not_reached))
    absent = [prefix + "evidence/" + label + "." + suffix
              for suffix in ("compile.log", "official_replay.log", "imported_audit.log")]
    absent.extend([prefix + "lean/" + relative + ".lean",
        prefix + "lean/Audits/" + label + ".lean", prefix + "objects/" + relative + ".olean"])
    check("new source installation, three native logs and object are absent",
          all(path not in files for path in absent))
    controller_log = files["r64-eight18-tenth-native-controller.log"]
    check("actual complete controller failure equals authenticated saved traceback",
          controller_log == read_regular(packet / "authority/TARGET_CONTROLLER_LOG_FROM_SAVED_JOB.txt", 8388608))
    check("exact materialization error and original call sites",
          b"GitHub read failed with HTTP 404" in controller_log
          and b"line 1208, in main" in controller_log
          and b"line 550, in _restore_products" in controller_log
          and b'row["object"]' in controller_log)
    source = files[bootstrap + target["target"]["source_file"]]
    audit = files[bootstrap + target["target"]["audit_file"]]
    identity("frozen but unexecuted complete target source", source,
        {"bytes": target["target"]["source_bytes"], "sha256": target["target"]["source_sha256"]})
    identity("frozen but unexecuted complete literal audit", audit,
        {"bytes": target["target"]["audit_bytes"], "sha256": target["target"]["audit_sha256"]})
    check("full exact source and audit authority",
          source == read_regular(packet / "authority/TARGET_SOURCE.lean.txt", 8388608)
          and audit == read_regular(packet / "authority/TARGET_AUDIT.lean.txt", 8388608))
    ep = target["endpoints"]
    check("full original17/14 target and33 alternatives remain only source DATA",
          ep["original_binders"] == 17 and ep["original_premises"] == 14
          and len(ep["literal_support"]) == 33
          and (ep["full_declaration"] + " := by") in source.decode("utf-8")
          and ep["audit_literal_type"] in audit.decode("utf-8")
          and hashlib.sha256(ep["literal_type"].encode("utf-8")).hexdigest() == ep["literal_type_sha256"]
          and hashlib.sha256(ep["audit_literal_type"].encode("utf-8")).hexdigest() == ep["audit_literal_type_sha256"])
    imported_raw = files[bootstrap + "accepted_imports.json"]
    check("all44 complete authority records and unknown fields are byte-exact",
          imported_raw == read_regular(packet / "authority/TARGET_ACCEPTED_IMPORTS.json", 8388608)
          and files[prefix + "evidence/imports/accepted_imports.json"] == imported_raw)
    imported = decode_json(imported_raw)
    expected = imported["imports"]
    spec = target["expected_restoration"]
    check("original44 enabled global input manifest",
          imported["schema"] == "p196-r71-global-accepted-provider-manifest-v1"
          and imported["enabled"] is True and imported["pending_roots"] == []
          and len(expected) == 44 and len({row["module"] for row in expected}) == 44
          and hashlib.sha256(imported_raw).hexdigest() == spec["manifest_sha256"])
    intake = decode_json(files[prefix + "evidence/imports/intake.json"])
    check("actual partial intake is failed, never complete44 restoration",
          intake["schema"] == "p196-r71-import-intake-v1" and intake["status"] == "failed"
          and intake["error_type"] == "RestoreError"
          and intake["error"] == run["failure"] and intake["native_commands_run"] == 0
          and intake["manifest_sha256"] == spec["manifest_sha256"]
          and intake["context_conflicts"] == [] and "object_snapshot" not in intake
          and intake["records"] == [] and isinstance(intake["downloads"], list))
    check("exact first42 completed module receipts in original order",
          [row["module"] for row in intake["modules"]] == spec["completed_modules"]
          and spec["completed_modules"] == [row["module"] for row in expected[:42]])
    source_paths = set()
    for row, actual in zip(expected[:42], intake["modules"]):
        rel = row["module"].replace(".", "/")
        path = prefix + "evidence/imports/" + rel + ".lean"
        source_paths.add(path)
        identity("copied accepted source: " + row["module"], files[path], row["source"])
        check("original copied source mode0444: " + row["module"], modes[path] == 0o444)
        check("partial receipt exact source/object/provider/authority: " + row["module"],
              actual["module"] == row["module"] and actual["imports"] == row["imports"]
              and actual["source_sha256"] == row["source"]["sha256"]
              and actual["source_bytes"] == row["source"]["bytes"]
              and actual["object_sha256"] == row["object"]["sha256"]
              and actual["object_bytes"] == row["object"]["bytes"]
              and actual["source_provider"] == row["source"]
              and actual["object_provider"] == row["object"]
              and actual["original_acceptance"] == row["original_acceptance"]
              and actual["source_path"].endswith("/" + path)
              and actual["object_path"].endswith("/r64-eight18-tenth-native-imports/" + rel + ".olean"))
    check("only these42 accepted source copies were exported",
          {name for name in files if name.startswith(prefix + "evidence/imports/") and name.endswith(".lean")} == source_paths)
    check("exact failed row42 object and unreached row43 authority",
          spec["failure_pointer"] == "/imports/42/object"
          and expected[42]["module"] == spec["failed_module"]
          and expected[42]["object"] == spec["failed_provider"]
          and spec["pending_modules"] == [row["module"] for row in expected[42:]])
    check("all original pre-module receipt records are retained",
          len(intake["receipts"]) == len(spec["receipts"])
          and len({row["manifest_pointer"] for row in intake["receipts"]}) == len(spec["receipts"]))
    receipt_map = {row["manifest_pointer"]: row for row in intake["receipts"]}
    for row in spec["receipts"]:
        actual = receipt_map[row["manifest_pointer"]]
        provider = row["provider"]
        path = prefix + "evidence/imports/original-receipts/" + provider["sha256"] + ".bin"
        identity("exact old receipt DATA: " + row["manifest_pointer"], files[path], provider)
        check("old receipt original provider and readonly bytes",
              actual["provider"] == provider and actual["sha256"] == provider["sha256"]
              and actual["bytes"] == len(files[path]) and actual["path"].endswith("/" + path)
              and modes[path] == 0o444)
    bootstrap_log = files["r64-eight18-tenth-bootstrap.log"]
    check("exact original bootstrap and source-cache projection",
          bootstrap_log == read_regular(packet / "authority/PROJECTED_BOOTSTRAP.log", 8388608))
    bootstrap_rows = [decode_json(line.encode("utf-8")) for line in bootstrap_log.decode("utf-8").splitlines() if line]
    check("original metadata preflight succeeded before provider failure",
          len(bootstrap_rows) == 2 and bootstrap_rows[0] ==
          {"status": "preflight_passed", "scope": target["scope"], "native_processes_started": 0})
    seeded = bootstrap_rows[1]
    check("source-only cache preseed did not imply object availability",
          seeded["schema"] == "p196-exact-accepted-source-cache-preseed-v1" and seeded["status"] == "passed"
          and seeded["manifest_pointer"] == "/imports/42/source"
          and seeded["module"] == expected[42]["module"]
          and seeded["original_provider"] == expected[42]["source"]
          and seeded["bytes"] == expected[42]["source"]["bytes"]
          and seeded["sha256"] == expected[42]["source"]["sha256"]
          and seeded["git_blob"] == expected[42]["source"]["git_blob"]
          and seeded["current_cache_mode"] == 0o444 and seeded["original_source_mode"] is None
          and seeded["new_provider_requests"] == seeded["native_processes_started"] == 0)
    identity("source-preseed retained packet copy", files[bootstrap + seeded["packet_source"]], expected[42]["source"])
    runtime_raw = files[bootstrap + "runtime_manifest.json"]
    check("complete exact original runtime manifest retained",
          runtime_raw == read_regular(packet / "authority/TARGET_RUNTIME_MANIFEST.json", 8388608)
          and runtime_raw == files["runtime-evidence/runtime_manifest.json"]
          and hashlib.sha256(runtime_raw).hexdigest() == target["runtime"]["inventory"]["sha256"])
    runtime = decode_json(runtime_raw)
    rows = runtime["files"]
    counts = {kind: sum(row["type"] == kind for row in rows) for kind in ("file", "directory", "symlink")}
    check("all5145 historical runtime records retain12 unknown symlink modes",
          len(rows) == 5145 and len({row["path"] for row in rows}) == 5145
          and counts == {"file": 4672, "directory": 461, "symlink": 12}
          and all("mode" not in row for row in rows if row["type"] == "symlink"))
    hydration = decode_json(files["r64-eight18-tenth-runtime-hydration.json"])
    runtime_status = decode_json(files["r64-eight18-tenth-runtime-bootstrap-status.json"])
    outcome = decode_json(files["runtime-evidence/job_outcomes.json"])
    export_receipt_raw = files["runtime-evidence/export_receipt.json"]
    export_receipt = decode_json(export_receipt_raw)
    check("exact original runtime hydration receipt, no native proof credit",
          hydration["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
          and hydration["artifact_id"] == 17786433755 and hydration["workflow_run"] == 51633588102
          and hydration["artifact_sha256"] == target["runtime"]["provider"]["archive_sha256"]
          and hydration["bundle_sha256"] == target["runtime"]["provider"]["original_tar_sha256"]
          and hydration["manifest_sha256"] == target["runtime"]["inventory"]["sha256"]
          and hydration["records_verified"] == 5145 and hydration["regular_files_verified"] == 4672
          and hydration["source_workflow_outcomes"] == outcome
          and hydration["destination"] == "/workspace/scratch/ffba608bf883/native_runtime"
          and all(hydration[key] == 0 for key in ("native_processes_launched", "runtime_builds",
              "p196_compilations", "p196_replays", "proof_acceptance_credit")))
    check("original runtime source export identities",
          hashlib.sha256(export_receipt_raw).hexdigest() == hydration["export_receipt_sha256"]
          == "76a4a340850940a6bd4ef6577dbeb1638fa9bcdf0a860d86e433cdbd905fb0be"
          and export_receipt["status"] == "PASS_TOOL_EXPORT"
          and export_receipt["bundle_sha256"] == target["runtime"]["provider"]["original_tar_sha256"]
          and export_receipt["bundle_bytes"] == 561113965
          and export_receipt["manifest_sha256"] == target["runtime"]["inventory"]["sha256"]
          and outcome["run_id"] == "51633588102"
          and outcome["commit"] == target["runtime"]["provider"]["source_commit"]
          and outcome["outcomes"]["PACKAGE_OUTCOME"] == "success")
    check("runtime setup completed before input materialization failed",
          runtime_status["status"] == "passed"
          and runtime_status["parent_exit"] == runtime_status["download_exit"] == runtime_status["hydration_exit"] == 0
          and runtime_status["native_processes_started"] == 0)
    for name, declared in runtime_status["files"].items():
        if name == "r64-eight18-tenth-runtime-original.zip":
            check("runtime archive was recorded but is not reacquired or exported",
                  name not in files and declared == {"bytes": 563141676,
                      "sha256": target["runtime"]["provider"]["archive_sha256"]})
        else:
            identity("original runtime setup log: " + name, files[name], declared)
    return {
        "original_run_status": "failed", "original_new_native_processes": 0,
        "original_stages": [], "accepted_new_targets": [], "new_object_present": False,
        "target_source_installed": False, "target_audit_installed": False,
        "failure": run["failure"], "failure_manifest_pointer": spec["failure_pointer"],
        "completed_original_module_intake_records": 42,
        "all44_complete_input_restoration_claimed": False,
        "complete44_post_native_guards_present": False,
        "original_runtime_hydration_records": 5145,
        "original_full5151_post_native_guard_present": False,
        "later_row43_provider_availability": "UNKNOWN_NOT_REACHED",
        "old_physical_objects_rehashed": False, "old_physical_runtime_rehashed": False,
        "native_acceptance_claimed": False,
        "qualification": "The exact archive authenticates a failed partial input intake and the original DATA-only runtime hydration receipt. The native controller failed before bind_restored, source installation, full runtime inventory preparation, or any Lean/checker stage. No missing complete44 or5151 post-native guard is promoted from historical successful receipts."
    }

def verify_archive(packet, cfg, target, outer_raw, out):
    bounds = cfg["bounds"]
    identity("whole original outer archive", outer_raw, cfg["original"]["outer"])
    with zipfile.ZipFile(io.BytesIO(outer_raw), "r") as archive:
        entries = archive_inventory(archive, "outer", bounds)
        check("only exact original inner member", set(entries) == {target["inner_member"]})
        inner_raw = bounded_member(archive, entries[target["inner_member"]], bounds["archive_bytes"])
    identity("whole original inner archive", inner_raw, cfg["original"]["inner_expected"])
    (out / "ORIGINAL_INNER.zip").write_bytes(inner_raw)
    files, rows, modes = {}, [], {}
    with zipfile.ZipFile(io.BytesIO(inner_raw), "r") as archive:
        entries = archive_inventory(archive, "inner", bounds)
        check("exact root-projected full original inventory count", len(entries) == 1441)
        for name, info in entries.items():
            body = bounded_member(archive, info, bounds["member_bytes"])
            value = digest(body)
            files[name] = body
            modes[name] = stat.S_IMODE(info.external_attr >> 16)
            rows.append({"path": name, **value, "zip_unix_mode": modes[name],
                "zip_type_bits": stat.S_IFMT(info.external_attr >> 16),
                "compressed_bytes": info.compress_size, "compression_method": info.compress_type})
    export_raw = files[target["export_member"]]
    projected_export = read_regular(packet / "authority/PROJECTED_EXPORT.json", 8388608)
    check("complete original export equals already-saved console bytes", export_raw == projected_export)
    export = decode_json(export_raw)
    check("every original member is covered exactly once",
          export["schema"] == target["export_schema"] and export["job_status"] == "failure"
          and set(export["members"]) == set(files) - {target["export_member"]}
          and len(export["members"]) == 1440
          and export["old_import_roots_exported"] is False
          and export["provider_cache_exported"] is False
          and export["runtime_binary_archive_exported"] is False)
    for name, spec in export["members"].items():
        identity("complete export hash: " + name, files[name], spec)
    omitted = target["expected_omissions"]
    check("exact one deliberately omitted historical object",
          len(omitted) == 1
          and export["omitted_regular_files"] == [{"path": omitted[0]["export_path"], "reason": "not_the_new_object"}]
          and omitted[0]["export_path"] not in files)
    prefix = target["bootstrap_prefix"]
    actual_bootstrap = {name[len(prefix):]: name for name in files if name.startswith(prefix)}
    expected_bootstrap = {row["path"]: row for row in target["bootstrap_files"]}
    omitted_paths = {row["packet_path"] for row in omitted}
    check("complete exported1356 bootstrap plus exact retained omission",
          len(actual_bootstrap) == 1356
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
    check("original gate exact44/1/1/3 scope and unchanged limits",
          pins["enabled"] is True and pins["new_scope"] == target["scope"]
          and pins["limits"] == target["limits"] and len(pins["files"]) == 1356)
    for path, sha in pins["files"].items():
        if path in omitted_paths:
            check("exact declared omitted input pin", expected_bootstrap[path]["sha256"] == sha)
        else:
            check("original operative input pin: " + path,
                  hashlib.sha256(files[prefix + path]).hexdigest() == sha)
    review_raw = files[prefix + "INDEPENDENT_CONTROL_REVIEW.json"]
    check("original genuine control approval binding",
          hashlib.sha256(review_raw).hexdigest() == target["control_review"]["sha256"]
          and pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
                                       "sha256": target["control_review"]["sha256"]})
    review = decode_json(review_raw)
    immutable = {name: sha for name, sha in pins["files"].items() if name != "INDEPENDENT_CONTROL_REVIEW.json"}
    check("original genuine1355 immutable-input approval",
          review["status"] == target["control_review"]["status"]
          and review["approved_immutable_input_sha256"] == immutable
          and len(immutable) == 1355 and review["approved_scope"] == target["scope"]
          and review["approved_limits"] == target["limits"])
    for path, sha in review["approved_code_sha256"].items():
        check("original independently reviewed code: " + path,
              hashlib.sha256(files[prefix + path]).hexdigest() == sha)
    root_log, projection = projection_from_saved_root_log(packet, cfg, target, files, modes)
    native = verify_failed_native_record(packet, target, files, modes)
    selected = {}
    selected_names = {target["export_member"], "r64-eight18-tenth-bootstrap.log",
        "r64-eight18-tenth-native-controller.log",
        "r64-eight18-tenth-runtime-hydration.json",
        "r64-eight18-tenth-runtime-bootstrap-status.json",
        "r64-eight18-tenth-runtime-parent.log",
        "r64-eight18-tenth-runtime-download.log",
        "r64-eight18-tenth-runtime-hydration.log"}
    selected_names.update(row["path"] for row in projection["completion"]["files"])
    selected_names.update(target["bootstrap_prefix"] + name for name in (
        target["target"]["source_file"], target["target"]["audit_file"], "ENDPOINTS.json",
        "accepted_imports.json", "gate_pins.json", "INDEPENDENT_CONTROL_REVIEW.json",
        "run_gate.py", "restore_imports.py", "consumer_runtime_hydrate.py"))
    selected_names.update(name for name in files if name.startswith("runtime-evidence/"))
    selected_names.update(name for name in files if name.startswith(target["native_prefix"] + "evidence/")
                          and ("/imports/" not in name or name.endswith("/imports/intake.json")))
    for name in sorted(selected_names):
        if name in files:
            selected["selected_originals/" + name] = files[name]
    selected["ROOT_ORIGINAL_JOB_LOG.txt"] = root_log
    report = {
        "schema": 1, "status": "PASS_ORIGINAL_FAILED_RUN_ARCHIVE_CUSTODY_DATA_ONLY",
        "original_run_id": ORIGINAL_RUN, "original_job_id": ORIGINAL_JOB,
        "original_attempt": 1, "original_head": ORIGINAL_HEAD,
        "original_artifact_id": ORIGINAL_ARTIFACT,
        "outer": digest(outer_raw), "inner": digest(inner_raw),
        "inner_members": len(rows), "manifest_members": len(export["members"]),
        "all_member_hashes_and_CRCs_checked": True,
        "original_archive_member_map": rows, "exported_bootstrap_files": 1356,
        "original_bootstrap_files": 1357, "retained_omissions": omitted,
        "omitted_objects_reacquired": 0, "console_projection": projection,
        "native_result": native, "new_proof_acceptance_claimed": False,
        "native_acceptance": None, "library_custody": "not_performed_by_collector",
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
              parent["sha"] == PUBLICATION_PARENT and parent["tree"]["sha"] == parent_trees["root"]["sha"])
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
            "message": "DATA only: preserve exact stage-zero Tenth44 R1 original 51912925737 attempt 1",
            "tree": tree_sha, "parents": [PUBLICATION_PARENT]})
        check("detached custody commit identity",
              bool(re.fullmatch(r"[0-9a-f]{40}", commit["sha"]))
              and commit["tree"]["sha"] == tree_sha
              and [p["sha"] for p in commit["parents"]] == [PUBLICATION_PARENT])
        unused, readback_commit = self.client.request("GET", "/git/commits/" + commit["sha"])
        check("complete detached commit readback",
              readback_commit["sha"] == commit["sha"]
              and readback_commit["tree"]["sha"] == tree_sha
              and [p["sha"] for p in readback_commit["parents"]] == [PUBLICATION_PARENT])
        unused, tree = self.client.request("GET", "/git/trees/" + output_tree + "?recursive=1")
        check("complete new publication subtree readback",
              tree["sha"] == output_tree and tree["truncated"] is False)
        actual = {row["path"]: (row["mode"], row["sha"], row["size"])
                  for row in tree["tree"] if row["type"] == "blob"}
        expected = {path: (row["mode"], row["sha"], row["bytes"]) for path, row in self.rows.items()}
        check("every published mode/blob/byte binding is exact", actual == expected)
        check("only ordinary directory or file entries published",
              all(row["type"] in ("blob", "tree") for row in tree["tree"]))
        return {"commit": commit["sha"], "tree": tree_sha, "sole_parent": PUBLICATION_PARENT,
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
            candidate = out / "ORIGINAL_INNER.zip"
            if candidate.is_file() and not candidate.is_symlink():
                inner_raw = read_regular(candidate, cfg["bounds"]["archive_bytes"])
        report["network_before_publication"] = dict(NETWORK)
        report["collector_source_commit"] = os.environ["GITHUB_SHA"]
        report["new_Lean_checker_controller_helper_model_processes"] = 0
        (out / "DATA_VERIFICATION.json").write_bytes(json_bytes(report))
        publication_attempted = True
        publication = publish_custody(client, cfg, packet, original_raw, inner_raw, selected, report, out)
        if report["status"] == "PASS_ORIGINAL_FAILED_RUN_ARCHIVE_CUSTODY_DATA_ONLY":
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
        report["complete_archive_custody"] = report["status"] == "PASS_ORIGINAL_FAILED_RUN_ARCHIVE_CUSTODY_DATA_ONLY"
        report["publication"] = publication
        report["checks_count"] = len(CHECKS)
        report["failed_checks"] = [row for row in CHECKS if not row["passed"]]
        report["native_acceptance"] = None
        report["new_proof_acceptance_claimed"] = False
        (out / "FINAL_DATA_RESULT.json").write_bytes(json_bytes(report))
        (out / "ALL_DATA_CHECKS.json").write_bytes(json_bytes(CHECKS))
        print("P196_TENTH44_R1_DATA_CUSTODY_JSON=" + json.dumps({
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
