#!/usr/bin/env python3
"""DATA-only preservation of the one failed Native15 original artifact.

The root-authorized original ZIP is acquired once, without retries. Detached
raw-chunk custody completes before ZIP parsing or semantic interpretation.
The literal 242-path exporter allowlist is preserved with explicit absences.
No native proof, archived script, project helper, model, log endpoint, ref
endpoint, or theorem admission is permitted. This packet is inactive.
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
ORIGINAL_HEAD = "5f4d64d5b56c921a2e21beba0ed86e087d231f70"
ORIGINAL_RUN = 51948832002
ORIGINAL_JOB = 160615882341
ORIGINAL_ARTIFACT = 17912855771
FORBIDDEN_RUNS = (51935118968, 51902583816, 51908317653, 51925860684)
REQUIRED_REVIEW = "PASS_NATIVE15_ORIGINAL_DATA_COLLECTOR_INACTIVE"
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
                "/actions/runs/" + str(ORIGINAL_RUN) + "/attempts/1/jobs?per_page=100",
                "/actions/runs/" + str(ORIGINAL_RUN) + "/artifacts?per_page=100"}
            allowed_git = bool(re.fullmatch(r"/git/(?:blobs|trees|commits)/[0-9a-f]{40}(?:\?recursive=1)?", path))
            check("allowlisted DATA GET", path in allowed_metadata or allowed_git)
            NETWORK["metadata_requests" if path in allowed_metadata else "git_reads"] += 1
        else:
            check("only detached Git object writes", path in ("/git/blobs", "/git/trees", "/git/commits"))
            NETWORK["git_object_writes"] += 1
        headers = {"Accept": "application/vnd.github+json",
                   "Authorization": "Bearer " + self.token,
                   "X-GitHub-Api-Version": "2022-11-28",
                   "User-Agent": "p196-twenty-nineteen-data-custody",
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
                   "User-Agent": "p196-twenty-nineteen-data-custody", "Accept-Encoding": "identity"}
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
                headers = {"User-Agent": "p196-twenty-nineteen-data-custody", "Accept-Encoding": "identity"}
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
    cfg = decode_json(read_regular(packet / "INPUTS.json", 8388608))
    check("enabled only by root after current independent approval", cfg.get("enabled") is True)
    check("exact DATA-only schema", cfg["schema"] == "p196-native15-original-data-collector-v1")
    check("first attempt of the dedicated push only",
          os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
          and os.environ.get("GITHUB_EVENT_NAME") == "push"
          and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
          and os.environ.get("GITHUB_REF") == "refs/heads/" + cfg["proposed_branch"])
    original = cfg["original"]
    check("only the already-identified Native15 original",
          original["run_id"] == ORIGINAL_RUN and ORIGINAL_RUN not in FORBIDDEN_RUNS
          and original["job_id"] == ORIGINAL_JOB and original["attempt"] == 1
          and original["artifact_id"] == ORIGINAL_ARTIFACT
          and original["artifact_name"] == "serotine91-q5-whole-parent-fifteen-51948832002-1"
          and original["head"] == ORIGINAL_HEAD
          and original["branch"] == "research/serotine91-q5-whole-parent-fifteen-verify-20261224"
          and original["workflow_id"] == 469151688
          and original["workflow_path"] == ".github/workflows/serotine91-q5-whole-parent-fifteen.yml"
          and original["conclusion"] == original["job_conclusion"] == "failure")
    check("exact original archive bytes and SHA256 supplied by root",
          original["outer"] == {"bytes": 78974707,
              "sha256": "3c71f2e219d66499fd442b32a267890d56d19890dfc71cc7419c0a0c50ff75fa"})
    check("spent failed log transport is never reacquired",
          cfg["root_counters"] == {"new_artifact_requests_before_collector": 0,
              "new_joblog_requests_before_collector": 1, "usable_joblog_bytes": 0,
              "new_joblog_requests_by_collector": 0}
          and cfg["acquisition"] == {"artifact_endpoint_invocations": 1,
              "automatic_retries": 0, "job_log_requests": 0, "proof_execution": 0,
              "archived_code_execution": False})
    check("fixed bounded DATA resources", cfg["bounds"] == {
        "metadata_bytes": 8388608, "archive_bytes": 134217728,
        "member_count": 8192, "member_bytes": 67108864,
        "expanded_bytes": 1073741824, "chunk_bytes": 1048576,
        "api_json_bytes": 67108864})
    immutable = cfg["immutable_files"]
    check("complete immutable map supplied", isinstance(immutable, dict) and bool(immutable))
    for name, wanted in immutable.items():
        check("valid immutable SHA256", bool(re.fullmatch(r"[0-9a-f]{64}", wanted)))
        raw = read_regular(packet / safe_name(name), cfg["bounds"]["api_json_bytes"])
        check("immutable body: " + name, hashlib.sha256(raw).hexdigest() == wanted)
    review_raw = read_regular(packet / safe_name(cfg["review"]["file"]), cfg["bounds"]["metadata_bytes"])
    check("exact independent review raw", hashlib.sha256(review_raw).hexdigest() == cfg["review"]["sha256"])
    review = decode_json(review_raw)
    projection = {k: v for k, v in cfg.items() if k not in ("enabled", "review")}
    check("current independent approval; R64 approval is provenance only",
          review["schema"] == 1 and review["status"] == REQUIRED_REVIEW
          and review["data_only_intake_approved"] is True
          and review["native_proof_execution_approved"] is False
          and review["approved_immutable_input_sha256"] == immutable
          and review["approved_input_projection_sha256"] == hashlib.sha256(canonical_json(projection)).hexdigest()
          and review["approved_original"] == original
          and review["approved_code_sha256"] == {"collect_original.py": immutable["collect_original.py"]})
    expected_roots = {
        "reservation_root": "research/checkpoints/serotine91-native15-original-archive-reservation-20261224/actual_51948832002_1",
        "raw_root": "research/checkpoints/serotine91-native15-original-archive-custody-20261224/actual_51948832002_1",
        "semantic_root": "research/checkpoints/serotine91-native15-original-archive-interpretation-20261224/actual_51948832002_1"}
    check("three distinct checkpoint-only detached publications",
          cfg["publication"]["parent_commit"] == ORIGINAL_HEAD
          and cfg["publication"]["parent_tree"] == "54a33eb411e9222749d59e2b01658573c08866ff"
          and all(cfg["publication"][k] == v for k, v in expected_roots.items())
          and cfg["publication"]["git_object_writes_only"] is True
          and cfg["publication"]["ref_updates"] == 0
          and cfg["publication"]["full_blob_readbacks"] is True
          and cfg["publication"]["raw_archive_before_interpretation"] is True)
    check("active workflow equals reviewed inactive template",
          read_regular(Path(cfg["workflow"]), 1048576) == read_regular(packet / "WORKFLOW.yml", 1048576))
    target_raw = read_regular(packet / "TARGET_BINDINGS.json", 8388608)
    check("target binding SHA", hashlib.sha256(target_raw).hexdigest() == cfg["target_bindings"]["sha256"])
    target = decode_json(target_raw)
    allow_raw = read_regular(packet / "CONSOLE_ALLOWLIST.json", 1048576)
    allowlist = decode_json(allow_raw)
    check("exact 242 literal exporter entries",
          len(allowlist) == 242 and len({row[0] for row in allowlist}) == 242
          and hashlib.sha256(allow_raw).hexdigest() == target["allowlist"]["sha256"]
          and all(isinstance(row, list) and len(row) == 2 and safe_name(row[0])
                  and type(row[1]) is int and 0 < row[1] <= cfg["bounds"]["member_bytes"]
                  for row in allowlist))
    exporter = read_regular(packet / "authority/export_console_evidence.py", 1048576).decode("utf-8")
    literal = re.search(r"^ALLOWLIST = \(\n(.*?)^\)\n", exporter, re.M | re.S)
    check("single literal exporter tuple", literal is not None)
    entries = []
    for line in literal.group(1).splitlines():
        match = re.fullmatch(r'    \("([^"]+)", ([0-9]+)\),', line)
        check("literal path/limit only in exporter", match is not None)
        entries.append([match.group(1), int(match.group(2))])
    check("JSON allowlist exactly equals original exporter literal", entries == allowlist)
    control_raw = read_regular(packet / "authority/EXPECTED_PREPARED_CONTROL.json", 8388608)
    identity("original exact prepared control", control_raw, target["prepared_control"])
    control = decode_json(control_raw)
    check("original scope remains 15/full19/45/old43/closure58",
          target["scope"] == {"new_module_count": 15, "new_endpoint_count": 19,
              "new_native_processes": 45, "old_module_count": 43,
              "old_native_processes": 0, "project_import_closure_count": 58}
          and len(control["modules"]) == len(target["modules"]) == 15
          and sum(len(row["endpoints"]) for row in control["modules"]) == 19
          and len(control["dependencies"]) == len(target["old_modules"]) == 43
          and control["dependency_compilations"] == control["dependency_replays"] == 0)
    check("current ordered modules and accepted dependency identities are exact",
          [row["module"] for row in control["modules"]] == [row["module"] for row in target["modules"]]
          and control["dependencies"] == target["old_modules"]
          and len(control["files"]) == 397
          and len(target["old_materials"]) == 91)
    return cfg, target, review, allowlist, control

def validate_provider_metadata(cfg, run, job, artifact, saved_root_job=False):
    o = cfg["original"]
    check("terminal original provider run",
          run["id"] == ORIGINAL_RUN and run["run_attempt"] == 1
          and run["head_sha"] == ORIGINAL_HEAD and run["head_branch"] == o["branch"]
          and run["path"] == o["workflow_path"] and run["workflow_id"] == o["workflow_id"]
          and run["event"] == "push" and run["status"] == "completed"
          and run["conclusion"] == "failure"
          and run["repository"]["full_name"] == REPOSITORY)
    check("terminal original job",
          job["id"] == ORIGINAL_JOB and job["run_id"] == ORIGINAL_RUN
          and job["name"] == "verify" and job["status"] == "completed"
          and job["conclusion"] == "failure")
    if saved_root_job:
        check("saved structured job wrapper has no invented head/attempt fields",
              set(job) == {"id", "name", "status", "conclusion", "run_id", "logs_url", "steps"}
              and job["logs_url"] is None)
    else:
        check("fresh job binds actual head and attempt",
              job["head_sha"] == ORIGINAL_HEAD and job["head_branch"] == o["branch"]
              and job["run_attempt"] == 1)
    steps = {row["number"]: row for row in job["steps"]}
    check("complete original ten-step identity",
          len(steps) == len(job["steps"]) == 10
          and set(steps) == {1, 2, 3, 4, 5, 6, 7, 8, 16, 17})
    expected = {
        3: ("Validate seven original contexts and copy43 accepted imports then prepare15 full19 targets", "success"),
        4: ("Hydrate the unchanged original accepted runtime", "success"),
        5: ("Compile15 new targets replay each same object and audit all19 complete endpoints", "failure"),
        6: ("Record actual workflow outcomes without publishing acceptance", "success"),
        7: ("Export exact allowlisted original bytes for remote custody", "success"),
        8: ("Preserve every original source object receipt and failure log", "success")}
    for number, (name, conclusion) in expected.items():
        check("exact terminal step " + str(number),
              steps[number]["name"] == name and steps[number]["status"] == "completed"
              and steps[number]["conclusion"] == conclusion)
    check("all remaining actual setup/cleanup steps succeeded",
          all(row["status"] == "completed" and row["conclusion"] == ("failure" if number == 5 else "success")
              for number, row in steps.items()))
    check("exact unexpired original artifact identity",
          artifact["id"] == ORIGINAL_ARTIFACT and artifact["name"] == o["artifact_name"]
          and artifact["size_in_bytes"] == o["outer"]["bytes"]
          and artifact["digest"] == "sha256:" + o["outer"]["sha256"]
          and artifact["expired"] is False
          and artifact["workflow_run"]["id"] == ORIGINAL_RUN
          and artifact["workflow_run"]["head_sha"] == ORIGINAL_HEAD
          and artifact["workflow_run"]["head_branch"] == o["branch"])
    return True

def acquire_metadata(client, cfg, packet, out):
    envelope = decode_json(read_regular(packet / "authority/ROOT_TERMINAL_PROVIDER_METADATA.json", 8388608))
    check("root recorded spent zero-byte log and unacquired archive",
          envelope["original_intake"]["log"] == 1 and envelope["original_intake"]["archive"] == 0
          and envelope["original_log_usable_bytes"] == 0 and envelope["original_archive_downloads"] == 0)
    saved = {}
    for kind in ("run", "jobs", "artifacts"):
        entry = envelope["metadata_bodies"][kind]
        raw = entry["content"].encode("utf-8")
        identity("exact root metadata body: " + kind, raw, entry["pins"])
        saved[kind] = decode_json(raw)
    check("saved job/artifact lists are singular",
          len(saved["jobs"]["jobs"]) == len(saved["artifacts"]["artifacts"]) == 1)
    validate_provider_metadata(cfg, saved["run"], saved["jobs"]["jobs"][0],
                               saved["artifacts"]["artifacts"][0], saved_root_job=True)
    paths = {"run": "/actions/runs/" + str(ORIGINAL_RUN),
             "jobs": "/actions/runs/" + str(ORIGINAL_RUN) + "/attempts/1/jobs?per_page=100",
             "artifacts": "/actions/runs/" + str(ORIGINAL_RUN) + "/artifacts?per_page=100"}
    fresh = {}
    for kind, path in paths.items():
        raw, fresh[kind] = client.request("GET", path)
        (out / ("PROVIDER_" + kind.upper() + ".json")).write_bytes(raw)
    check("complete fresh first-attempt job list",
          fresh["jobs"]["total_count"] == len(fresh["jobs"]["jobs"]) == 1)
    check("complete fresh artifact list",
          fresh["artifacts"]["total_count"] == len(fresh["artifacts"]["artifacts"]) == 1)
    validate_provider_metadata(cfg, fresh["run"], fresh["jobs"]["jobs"][0],
                               fresh["artifacts"]["artifacts"][0])
    return True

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

class RegularArchiveView:
    def __init__(self, infos):
        self.infos = infos

    def infolist(self):
        return self.infos

def direct_archive_inventory(archive, bounds):
    all_infos = archive.infolist()
    check("complete direct-upload member count", 0 < len(all_infos) <= bounds["member_count"])
    regular, directories, seen = [], [], set()
    for info in all_infos:
        if info.is_dir():
            name = info.filename
            check("one terminal slash on directory", name.endswith("/") and not name.endswith("//"))
            core = safe_name(name[:-1])
            check("unique safe directory entry", core not in seen and info.orig_filename == name)
            seen.add(core)
            mode = info.external_attr >> 16
            check("empty ordinary unencrypted directory",
                  stat.S_IFMT(mode) in (0, stat.S_IFDIR) and not (info.flag_bits & 1)
                  and info.file_size == 0 and info.CRC == 0
                  and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED))
            raw = bounded_member(archive, info, 0)
            directories.append({"path": name, "mode": mode, **digest(raw)})
        else:
            name = safe_name(info.filename)
            check("unique member including directory names", name not in seen)
            seen.add(name)
            regular.append(info)
    files = archive_inventory(RegularArchiveView(regular), "direct original ZIP", bounds)
    return files, directories

def data_observation(rows, label, value, detail=None):
    row = {"check": label, "passed": bool(value)}
    if detail is not None:
        row["detail"] = detail
    rows.append(row)
    return bool(value)

def inspect_original_records(target, control, inventory, selected_json, selection):
    observations, modules = [], []
    have = {row["path"]: row for row in selection}
    run_base = "r91-q5-whole-parent-fifteen-run/"
    prepare_base = "r91-q5-whole-parent-fifteen-prepare/packet/"
    preflight_base = "r91-q5-whole-parent-fifteen-preflight/"
    observed = lambda label, value, detail=None: data_observation(observations, label, value, detail)
    for rel, expected in control["files"].items():
        path = prepare_base + rel
        actual = inventory.get(path)
        observed("original prepared file: " + rel,
                 actual is not None and actual["bytes"] == expected["bytes"]
                 and actual["sha256"] == expected["sha256"])
    actual_prepared = {name[len(prepare_base):] for name in inventory if name.startswith(prepare_base)}
    observed("exact original prepared packet membership",
             actual_prepared == set(control["files"]) | {"control.json"})
    prepared_control = inventory.get(prepare_base + "control.json")
    observed("exact original prepared control bytes",
             prepared_control is not None
             and prepared_control["bytes"] == target["prepared_control"]["bytes"]
             and prepared_control["sha256"] == target["prepared_control"]["sha256"])
    for path in (prepare_base + "control.json", preflight_base + "control.json", run_base + "control.json"):
        observed("complete parsed control identity: " + path, selected_json.get(path) == control)
    for suffix, expected in target["expected_receipts"].items():
        actual = inventory.get(prepare_base + suffix)
        observed("exact original copy/source/context receipt: " + suffix,
                 actual is not None and actual["bytes"] == expected["bytes"]
                 and actual["sha256"] == expected["sha256"])
    old_material_rows = []
    for expected in target["old_materials"]:
        row = {"module": expected["module"], "suffix": expected["suffix"], "locations": []}
        rel = "work/" + expected["module"].replace(".", "/") + expected["suffix"]
        for base in (prepare_base, preflight_base, run_base):
            actual = inventory.get(base + rel)
            matches = actual is not None and actual["bytes"] == expected["bytes"] and actual["sha256"] == expected["sha256"]
            observed("copied old material: " + base + rel, matches)
            row["locations"].append({"path": base + rel, "present": actual is not None,
                                     "expected_match": matches, "actual": actual})
        old_material_rows.append(row)
    prep = selected_json.get("r91-q5-whole-parent-fifteen-prepare/preparation.json")
    observed("original preparation reports exact successful copy-only scope",
             isinstance(prep, dict) and prep.get("status") == "EXACT_FIFTEEN_TARGETS_NINETEEN_ENDPOINTS_PREPARED_NO_NATIVE"
             and prep.get("source_commit") == ORIGINAL_HEAD and str(prep.get("workflow_run")) == str(ORIGINAL_RUN)
             and prep.get("control_sha256") == target["prepared_control"]["sha256"]
             and prep.get("copied_old_module_count") == 43 and prep.get("copied_old_file_count") == 91
             and prep.get("native_processes") == prep.get("dependency_compilations") == prep.get("dependency_replays") == 0)
    preflight = selected_json.get(preflight_base + "result.json")
    observed("original preflight reports zero native processes",
             isinstance(preflight, dict) and preflight.get("status") == "PREPARED_ONLY"
             and preflight.get("native_processes") == 0 and preflight.get("accepted_modules") == [])
    outcomes = selected_json.get("r91-q5-whole-parent-fifteen-job-outcomes.json")
    observed("original workflow outcome identity",
             isinstance(outcomes, dict) and outcomes.get("source_commit") == ORIGINAL_HEAD
             and str(outcomes.get("workflow_run")) == str(ORIGINAL_RUN)
             and str(outcomes.get("workflow_attempt")) == "1"
             and outcomes.get("repository") == REPOSITORY
             and outcomes.get("outcomes") == {"PREPARE_OUTCOME": "success",
                 "RUNTIME_OUTCOME": "success", "NATIVE_OUTCOME": "failure"}
             and outcomes.get("canonical_acceptance_claimed") is False)
    overall = selected_json.get(run_base + "result.json")
    progress = selected_json.get(run_base + "progress.json")
    observed("failed original result binds source/run",
             isinstance(overall, dict) and overall.get("status") == "FAILED"
             and overall.get("source_commit") == ORIGINAL_HEAD and str(overall.get("workflow_run")) == str(ORIGINAL_RUN))
    claimed_prefix = overall.get("accepted_modules", []) if isinstance(overall, dict) else []
    observed("original reported prefix is a list", isinstance(claimed_prefix, list))
    if not isinstance(claimed_prefix, list):
        claimed_prefix = []
    prefix_names = [row.get("module") if isinstance(row, dict) else None for row in claimed_prefix]
    expected_names = [row["module"] for row in target["modules"]]
    observed("reported prefix preserves the original target order",
             prefix_names == expected_names[:len(prefix_names)] and len(prefix_names) <= 15)
    if isinstance(progress, dict):
        observed("progress and final original prefix agree", progress.get("accepted_modules") == claimed_prefix)
    failed_module = overall.get("failed_module") if isinstance(overall, dict) else None
    failed_index = expected_names.index(failed_module) if failed_module in expected_names else None
    for index, row in enumerate(target["modules"]):
        directory = run_base + row["directory"] + "/"
        stages = []
        stage_records = []
        result = selected_json.get(directory + "result.json")
        obj = inventory.get(run_base + row["object_path"])
        source_pin = inventory.get(run_base + row["source_path"])
        if source_pin is not None:
            observed("original run source: " + row["module"],
                     source_pin["bytes"] == row["source"]["bytes"]
                     and source_pin["sha256"] == row["source"]["sha256"])
        imported_audit = inventory.get(directory + "ImportedAudit.lean")
        if imported_audit is not None:
            observed("original full imported audit: " + row["module"],
                     imported_audit["bytes"] == row["audit"]["bytes"]
                     and imported_audit["sha256"] == row["audit"]["sha256"])
        reuse_path = directory + "evidence/dependency-reuse.json"
        reuse = selected_json.get(reuse_path)
        if isinstance(reuse, dict):
            observed("original old43 copy-only reuse: " + row["module"],
                     reuse.get("original_dependencies") == control["dependencies"]
                     and reuse.get("dependency_compilations") == reuse.get("dependency_replays") == 0)
        for stage in ("compile", "replay", "audit"):
            record_path = directory + "evidence/" + stage + ".json"
            log_path = directory + "evidence/" + stage + ".log"
            record = selected_json.get(record_path)
            item = {"stage": stage, "receipt_path": record_path,
                    "receipt_custody": have[record_path]["status"],
                    "log_path": log_path, "log_custody": have[log_path]["status"],
                    "record": record, "acceptance_claimed": False}
            if isinstance(record, dict):
                stage_records.append(record)
                log = inventory.get(log_path)
                observed("original stage/log binding: " + row["module"] + "/" + stage,
                         record.get("stage") == stage
                         and record.get("source_sha256") == row["source"]["sha256"]
                         and record.get("audit_source_sha256") == row["audit"]["sha256"]
                         and record.get("limits") == target["native_limits"]
                         and record.get("LEAN_NUM_THREADS") == "1"
                         and log is not None and record.get("log_sha256") == log["sha256"])
                if reuse_path in inventory:
                    observed("stage binds original reuse record: " + row["module"] + "/" + stage,
                             record.get("dependency_reuse_sha256") == inventory[reuse_path]["sha256"])
                if record.get("object_sha256") is not None:
                    observed("original stage/object binding: " + row["module"] + "/" + stage,
                             obj is not None and record.get("object_sha256") == obj["sha256"]
                             and record.get("object_bytes") == obj["bytes"])
                if stage in ("replay", "audit") and record.get("status") == "PASS":
                    observed("reported successful stage used the same object: " + row["module"] + "/" + stage,
                             record.get("input_object_sha256") == record.get("object_sha256") and obj is not None)
            stages.append(item)
        if isinstance(result, dict):
            observed("original module-result identity: " + row["module"],
                     result.get("module") == row["module"] and result.get("source_commit") == ORIGINAL_HEAD
                     and str(result.get("workflow_run")) == str(ORIGINAL_RUN))
            if result.get("status") == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS":
                observed("original module's claimed full3-stage record is internally bound: " + row["module"],
                         len(stage_records) == 3 and [r.get("stage") for r in stage_records] == ["compile", "replay", "audit"]
                         and all(r.get("status") == "PASS" and r.get("exit_code") == 0 for r in stage_records)
                         and result.get("records") == stage_records and result.get("endpoints") == row["endpoints"]
                         and result.get("explicit_type_examples") == control["modules"][index]["type_examples"]
                         and result.get("full_type_examples") == len(row["endpoints"])
                         and result.get("audit_sha256") == row["audit"]["sha256"]
                         and result.get("source_sha256") == row["source"]["sha256"]
                         and result.get("control_sha256") == target["prepared_control"]["sha256"]
                         and result.get("driver_sha256") == target["driver"]["sha256"]
                         and result.get("native_processes") == 3
                         and result.get("dependency_compilations") == result.get("dependency_replays") == 0
                         and obj is not None and result.get("object_sha256") == obj["sha256"])
        absence_label = "ORIGINAL_STAGE_RECORDS_PRESENT" if stage_records else "NO_ORIGINAL_STAGE_RECORDS_PRESENT"
        if not stage_records and failed_index is not None and index > failed_index:
            absence_label = "NO_RECORDS_AFTER_ORIGINAL_REPORTED_FAILURE"
        modules.append({"index": index, "module": row["module"], "status": absence_label,
                        "absence_is_not_a_new_execution_claim": True,
                        "original_reported_result": result, "stages": stages,
                        "object": obj, "trace": inventory.get(run_base + row["trace_path"]),
                        "full_endpoint_count": len(row["endpoints"]), "acceptance_claimed": False})
    return {"status": "ORIGINAL_RECORDS_PROJECTED_AS_DATA_ONLY",
            "observations": observations, "failed_observations": [row for row in observations if not row["passed"]],
            "reported_failed_module": failed_module, "reported_prefix": claimed_prefix,
            "reported_prefix_is_not_collector_acceptance": True, "modules": modules,
            "copied_old_materials": old_material_rows, "native_processes_launched": 0,
            "old_native_processes_launched": 0, "new_acceptance": 0}

def inspect_archive(cfg, target, control, allowlist, raw, publisher, out, state):
    state["archive_layout"] = "DIRECT_UPLOAD_PATHS_NO_NESTED_ZIP_REQUIRED_OR_EXECUTED"
    state["inventory"] = {}
    state["directories"] = []
    state["selection"] = [{"path": name, "limit_bytes": cap, "status": "UNINSPECTED"} for name, cap in allowlist]
    selected_json = {}
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        infos, directories = direct_archive_inventory(archive, cfg["bounds"])
        state["directories"] = directories
        for name, info in infos.items():
            body = bounded_member(archive, info, cfg["bounds"]["member_bytes"])
            state["inventory"][name] = {"path": name, "mode": info.external_attr >> 16,
                                       "compressed_bytes": info.compress_size, **digest(body)}
        state["full_archive_crc_checked"] = True
        inventory_raw = json_bytes({"files": list(state["inventory"].values()), "directories": directories,
                                    "complete_crc": True, "outer": digest(raw)})
        (out / "ARCHIVE_INVENTORY.json").write_bytes(inventory_raw)
        publisher.add_bytes("ARCHIVE_INVENTORY.json", inventory_raw)
        for number, (name, cap) in enumerate(allowlist):
            record = {"index": number, "path": name, "limit_bytes": cap}
            if name not in infos:
                record["status"] = "ABSENT_FROM_ORIGINAL_ARCHIVE"
            elif infos[name].file_size > cap:
                record.update(status="SKIPPED_LITERAL_FILE_LIMIT",
                              original=state["inventory"][name],
                              complete_body_preserved_in_raw_zip=True)
            else:
                body = bounded_member(archive, infos[name], cap)
                check("selected body agrees with full CRC inventory",
                      digest(body)["sha256"] == state["inventory"][name]["sha256"])
                publication_path = "original/" + name
                record.update(status="PRESENT_EXACT", publication_path=publication_path,
                              **publisher.add_bytes(publication_path, body))
                if name.endswith(".json"):
                    try:
                        selected_json[name] = decode_json(body)
                        record["json_status"] = "PARSED_DATA_ONLY"
                    except Exception as exc:
                        record["json_status"] = "MALFORMED_OR_DUPLICATE_KEY_JSON"
                        record["json_error_type"] = type(exc).__name__
            state["selection"][number] = record
        check("all literal entries retain exact order and a terminal custody status",
              len(state["selection"]) == 242
              and [row["path"] for row in state["selection"]] == [row[0] for row in allowlist]
              and all(row["status"] != "UNINSPECTED" for row in state["selection"]))
    projection = inspect_original_records(target, control, state["inventory"], selected_json, state["selection"])
    state["record_projection"] = projection
    state["status"] = "COMPLETE_ARCHIVE_AND_242_ENTRY_CUSTODY_DATA_ONLY"
    state["semantic_consistency_passed"] = not projection["failed_observations"]
    state["new_acceptance"] = 0
    return state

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
            "message": "DATA only: preserve Native15 original 51948832002 attempt 1 without theorem admission",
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

def phase_configuration(cfg, key):
    result = dict(cfg)
    result["publication"] = dict(cfg["publication"])
    result["publication"]["output_root"] = cfg["publication"][key]
    return result

def finish_phase(publisher, cfg, phase, parent_trees, out):
    publisher.add_bytes("BLOB_READBACKS.json", json_bytes({
        "completed_readbacks": list(publisher.readbacks),
        "qualification": "This record precedes its own blob and the following tree/commit writes; no self-reference is claimed."}))
    result = publisher.finish(phase_configuration(cfg, phase), parent_trees)
    (out / (phase.upper() + "_PUBLICATION.json")).write_bytes(json_bytes(result))
    print("P196_NATIVE15_DATA_PHASE=" + json.dumps({"phase": phase, "publication": result,
          "original_artifact_requests": NETWORK["original_artifact_requests"],
          "native_acceptance": None, "new_acceptance": 0}, separators=(",", ":")), flush=True)
    return result

def publish_reservation(client, cfg, review, parent_trees, out):
    check("reservation precedes any original archive call", NETWORK["original_artifact_requests"] == 0)
    publisher = DetachedPublisher(client)
    reservation = {
        "schema": 1, "status": "ROOT_AUTHORIZED_BUDGET_RESERVED_BEFORE_PROVIDER_CALL",
        "original": cfg["original"], "root_counter_owner": "/root",
        "collector_source_commit": os.environ["GITHUB_SHA"],
        "reviewed_inactive_candidate": review["candidate"]["commit"],
        "archive_requests_at_reservation": 0, "one_attempt_budget": 1,
        "automatic_retries": 0, "log_requests": 0, "ref_updates": 0,
        "no_cross_run_lock_is_claimed": True,
        "one_activation_is_enforced_by_root_and_the_exact_first_push_workflow": True}
    (out / "REMOTE_ACQUISITION_RESERVATION.json").write_bytes(json_bytes(reservation))
    publisher.add_bytes("ACQUISITION_RESERVATION.json", json_bytes(reservation))
    return finish_phase(publisher, cfg, "reservation_root", parent_trees, out)

def publish_raw_archive(publisher, cfg, packet, original_raw, reservation, parent_trees, out):
    pin = digest(original_raw)
    complete = (pin["bytes"] == cfg["original"]["outer"]["bytes"]
                and pin["sha256"] == cfg["original"]["outer"]["sha256"])
    chunks = {"schema": 1, "original": cfg["original"], "normalization": "NONE",
              "archive_parse_attempted": False, "archive_crc_checked": False,
              "original_identity_matches_root": complete,
              "partial_or_mismatched_transfer_preserved": not complete,
              "raw": publisher.add_chunks("raw_outer", original_raw, cfg["bounds"]["chunk_bytes"])}
    (out / "ARCHIVE_CHUNKS.json").write_bytes(json_bytes(chunks))
    publisher.add_bytes("ARCHIVE_CHUNKS.json", json_bytes(chunks))
    publisher.add_bytes("ROOT_RESERVATION.json", json_bytes(reservation))
    for name in ("PROVIDER_RUN.json", "PROVIDER_JOBS.json", "PROVIDER_ARTIFACTS.json",
                 "ACQUISITION_ATTEMPT.json", "TRANSFER_RECEIPT.json"):
        path = out / name
        if path.is_file() and not path.is_symlink():
            publisher.add_bytes(name, read_regular(path, cfg["bounds"]["metadata_bytes"]))
    for name in ("INPUTS.json", cfg["review"]["file"], "collect_original.py", "TARGET_BINDINGS.json",
                 "CONSOLE_ALLOWLIST.json", "WORKFLOW.yml",
                 "authority/ROOT_TERMINAL_PROVIDER_METADATA.json",
                 "authority/EXPECTED_PREPARED_CONTROL.json"):
        publisher.add_bytes("collector/" + name, read_regular(packet / safe_name(name), cfg["bounds"]["metadata_bytes"]))
    publisher.add_bytes("RAW_CUSTODY_STATUS.json", json_bytes({
        "status": "RAW_ORIGINAL_BYTES_PRESERVED_BEFORE_INTERPRETATION",
        "complete_original_identity": complete, "actual": pin, "expected": cfg["original"]["outer"],
        "native_acceptance": None, "new_acceptance": 0, "archive_code_executed": False,
        "network_before_commit": dict(NETWORK)}))
    return finish_phase(publisher, cfg, "raw_root", parent_trees, out)

def publish_interpretation(publisher, cfg, state, raw_publication, reservation, parent_trees, out):
    state["raw_custody"] = raw_publication
    state["reservation_custody"] = reservation
    state["native_acceptance"] = None
    state["new_acceptance"] = 0
    state["archive_code_executed"] = False
    state["native_processes_launched"] = 0
    state["old_native_processes_launched"] = 0
    state["network_before_final_publication"] = dict(NETWORK)
    publisher.add_bytes("RAW_CUSTODY_REFERENCE.json", json_bytes(raw_publication))
    publisher.add_bytes("ALLOWLIST_242_STATUS.json", json_bytes(state["selection"]))
    publisher.add_bytes("ORIGINAL_RECORD_PROJECTION.json", json_bytes(state.get("record_projection", {
        "status": "NOT_COMPLETED", "new_acceptance": 0})))
    if "ARCHIVE_INVENTORY.json" not in publisher.rows:
        publisher.add_bytes("PARTIAL_ARCHIVE_INVENTORY.json", json_bytes({
            "files": list(state.get("inventory", {}).values()), "directories": state.get("directories", []),
            "complete_crc": state.get("full_archive_crc_checked", False)}))
    publisher.add_bytes("DATA_INTERPRETATION.json", json_bytes(state))
    publisher.add_bytes("DATA_CHECKS.json", json_bytes({
        "checks": list(CHECKS), "qualification": "DATA-only checks before final publication.",
        "failed": [row for row in CHECKS if not row["passed"]]}))
    (out / "DATA_INTERPRETATION.json").write_bytes(json_bytes(state))
    return finish_phase(publisher, cfg, "semantic_root", parent_trees, out)

def main():
    check("exact DATA collector arguments", len(sys.argv) == 3)
    packet = Path(sys.argv[1]).absolute()
    out = Path(sys.argv[2]).absolute()
    check("DATA output is outside the checked-out packet", out != packet and packet not in out.parents)
    check("fresh output directory", not out.exists())
    out.mkdir(parents=True, exist_ok=False)
    report = {"schema": 1, "status": "DATA_PRESERVATION_INCOMPLETE",
              "original_run_id": ORIGINAL_RUN, "original_job_id": ORIGINAL_JOB,
              "original_artifact_id": ORIGINAL_ARTIFACT, "native_acceptance": None,
              "new_acceptance": 0, "P196_status": "UNDECIDED"}
    cfg = client = target = control = parent_trees = original_raw = None
    reservation = raw_publication = semantic_publication = None
    raw_publisher = None
    raw_publication_attempted = False
    state = {"status": "SEMANTIC_INTERPRETATION_NOT_STARTED", "full_archive_crc_checked": False}
    exit_code = 1
    try:
        cfg, target, review, allowlist, control = preflight(packet)
        state["selection"] = [{"path": name, "limit_bytes": cap, "status": "UNINSPECTED"} for name, cap in allowlist]
        parent_trees = decode_json(read_regular(packet / "PARENT_TREES.json", 8388608))
        client = GitHub(os.environ.get("GITHUB_TOKEN"), cfg["bounds"]["api_json_bytes"])
        unused, activation = client.request("GET", "/git/commits/" + os.environ["GITHUB_SHA"])
        check("sole-parent root activation of the current independent review",
              activation["sha"] == os.environ["GITHUB_SHA"]
              and [row["sha"] for row in activation["parents"]] == [review["candidate"]["commit"]])
        acquire_metadata(client, cfg, packet, out)
        reservation = publish_reservation(client, cfg, review, parent_trees, out)
        original_raw = client.download_original_once(cfg, out)
        raw_publication_attempted = True
        raw_publisher = DetachedPublisher(client)
        raw_publication = publish_raw_archive(raw_publisher, cfg, packet, original_raw,
                                              reservation, parent_trees, out)
        check("raw complete remote custody is established before opening the ZIP",
              raw_publication is not None and NETWORK["original_artifact_completed_transfers"] == 1)
        semantic_publisher = DetachedPublisher(client)
        try:
            inspect_archive(cfg, target, control, allowlist, original_raw, semantic_publisher, out, state)
        except Exception as exc:
            state["status"] = "SEMANTIC_INTERPRETATION_FAILED_RAW_ARCHIVE_ALREADY_PRESERVED"
            state["error"] = {"type": type(exc).__name__,
                              "message": str(exc) if isinstance(exc, RuntimeError)
                              else "Bounded ZIP or DATA interpretation failed; raw custody is unchanged."}
        semantic_publication = publish_interpretation(semantic_publisher, cfg, state, raw_publication,
                                                      reservation, parent_trees, out)
        report["status"] = state["status"]
        if state["status"] == "COMPLETE_ARCHIVE_AND_242_ENTRY_CUSTODY_DATA_ONLY" and state.get("semantic_consistency_passed"):
            exit_code = 0
    except Exception as exc:
        report["collector_error"] = {"type": type(exc).__name__,
            "message": str(exc) if isinstance(exc, RuntimeError)
            else "DATA operation failed; no automatic acquisition or publication retry."}
        if client is not None and cfg is not None and not raw_publication_attempted and NETWORK["original_artifact_requests"] == 1:
            try:
                partial = out / "ORIGINAL_ARTIFACT.zip"
                original_raw = read_regular(partial, cfg["bounds"]["archive_bytes"]) if partial.is_file() else b""
                raw_publication_attempted = True
                raw_publisher = DetachedPublisher(client)
                raw_publication = publish_raw_archive(raw_publisher, cfg, packet, original_raw,
                                                      reservation, parent_trees, out)
                report["status"] = "PARTIAL_OR_MISMATCHED_TRANSFER_PRESERVED_DATA_ONLY"
            except Exception as extra:
                report["failure_preservation_error"] = {"type": type(extra).__name__,
                    "message": str(extra) if isinstance(extra, RuntimeError)
                    else "Detached raw preservation incomplete; wrapper retains captured local bytes."}
    finally:
        report.update(reservation=reservation, raw_publication=raw_publication,
                      semantic_publication=semantic_publication, final_network_counts=dict(NETWORK),
                      full_archive_crc_checked=state.get("full_archive_crc_checked", False),
                      semantic_consistency_passed=state.get("semantic_consistency_passed", False),
                      native_acceptance=None, new_acceptance=0, ref_updates=NETWORK["ref_requests"],
                      new_Lean_checker_controller_helper_model_processes=0, exit_code=exit_code)
        if raw_publisher is not None:
            report["raw_blob_readbacks_completed"] = list(raw_publisher.readbacks)
        report["failed_checks"] = [row for row in CHECKS if not row["passed"]]
        (out / "FINAL_DATA_RESULT.json").write_bytes(json_bytes(report))
        (out / "ALL_DATA_CHECKS.json").write_bytes(json_bytes(CHECKS))
        print("P196_NATIVE15_ORIGINAL_DATA_CUSTODY_JSON=" + json.dumps({
            "status": report["status"], "reservation": reservation, "raw_publication": raw_publication,
            "semantic_publication": semantic_publication, "original_run_id": ORIGINAL_RUN,
            "original_artifact_id": ORIGINAL_ARTIFACT, "network": NETWORK,
            "full_archive_crc_checked": report["full_archive_crc_checked"],
            "check_count": len(CHECKS), "failed_checks": len(report["failed_checks"]),
            "native_acceptance": None, "new_acceptance": 0, "exit_code": exit_code},
            separators=(",", ":")), flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
