#!/usr/bin/env python3
"""Recover only pinned checkpoint100 dependency bytes; execute no archive member."""
from __future__ import annotations
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import resource
import signal
import stat
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

CASE = "d64b-actual196-checkpoint100-object-recovery01"
REPO = "taco-jpg/p196-algorithm"
ROOT = Path(__file__).resolve().parent
OUT = ROOT / "recovery01"
STATE = {"case_id": CASE, "status": "STARTING", "artifact_api_gets": 0,
         "credential_free_storage_gets": 0, "archive_results": [], "modules": [],
         "selected_bytes": 0, "metadata_bytes": 0, "compressed_object_bytes": 0,
         "compiler_invocations": 0, "solver_invocations": 0,
         "job_log_requests": 0, "ref_operations": 0, "automatic_retries": 0}
PUBLIC = []
START = time.monotonic()

def need(ok, message):
    if not ok:
        raise ValueError(message)

def pins(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def matches(raw, pin):
    actual = pins(raw)
    return all(actual[k] == v for k, v in pin.items()
               if k in ("bytes", "sha256", "git_blob") and v is not None)

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode()

def write_new(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(raw)

def write_state():
    STATE["elapsed_seconds"] = time.monotonic() - START
    temp = OUT / "result.next.json"
    temp.write_bytes(json_bytes(STATE))
    os.replace(temp, OUT / "result.json")

def publish_file(relative, raw, role):
    need(len(raw) <= 2 * 1024 * 1024, "Publication member exceeds 2 MiB")
    write_new(OUT / relative, raw)
    PUBLIC.append({"path": relative, "pin": pins(raw), "role": role})

def retain_http_error(exc, phase):
    raw = exc.read(1024 * 1024 + 1)
    truncated = len(raw) > 1024 * 1024
    raw = raw[:1024 * 1024]
    name = "http_errors/%02d_%s.bin" % (len(STATE.get("http_errors", [])), phase)
    write_new(OUT / name, raw)
    STATE.setdefault("http_errors", []).append({
        "phase": phase, "http_status": exc.code, "body": pins(raw),
        "path": name, "truncated": truncated, "credentials_or_location_headers_saved": False})
    exc.close()
    write_state()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def api_redirect(spec, token):
    need(STATE["artifact_api_gets"] < 4, "Artifact API budget exhausted")
    endpoint = "https://api.github.com/repos/" + REPO + "/actions/artifacts/" + str(spec["id"]) + "/zip"
    need(spec["download_endpoint"] == endpoint, "Unexpected artifact endpoint")
    STATE["artifact_api_gets"] += 1
    write_state()
    req = urllib.request.Request(endpoint, headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": CASE})
    try:
        response = urllib.request.build_opener(NoRedirect).open(req, timeout=60)
    except urllib.error.HTTPError as exc:
        if exc.code != 302:
            retain_http_error(exc, "artifact_api")
            raise ValueError("Artifact endpoint did not return required 302")
        location = exc.headers.get("Location", "")
        exc.close()
    else:
        response.close()
        raise ValueError("Artifact endpoint unexpectedly returned without 302")
    u = urllib.parse.urlsplit(location)
    need(u.scheme == "https" and u.hostname and not u.username and not u.password
         and u.port in (None, 443), "Storage URL must be credential-free HTTPS")
    need(u.hostname.endswith(".blob.core.windows.net")
         or u.hostname.endswith(".actions.githubusercontent.com")
         or u.hostname.endswith(".githubusercontent.com")
         or u.hostname.endswith(".amazonaws.com"), "Unexpected artifact storage host")
    STATE["archive_results"][-1]["redirect"] = {
        "status": 302, "storage_host": u.hostname,
        "location_sha256": hashlib.sha256(location.encode()).hexdigest(),
        "authorization_forwarded": False}
    write_state()
    return location

def download(spec, location):
    need(STATE["credential_free_storage_gets"] < 4, "Storage GET budget exhausted")
    STATE["credential_free_storage_gets"] += 1
    write_state()
    # A new request and opener: no Authorization, cookies or forwarded credentials.
    req = urllib.request.Request(location, headers={"User-Agent": CASE})
    path = OUT / "raw_archives" / (str(spec["id"]) + ".zip")
    path.parent.mkdir(parents=True, exist_ok=True)
    digest, count = hashlib.sha256(), 0
    try:
        response = urllib.request.build_opener(NoRedirect).open(req, timeout=120)
    except urllib.error.HTTPError as exc:
        retain_http_error(exc, "storage_get")
        raise ValueError("Storage GET returned an HTTP error") from None
    with response:
        need(response.status == 200, "Storage response must be 200 without redirect")
        with path.open("xb") as f:
            while True:
                chunk = response.read(1024 * 1024)
                if not chunk:
                    break
                count += len(chunk)
                need(count <= spec["bytes"], "ZIP exceeds exact saved byte count")
                f.write(chunk)
                digest.update(chunk)
    need(count == spec["bytes"] and digest.hexdigest() == spec["sha256"],
         "ZIP bytes or SHA256 differ from saved artifact")
    STATE["archive_results"][-1]["zip"] = {"bytes": count, "sha256": digest.hexdigest()}
    write_state()
    return path

def safe_zip(z):
    infos = z.infolist()
    need(len(infos) <= 10000, "ZIP entry limit exceeded")
    seen = set()
    for i in infos:
        name = i.filename
        p = PurePosixPath(name)
        need(name and not name.startswith("/") and "\\" not in name and "\0" not in name
             and ":" not in p.parts[0] and ".." not in p.parts, "Unsafe ZIP member name")
        need(name not in seen, "Duplicate ZIP member")
        seen.add(name)
        need(stat.S_IFMT(i.external_attr >> 16) in (0, stat.S_IFREG, stat.S_IFDIR),
             "ZIP symlink or special member")
        need(not (i.flag_bits & 1), "Encrypted ZIP member")
        need(i.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
             "Unsupported ZIP compression")
    return {i.filename: i for i in infos}

def read_selected(z, infos, name, limits, metadata=False):
    need(name in infos and not infos[name].is_dir(), "Required selected member missing")
    info = infos[name]
    need(0 <= info.file_size <= limits["per_member_bytes"], "Selected member exceeds bound")
    need(STATE["selected_bytes"] + info.file_size <= limits["total_selected_bytes"],
         "Total selected bytes exceed bound")
    if metadata:
        need(STATE["metadata_bytes"] + info.file_size <= limits["total_metadata_bytes"],
             "Metadata bytes exceed bound")
    with z.open(info) as f:
        raw = f.read(info.file_size + 1)
        need(len(raw) == info.file_size and not f.read(1), "Selected member size mismatch")
    STATE["selected_bytes"] += len(raw)
    if metadata:
        STATE["metadata_bytes"] += len(raw)
    return raw

def unique_rows(rows, key):
    result = {}
    for row in rows:
        need(row[key] not in result, "Duplicate metadata row")
        result[row[key]] = row
    return result

def report_guard(report, spec):
    need(report.get("status") == "passed", "Original verification report is not passed")
    need(report.get("source_commit") == spec["report_source_commit"], "Original report source mismatch")
    replay = report["phases"]["kernel_replay"]
    need(replay["status"] == "passed" and replay.get("incomplete_count") == 0,
         "Original kernel acceptance is incomplete")
    need(report["phases"]["build"]["status"] == "passed", "Original build was not passed")
    return replay["accepted_module_keys"]

def preserve_object(spec, row, source, obj, trace, toolchain):
    object_pin = pins(obj)
    compressed = gzip.compress(obj, compresslevel=6, mtime=0)
    STATE["compressed_object_bytes"] += len(compressed)
    need(STATE["compressed_object_bytes"] <= 67108864, "Compressed object budget exceeded")
    compressed_pin = pins(compressed)
    chunks = [compressed[i:i + 786432] for i in range(0, len(compressed), 786432)]
    need(chunks, "Empty compressed object")
    prefix = "objects/" + row["module"].replace(".", "/")
    part_pins = []
    for i, chunk in enumerate(chunks):
        record = {"schema": "d64b-recovered-object-part-v1", "case_id": CASE,
                  "artifact_id": spec["id"], "module": row["module"],
                  "source": pins(source), "object": object_pin,
                  "accepted_key": row["accepted_key"], "toolchain": pins(toolchain),
                  "codec": "gzip-then-base64-parts", "compressed": compressed_pin,
                  "part_index": i, "part_count": len(chunks), "part_raw": pins(chunk),
                  "body_base64": base64.b64encode(chunk).decode("ascii")}
        raw = json_bytes(record)
        name = prefix + "/part%04d.json" % i
        publish_file(name, raw, "complete_object_part")
        part_pins.append({"path": name, "pin": pins(raw)})
    publish_file(prefix + "/source.lean", source, "source_identity_evidence")
    if trace is not None:
        publish_file(prefix + "/module.trace", trace, "accepted_key_trace")
    return {"module": row["module"], "artifact_id": spec["id"],
            "source": pins(source), "object": object_pin,
            "trace": pins(trace) if trace is not None else None,
            "accepted_key": row["accepted_key"], "toolchain": pins(toolchain),
            "parts": part_pins, "kernel_replay": False, "mathematical_credit": 0}

def extract_archive(spec, path, limits):
    with zipfile.ZipFile(path) as z:
        infos = safe_zip(z)
        metadata = {}
        for name in spec["metadata_members"]:
            raw = read_selected(z, infos, name, limits, metadata=True)
            metadata[name] = raw
            publish_file("metadata/" + str(spec["id"]) + "/" + name, raw, "original_archive_metadata")
        if spec["format"] == "A6_DEPENDENCY_CLOSURE":
            manifest = json.loads(metadata["manifest.json"])
            report_raw = metadata["verification.json"]
            report = json.loads(report_raw)
            ledger_raw = metadata["kernel-replay-ok.json"]
            ledger = json.loads(ledger_raw)
            binding = json.loads(metadata["native_replay_ledger_binding.json"])
            toolchain = metadata["lean/lean-toolchain"]
            need(manifest["source_commit"] == spec["head"]
                 and str(manifest["run_id"]) == str(spec["run_id"])
                 and str(manifest["run_attempt"]) == str(spec["attempt"]), "A6 original identity mismatch")
            need(manifest["gate_status"] == "passed"
                 and manifest["report_source_commit"] == spec["report_source_commit"],
                 "A6 manifest does not bind the passed original report")
            need(manifest["report_sha256"] == pins(report_raw)["sha256"]
                 and manifest["toolchain_file_sha256"] == pins(toolchain)["sha256"],
                 "A6 metadata digest mismatch")
            need(binding["status"] == "EXACT_OFFICIAL_LEDGER_COPY"
                 and binding["source_commit"] == spec["head"]
                 and str(binding["run_id"]) == str(spec["run_id"])
                 and binding["ledger_sha256"] == pins(ledger_raw)["sha256"]
                 and binding["report_sha256"] == pins(report_raw)["sha256"],
                 "A6 official ledger binding mismatch")
            exported = unique_rows(manifest["modules"], "module")
        else:
            receipt_name, toolchain_name, report_name = spec["metadata_members"]
            manifest = json.loads(metadata[receipt_name])
            report_raw = metadata[report_name]
            report = json.loads(report_raw)
            toolchain = metadata[toolchain_name]
            need(manifest["schema"] == spec["receipt_schema"]
                 and manifest["source_commit"] == spec["report_source_commit"],
                 "Accepted export schema or original source mismatch")
            need(manifest["report_sha256"] == pins(report_raw)["sha256"]
                 and manifest["toolchain_sha256"] == pins(toolchain)["sha256"],
                 "Accepted export metadata digest mismatch")
            exported = unique_rows(manifest["modules"], "module")
            need(set(exported) == {r["module"] for r in spec["modules"]},
                 "Accepted export module set differs from the exact input")
            ledger = None
        toolchain_text = toolchain.decode("utf-8").strip()
        need(toolchain_text and report.get("toolchain") == toolchain_text,
             "Report toolchain differs from exported bytes")
        accepted = report_guard(report, spec)
        observed = []
        for row in spec["modules"]:
            module = row["module"]
            need(module in exported and accepted.get(module) == row["accepted_key"],
                 "Selected module lacks exact saved original acceptance")
            rec = exported[module]
            source = read_selected(z, infos, row["source_member"], limits)
            obj = read_selected(z, infos, row["object_member"], limits)
            trace = None
            if row["trace_member"] in infos:
                trace = read_selected(z, infos, row["trace_member"], limits)
            need(not row["trace_required"] or trace is not None, "Required trace missing")
            need(matches(source, row["source"]), "Current exact source identity mismatch")
            need(matches(obj, row["object"]), "Saved exact object identity mismatch")
            if row["trace"] is not None:
                need(trace is not None and matches(trace, row["trace"]), "Saved trace identity mismatch")
            if spec["format"] == "A6_DEPENDENCY_CLOSURE":
                file_map = unique_rows(rec["files"], "path")
                for name, raw in [(row["source_member"], source), (row["object_member"], obj)]:
                    need(name in file_map and matches(raw, file_map[name]), "A6 exported member mismatch")
                need((row["trace_member"] in file_map) == (trace is not None), "A6 trace presence mismatch")
                if trace is not None:
                    need(matches(trace, file_map[row["trace_member"]]), "A6 exported trace mismatch")
                need(rec["source_sha256"] == row["source"]["sha256"]
                     and rec["olean_sha256"] == pins(obj)["sha256"]
                     and rec["computed_kernel_key"] == row["accepted_key"]
                     and rec["reported_kernel_key"] == row["accepted_key"]
                     and ledger.get(module) == row["accepted_key"], "A6 accepted identity mismatch")
            else:
                files = rec["files"]
                need(rec["accepted_key"] == row["accepted_key"], "Exported accepted key mismatch")
                need(matches(source, files["source.lean"]) and matches(obj, files["module.olean"]),
                     "Accepted source/object manifest mismatch")
                need(("module.trace" in files) == (trace is not None), "Accepted trace presence mismatch")
                if trace is not None:
                    need(matches(trace, files["module.trace"]), "Accepted trace manifest mismatch")
            key = hashlib.sha256(toolchain_text.encode())
            key.update(obj)
            if trace is not None:
                key.update(trace)
            need(key.hexdigest() == row["accepted_key"], "Recovered bytes do not reproduce accepted key")
            recovered = preserve_object(spec, row, source, obj, trace, toolchain)
            STATE["modules"].append(recovered)
            observed.append(module)
            write_state()
        STATE["archive_results"][-1].update({
            "status": "VALIDATED_SELECTED_BYTES", "selected_modules": observed,
            "toolchain": pins(toolchain), "toolchain_text": toolchain_text,
            "verification_report": pins(report_raw), "zip_entries": len(infos)})
        write_state()

def release_guard():
    need(os.environ.get("GITHUB_REPOSITORY") == REPO, "Wrong repository")
    need(os.environ.get("GITHUB_REF") == "refs/heads/research/" + CASE, "Wrong literal branch")
    need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Rerun is not authorized")
    release_raw = (ROOT / "root_release.json").read_bytes()
    release = json.loads(release_raw)
    need(release["schema"] == "d64b-checkpoint100-object-recovery-root-release-v1"
         and release["case_id"] == CASE and release["execution_authorized"] is True
         and release["independent_review_passed"] is True, "Exact Root release required")
    need(set(release["controls"]) == {"extract.py", "publish.py", "input.json"},
         "Unexpected released controls")
    for name, pin in release["controls"].items():
        need(matches((ROOT / name).read_bytes(), pin), "Released control bytes differ")
    workflow = ROOT.parents[2] / ".github" / "workflows" / (CASE + ".yml")
    need(matches(workflow.read_bytes(), release["workflow"]), "Released workflow differs")
    peer_raw = (ROOT / "reviews" / "independent_runtime_review.json").read_bytes()
    need(matches(peer_raw, release["runtime_peer"]), "Independent runtime peer differs")
    raw = (ROOT / "input.json").read_bytes()
    data = json.loads(raw)
    need(data["schema"] == "d64b-actual196-checkpoint100-object-recovery-input-v1"
         and data["case_id"] == CASE and data["repository"] == REPO, "Wrong extraction input")
    need(data["counts"]["selected_archives"] == 4
         and data["counts"]["selected_modules"] == 25
         and data["counts"]["remaining_unlocated_modules"] == 25, "Scope changed")
    need(release["original_archive_requests"] == 4
         and release["credential_free_storage_gets"] == 4
         and release["automatic_retries"] == 0, "Root request budget differs")
    guards = unique_rows(release["fresh_artifact_guards"], "id")
    need(len(guards) == 4, "Four fresh artifact guards required")
    for a in data["archives"]:
        g = guards[a["id"]]
        need(g["expired"] is False and g["run_conclusion"] == "success"
             and g["job_conclusion"] == "success", "Artifact availability not released")
        for k in ("bytes", "sha256", "run_id", "job_id", "attempt", "head"):
            need(g[k] == a[k], "Fresh artifact guard identity mismatch")
    return data, raw, release_raw, peer_raw

def main():
    resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3, 2 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    data, input_raw, release_raw, peer_raw = release_guard()
    need(not OUT.exists(), "Recovery root already exists; no retry or resume")
    OUT.mkdir()
    write_new(OUT / "intent.json", json_bytes({
        "schema": "d64b-checkpoint100-object-extraction-intent-v1", "case_id": CASE,
        "input": pins(input_raw), "root_release": pins(release_raw),
        "runtime_peer": pins(peer_raw), "run_id": os.environ["GITHUB_RUN_ID"],
        "attempt": os.environ["GITHUB_RUN_ATTEMPT"], "head": os.environ["GITHUB_SHA"],
        "archive_ids": [a["id"] for a in data["archives"]],
        "artifact_api_gets_max": 4, "credential_free_storage_gets_max": 4,
        "automatic_retries": 0, "compiler_invocations": 0, "solver_invocations": 0}))
    write_state()
    publish_file("input_evidence.json", input_raw, "exact_input")
    publish_file("root_release_evidence.json", release_raw, "root_release")
    publish_file("runtime_peer_evidence.json", peer_raw, "independent_peer")
    def timeout(_signum, _frame):
        raise TimeoutError("Recovery wall limit")
    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(600)
    code = 1
    try:
        token = os.environ["GH_TOKEN"]
        need(token, "Missing artifact token")
        for spec in data["archives"]:
            STATE["archive_results"].append({"id": spec["id"], "run_id": spec["run_id"],
                "job_id": spec["job_id"], "head": spec["head"], "status": "INTENT_RECORDED"})
            write_state()
            location = api_redirect(spec, token)
            path = download(spec, location)
            del location
            extract_archive(spec, path, data["limits"])
        need(len(STATE["modules"]) == 25, "Recovered module count differs")
        need(len({m["module"] for m in STATE["modules"]}) == 25, "Duplicate recovered module")
        need(STATE["artifact_api_gets"] == 4 and STATE["credential_free_storage_gets"] == 4,
             "Successful request counters differ")
        STATE["status"] = "SUCCESS_PARTIAL_DEPENDENCY_RECOVERY"
        STATE["maximum_available_parent_count_after_durable_preservation"] = 26
        STATE["required_parent_count"] = 51
        STATE["remaining_unlocated"] = data["remaining_unlocated"]
        STATE["compile_authorized"] = False
        code = 0
    except Exception as exc:
        STATE["status"] = "FAILED_STOPPED_NO_RETRY"
        STATE["failure"] = {"type": type(exc).__name__,
                            "message": str(exc) if type(exc) in (ValueError, TimeoutError) else "See error type; URLs and credentials suppressed",
                            "http_status": getattr(exc, "code", None)}
    finally:
        signal.alarm(0)
        write_state()
        result_raw = (OUT / "result.json").read_bytes()
        PUBLIC.append({"path": "result.json", "pin": pins(result_raw), "role": "raw_result"})
        intent_raw = (OUT / "intent.json").read_bytes()
        PUBLIC.append({"path": "intent.json", "pin": pins(intent_raw), "role": "durable_local_intent"})
        need(len(PUBLIC) + 2 <= 160, "Immutable publication budget exceeded")
        index = {"schema": "d64b-checkpoint100-recovery-publication-index-v1",
                 "case_id": CASE, "status": STATE["status"], "files": PUBLIC,
                 "max_git_blob_posts_including_index_and_manifest": 160,
                 "max_git_blob_readbacks_including_index_and_manifest": 160,
                 "raw_zip_storage": "Full exact original ZIP bytes remain only in the new recovery artifact.",
                 "compiler_invocations": 0, "solver_invocations": 0, "ref_operations": 0}
        write_new(OUT / "publication_index.json", json_bytes(index))
        print(json.dumps({"case_id": CASE, "status": STATE["status"],
                          "recovered_modules": len(STATE["modules"]),
                          "result": pins(result_raw), "publication_files": len(PUBLIC)}, sort_keys=True))
    return code

if __name__ == "__main__":
    raise SystemExit(main())
