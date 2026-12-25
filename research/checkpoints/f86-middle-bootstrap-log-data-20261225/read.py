#!/usr/bin/env python3
"""DATA ONLY: authenticate one original artifact and read one bootstrap-log member."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import stat
import sys
import zipfile

TAG = "P196_MIDDLE_BOOTSTRAP_LOG_JSON="
MAX_METADATA = 2 * 1024 * 1024
MAX_ARCHIVE = 4 * 1024 * 1024
MAX_MEMBERS = 2048
MAX_MEMBER = 16 * 1024 * 1024
MAX_EXPANDED = 64 * 1024 * 1024
MAX_LOG = 4096
MAX_FRAME = 65536

def need(value, message):
    if not value:
        raise RuntimeError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def identity(data):
    return {"bytes": len(data), "sha256": digest(data)}

def unique_pairs(rows):
    result = {}
    for key, value in rows:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def read_json(path):
    need(path.is_file() and not path.is_symlink(), "Missing/nonregular JSON input")
    need(path.stat().st_size <= MAX_METADATA, "JSON input exceeds bound")
    return json.loads(path.read_bytes().decode("utf-8"), object_pairs_hook=unique_pairs)

def safe_name(name):
    need(isinstance(name, str) and name, "Empty archive name")
    path = PurePosixPath(name)
    need(not path.is_absolute() and str(path) == name
         and all(part not in ("", ".", "..") for part in path.parts)
         and "\\" not in name and ":" not in name
         and all(ord(ch) >= 32 and ord(ch) != 127 for ch in name),
         "Unsafe archive name")
    return name

def inventory(archive, label):
    infos = archive.infolist()
    need(0 < len(infos) <= MAX_MEMBERS, label + ": member-count bound")
    result, expanded = {}, 0
    for info in infos:
        name = safe_name(info.filename)
        need(info.orig_filename == info.filename, label + ": altered archive name")
        mode = info.external_attr >> 16
        need(name not in result, label + ": duplicate member")
        need(not info.is_dir() and not (info.external_attr & 0x10)
             and stat.S_IFMT(mode) in (0, stat.S_IFREG),
             label + ": nonregular member")
        need(not (info.flag_bits & 1), label + ": encrypted member")
        need(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
             label + ": unsupported compression")
        need(0 <= info.file_size <= MAX_MEMBER
             and 0 <= info.compress_size <= MAX_ARCHIVE,
             label + ": individual member bound")
        expanded += info.file_size
        need(expanded <= MAX_EXPANDED, label + ": expanded-byte bound")
        result[name] = info
    return result, {"members": len(result), "declared_expanded_bytes": expanded,
                    "all_names_unique_safe_regular": True,
                    "all_member_crc_checks": False}

def bounded_member(archive, info, cap):
    need(info.file_size <= cap, "Selected member exceeds bound")
    chunks, total = [], 0
    with archive.open(info, "r") as stream:
        while True:
            data = stream.read(min(65536, cap - total + 1))
            if not data:
                break
            total += len(data)
            need(total <= cap, "Selected member exceeded streamed bound")
            chunks.append(data)
    data = b"".join(chunks)
    need(len(data) == info.file_size, "Selected member size differs")
    return data

def main():
    need(len(sys.argv) == 7, "Expected packet, original ZIP, run JSON, job JSON, artifact JSON, output")
    packet, original, run_path, job_path, artifact_path, out = map(Path, sys.argv[1:])
    out.mkdir(parents=True, exist_ok=True)
    cfg = read_json(packet / "INPUTS.json")
    need(cfg["enabled"] is True and cfg["new_native_proof_processes"] == 0,
         "Disabled or non-data scope")
    need(os.environ.get("GITHUB_REPOSITORY") == cfg["repository"]
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/" + cfg["proposed_branch"],
         "Unexpected reader execution context")
    run, job, artifact = read_json(run_path), read_json(job_path), read_json(artifact_path)
    need(run["id"] == cfg["original_run_id"] and run["run_attempt"] == 1
         and run["head_sha"] == cfg["original_bootstrap"]
         and run["head_branch"] == cfg["original_branch"]
         and run["event"] == "push" and run["status"] == "completed"
         and run["conclusion"] == "failure"
         and run["workflow_id"] == cfg["original_workflow_id"],
         "Original run identity/status differs")
    steps = {x["number"]: x for x in job["steps"]}
    need(job["id"] == cfg["original_job_id"] and job["run_id"] == cfg["original_run_id"]
         and job["name"] == "verify" and job["status"] == "completed"
         and job["conclusion"] == "failure" and len(steps) == len(job["steps"])
         and steps[3]["name"] == "Preserve and verify exact thirty-five-input bootstrap"
         and steps[3]["conclusion"] == "failure"
         and steps[4]["name"] == "Restore the exact previously exported runtime"
         and steps[4]["conclusion"] == "skipped"
         and steps[5]["name"] == "Compile one failed Middle target with progress diagnostics"
         and steps[5]["conclusion"] == "skipped",
         "Original pre-native failure/job-step authority differs")
    need(artifact["id"] == cfg["original_artifact_id"]
         and artifact["name"] == cfg["original_artifact_name"]
         and artifact["size_in_bytes"] == cfg["outer"]["bytes"]
         and artifact["digest"] == "sha256:" + cfg["outer"]["sha256"]
         and artifact["expired"] is False
         and artifact["workflow_run"]["id"] == cfg["original_run_id"]
         and artifact["workflow_run"]["head_sha"] == cfg["original_bootstrap"],
         "Original artifact metadata differs")
    need(original.is_file() and not original.is_symlink(), "Original ZIP is not regular")
    need(original.stat().st_size == cfg["outer"]["bytes"] <= MAX_ARCHIVE,
         "Original ZIP size differs")
    outer = original.read_bytes()
    need(identity(outer) == cfg["outer"], "Original outer ZIP identity differs")
    with zipfile.ZipFile(io.BytesIO(outer)) as archive:
        files, outer_scan = inventory(archive, "outer")
        need(set(files) == {cfg["inner_member"]}, "Outer ZIP exact member differs")
        inner = bounded_member(archive, files[cfg["inner_member"]], MAX_ARCHIVE)
    need(identity(inner) == cfg["inner"], "Original inner ZIP identity differs")
    with zipfile.ZipFile(io.BytesIO(inner)) as archive:
        files, inner_scan = inventory(archive, "inner")
        need(cfg["selected_member"] in files, "Original bootstrap log absent")
        raw = bounded_member(archive, files[cfg["selected_member"]], MAX_LOG)
    need(len(raw) == cfg["selected_bytes"] == 1769
         and digest(raw) == cfg["selected_sha256"], "Original bootstrap-log bytes/SHA differ")
    text = raw.decode("utf-8", errors="strict")
    need(text.encode("utf-8") == raw, "UTF-8 round trip differs")
    original_job = {"id": job["id"], "run_id": job["run_id"],
        "status": job["status"], "conclusion": job["conclusion"],
        "steps": [{"number": x["number"], "name": x["name"],
                   "status": x["status"], "conclusion": x["conclusion"]}
                  for x in job["steps"]]}
    report = {
        "schema": 1, "status": "PASS_EXACT_ORIGINAL_BOOTSTRAP_LOG_BYTES",
        "original_run_id": cfg["original_run_id"],
        "original_job_id": cfg["original_job_id"], "original_attempt": 1,
        "original_bootstrap": cfg["original_bootstrap"],
        "original_artifact_id": cfg["original_artifact_id"],
        "outer_expected": cfg["outer"], "outer_actual": identity(outer),
        "inner_member": cfg["inner_member"],
        "inner_expected": cfg["inner"], "inner_actual": identity(inner),
        "outer_inventory": outer_scan, "inner_inventory": inner_scan,
        "selected_member": cfg["selected_member"],
        "selected_bytes": len(raw),
        "selected_expected_sha256": cfg["selected_sha256"],
        "selected_actual_sha256": digest(raw),
        "selected_crc_read_passed": True,
        "bootstrap_log_utf8": text,
        "log_base64": base64.b64encode(raw).decode("ascii"),
        "frame_index": 0, "frame_count": 1, "offset": 0,
        "original_job": original_job,
        "custody": {
            "original_connector_acquisition_requests_before_reader": 0,
            "completed_original_artifact_transfers_before_reader": 0,
            "this_single_hosted_original_artifact_acquisition": 1,
            "configured_original_zip_download_invocations": 1,
            "this_read_is_not_a_new_native_run": True,
            "original_binary_not_reconstructed": True,
            "Library_custody": "pending"
        },
        "new_Lean_checker_proof_processes": 0,
        "proof_acceptance_claim": False
    }
    frame = TAG + json.dumps(report, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    need(len(frame.encode("utf-8")) + 1 <= MAX_FRAME, "Console frame exceeds bound")
    (out / "bootstrap.log").write_bytes(raw)
    (out / "AUDIT_REPORT.json").write_bytes(
        (json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8"))
    print(frame, flush=True)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        failure = {"status": "FAILED_DATA_ONLY_INTAKE",
                   "error_type": type(error).__name__, "error": str(error),
                   "new_Lean_checker_proof_processes": 0,
                   "proof_acceptance_claim": False}
        if len(sys.argv) == 7:
            target = Path(sys.argv[6])
            target.mkdir(parents=True, exist_ok=True)
            (target / "FAILURE.json").write_text(json.dumps(failure, indent=2) + "\n")
        print("P196_MIDDLE_BOOTSTRAP_DATA_INTAKE_FAILURE=" + json.dumps(failure), file=sys.stderr, flush=True)
        raise SystemExit(1)
