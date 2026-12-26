#!/usr/bin/env python3
"""Export only this DATA job's reviewer outputs with bounded exact-byte frames."""
import base64
import hashlib
import json
import os
from pathlib import Path
import platform

HERE = Path(__file__).resolve().parent
MARKER = "P196_GENERIC3_R1_INDEPENDENT_DATA_V1"
CHUNK = 32768

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def emit(kind, value):
    print(MARKER + " " + kind + " " + json.dumps(value, ensure_ascii=True, separators=(",", ":")), flush=True)

def main():
    config = json.loads((HERE / "REPLAY_INPUTS.json").read_bytes())
    results = HERE / "replay-results"
    results.mkdir(exist_ok=True)
    report_path = results / "INDEPENDENT_CONTROLLER_REVIEW.json"
    repro_path = results / "REPRODUCTION.json"
    report_raw = report_path.read_bytes() if report_path.is_file() else None
    repro_raw = repro_path.read_bytes() if repro_path.is_file() else None
    report_exact = report_raw is not None and pin(report_raw) == config["expected_report"]
    repro_exact = repro_raw is not None and pin(repro_raw) == config["expected_reproduction"]
    counts = None
    if report_raw is not None:
        report = json.loads(report_raw)
        counts = {"checks": report["check_count"], "negative_cases": report["negative_case_count"],
                  "findings": report["finding_count"]}
    exit_path = HERE / "replay.exit"
    exit_code = int(exit_path.read_text().strip()) if exit_path.is_file() else None
    receipt = {
        "schema": "p196-generic3-r1-independent-hosted-data-replay-v1",
        "repository": os.environ.get("GITHUB_REPOSITORY"), "head_sha": os.environ.get("GITHUB_SHA"),
        "run_id": os.environ.get("GITHUB_RUN_ID"), "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "job_key": os.environ.get("GITHUB_JOB"), "python_version": platform.python_version(),
        "checker": pin((HERE / "independent_controller_review.py").read_bytes()),
        "exit_code": exit_code, "counts": counts, "expected_counts": config["expected"],
        "report": pin(report_raw) if report_raw is not None else None,
        "reproduction": pin(repro_raw) if repro_raw is not None else None,
        "exact_original_report_reproduced": report_exact,
        "exact_original_reproduction_reproduced": repro_exact,
        "execution": {"data_only": True, "native": 0, "old_binary_reads": 0,
                      "provider_original_acquisitions": 0, "original_run_counters_changed": False}
    }
    receipt_raw = (json.dumps(receipt, ensure_ascii=False, indent=2) + "\n").encode()
    (results / "HOSTED_DATA_REPLAY.json").write_bytes(receipt_raw)
    allowed = [
        ("replay-results/INDEPENDENT_CONTROLLER_REVIEW.json", 3000000),
        ("replay-results/REPRODUCTION.json", 16384),
        ("replay-results/HOSTED_DATA_REPLAY.json", 16384),
        ("replay.stdout", 65536), ("replay.stderr", 262144), ("replay.exit", 32)]
    total = 0
    files = 0
    emit("BEGIN", {"head_sha": receipt["head_sha"], "run_id": receipt["run_id"],
                   "attempt": receipt["attempt"], "chunk_bytes": CHUNK, "scope": "NEW_DATA_JOB_ONLY"})
    for path, limit in allowed:
        file = HERE / path
        if not file.is_file():
            emit("ABSENT", {"path": path})
            continue
        raw = file.read_bytes()
        if len(raw) > limit or total + len(raw) > 3400000:
            emit("LIMIT_REJECTED", {"path": path, "bytes": len(raw), "limit": limit})
            raise ValueError("Bounded DATA output exceeded")
        identity = pin(raw)
        count = (len(raw) + CHUNK - 1) // CHUNK
        header = {"path": path, **identity, "chunks": count, "encoding": "base64"}
        emit("FILE_BEGIN", header)
        for index in range(count):
            chunk = raw[index * CHUNK:(index + 1) * CHUNK]
            emit("CHUNK", {"path": path, "index": index, "bytes": len(chunk),
                           "sha256": hashlib.sha256(chunk).hexdigest(),
                           "data_base64": base64.b64encode(chunk).decode("ascii")})
        emit("FILE_END", header)
        total += len(raw)
        files += 1
    success = exit_code == 0 and report_exact and repro_exact and counts == config["expected"]
    emit("END", {"files": files, "raw_bytes": total, "success": success,
                 "exact_report": report_exact, "exact_reproduction": repro_exact})
    if not success:
        raise SystemExit("DATA replay did not reproduce the expected exact outputs")

if __name__ == "__main__":
    main()
