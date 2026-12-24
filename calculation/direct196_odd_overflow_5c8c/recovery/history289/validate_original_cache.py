#!/usr/bin/env python3
"""Authenticate original accepted History289 bytes and observe the exact cache."""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import stat
import sys
import tempfile
import zipfile
from pathlib import Path

sys.dont_write_bytecode = True
CHUNK = 1024 * 1024

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def record(path, root, limit):
    path = path.absolute()
    require(path.is_relative_to(root), "input outside checkout")
    cursor = path
    while cursor != root:
        require(not cursor.is_symlink(), "symlink input: " + str(path))
        cursor = cursor.parent
    before = path.stat()
    require(stat.S_ISREG(before.st_mode) and before.st_size <= limit, "bounded regular input")
    h, size = hashlib.sha256(), 0
    with path.open("rb") as source:
        while block := source.read(CHUNK):
            size += len(block)
            require(size <= limit, "growing input exceeds limit")
            h.update(block)
    after = path.stat()
    require((before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns) ==
            (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns) and
            size == before.st_size, "input changed while hashing")
    return {"bytes": size, "sha256": h.hexdigest()}

def validate_cache(root, output, policy):
    require(os.environ["GITHUB_REPOSITORY"] == policy["repository"] and
            os.environ["GITHUB_REF"] == policy["existing_ref"], "exact existing CI branch")
    require(os.environ.get("CACHE_HIT") == "true" and
            os.environ.get("CACHE_MATCHED_KEY") == policy["cache_key"], "exact accepted cache")
    path = root / policy["reader_path"]
    require(record(path, root, policy["max_file_bytes"])["sha256"] == policy["reader_sha256"],
            "unchanged original validator")
    spec = importlib.util.spec_from_file_location("original_history_validator", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    base = "https://api.github.com/repos/" + policy["repository"]
    artifact_raw = reader.get(base + "/actions/artifacts/" + str(policy["artifact_id"]))
    artifact = json.loads(artifact_raw)
    require(artifact["id"] == policy["artifact_id"] and
            artifact["name"] == policy["artifact_name"] and not artifact["expired"] and
            artifact["size_in_bytes"] == policy["artifact_bytes"] and
            artifact["digest"] == "sha256:" + policy["zip_sha256"] and
            artifact["workflow_run"]["id"] == policy["run_id"] and
            artifact["workflow_run"]["head_sha"] == policy["source_commit"],
            "authenticated original artifact")
    run_raw = reader.get(base + "/actions/runs/" + str(policy["run_id"]))
    run = json.loads(run_raw)
    require(run["id"] == policy["run_id"] and run["head_sha"] == policy["source_commit"] and
            run["status"] == "completed" and run["conclusion"] == "success" and
            run["run_attempt"] == policy["run_attempt"], "accepted original run")
    job_raw = reader.get(base + "/actions/jobs/" + str(policy["job_id"]))
    job = json.loads(job_raw)
    require(job["id"] == policy["job_id"] and job["run_id"] == policy["run_id"] and
            job["status"] == "completed" and job["conclusion"] == "success" and
            any(s["name"] == "Run actions/cache/save@v4" and s["conclusion"] == "success"
                for s in job["steps"]), "accepted original cache origin")
    (output / "artifact.json").write_bytes(artifact_raw)
    (output / "run.json").write_bytes(run_raw)
    (output / "job.json").write_bytes(job_raw)
    with tempfile.TemporaryDirectory(prefix="history289-", dir=os.environ["RUNNER_TEMP"]) as td:
        archive = Path(td) / "dependencies.zip"
        raw = reader.get(base + "/actions/artifacts/" + str(policy["artifact_id"]) + "/zip")
        require(len(raw) == policy["artifact_bytes"] and sha(raw) == policy["zip_sha256"],
                "exact original ZIP bytes")
        archive.write_bytes(raw)
        del raw
        pins = {k: policy[k] for k in ("repository","artifact_id","artifact_name",
                "source_commit","run_id","run_attempt","zip_sha256","report_sha256",
                "selected_modules","protected_sha256")}
        with zipfile.ZipFile(archive) as z:
            require(len(z.infolist()) <= 10000 and
                    sum(i.file_size for i in z.infolist()) <= 1073741824 and
                    all(i.file_size <= policy["max_file_bytes"] for i in z.infolist()),
                    "bounded original archive members")
            metadata = {}
            for name, field in (("manifest.json","manifest_sha256"),
                                ("verification.json","report_sha256"),
                                ("native_replay_ledger_binding.json","binding_sha256"),
                                ("kernel-replay-ok.json","ledger_sha256")):
                data = z.read(name)
                metadata[name] = data
                observed = sha(data)
                if field == "report_sha256":
                    require(observed == policy["report_sha256"], "known original report")
                pins[field] = observed
            manifest = json.loads(metadata["manifest.json"])
            report = json.loads(metadata["verification.json"])
        _unused_writes, ledger_bytes, validation = reader.validate(archive, pins, root)
        require(validation["dependency_modules"] == policy["dependency_modules"] and
                validation["checked_files"] == 3 * policy["dependency_modules"] and
                sum(len(v["requested"]) for v in report["endpoint_audits"].values()) ==
                policy["endpoint_count"], "exact original289/867/79 scope")
        for name, data in metadata.items():
            (output / name).write_bytes(data)
        (output / "observed_original_pins.json").write_bytes(json_bytes(pins))
        triples, auxiliaries, snapshots, total_aux = [], [], [], 0
        for row in manifest["modules"]:
            name = row["module"]
            require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", name) is not None,
                    "valid original module")
            stem = name.replace(".", "/")
            files = {entry["path"]: entry for entry in row["files"]}
            require(set(files) == {"lean/" + stem + ext for ext in (".lean",".olean",".trace")},
                    "complete original triple")
            for relative, entry in files.items():
                ext = Path(relative).suffix
                current = (root / relative if ext == ".lean" else
                           root / "lean/.lake/build/lib/lean" / (stem + ext))
                expected = {"bytes": entry["bytes"], "sha256": entry["sha256"]}
                require(record(current, root, policy["max_file_bytes"]) == expected,
                        "cached original triple mismatch: " + relative)
                triples.append(dict(expected, module=name, path=str(current.relative_to(root))))
                snapshots.append((current, expected))
            for ext, directory in ((".ilean","lean/.lake/build/lib/lean"),
                                   (".c","lean/.lake/build/ir")):
                current = root / directory / (stem + ext)
                actual = record(current, root, policy["max_file_bytes"])
                total_aux += actual["bytes"]
                require(total_aux <= policy["max_ancillary_bytes"], "bounded cache auxiliaries")
                auxiliaries.append(dict(actual, module=name, path=str(current.relative_to(root))))
                snapshots.append((current, actual))
        ledger_path = root / "lean/.lake/kernel-replay-ok.json"
        actual_ledger = record(ledger_path, root, policy["max_file_bytes"])
        require(actual_ledger["sha256"] == sha(ledger_bytes) == pins["ledger_sha256"],
                "unchanged original cached ledger")
        snapshots.append((ledger_path, actual_ledger))
        for current, expected in snapshots:
            require(record(current, root, policy["max_file_bytes"]) == expected,
                    "cache changed during validation")
    return {"schema":"p196.history289.original-cache-receipt.v1",
            "status":"EXACT_ORIGINAL_HISTORY_CACHE_VALIDATED",
            "original_validation":validation, "observed_original_pins":pins,
            "cached_original_triples":triples, "existing_auxiliaries":auxiliaries,
            "cached_ledger":actual_ledger, "cache_key":policy["cache_key"],
            "original_source":policy["source_commit"], "current_source":os.environ["GITHUB_SHA"],
            "run_id":os.environ["GITHUB_RUN_ID"], "auxiliary_bytes":total_aux,
            "lean_invocations":0, "replay_invocations":0,
            "cache_source_object_trace_ledger_writes":0, "constructed_keys":False,
            "new_proof_acceptance_claimed":False}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--policy", required=True)
    parser.add_argument("--output-dir", required=True)
    args = parser.parse_args()
    root = Path.cwd().resolve()
    temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    output = Path(args.output_dir).resolve()
    require(output.is_relative_to(temp) and not output.is_relative_to(root) and
            not output.exists(), "fresh output outside checkout under RUNNER_TEMP")
    output.mkdir(parents=True)
    policy = json.loads(Path(args.policy).read_bytes())
    (output / "policy.json").write_bytes(json_bytes(policy))
    try:
        receipt = validate_cache(root, output, policy)
    except Exception as error:
        (output / "receipt.json").write_bytes(json_bytes({"status":"REJECTED",
            "error":str(error),"new_proof_acceptance_claimed":False}))
        raise
    (output / "receipt.json").write_bytes(json_bytes(receipt))
    print(json.dumps({"status":receipt["status"],
                      "original_files":len(receipt["cached_original_triples"]),
                      "existing_auxiliaries":len(receipt["existing_auxiliaries"]),
                      "observed_original_pins":receipt["observed_original_pins"],
                      "lean_invocations":0,"new_proof_acceptance_claimed":False}, sort_keys=True))

if __name__ == "__main__":
    main()
