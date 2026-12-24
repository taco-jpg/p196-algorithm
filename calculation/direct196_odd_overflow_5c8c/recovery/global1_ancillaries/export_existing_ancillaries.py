#!/usr/bin/env python3
"""Observe and export existing Global1 Lake ancillaries; never run Lean or restore files."""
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

def digest(data):
    return hashlib.sha256(data).hexdigest()

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def safe_file(path, boundary):
    boundary = boundary.resolve()
    path = path.absolute()
    require(path.is_relative_to(boundary), "input outside declared root")
    current = path
    while current != boundary:
        require(not current.is_symlink(), "symlink input: " + str(path))
        current = current.parent
    require(stat.S_ISREG(path.stat().st_mode), "nonregular input: " + str(path))
    return path

def file_record(path, boundary, limit):
    path = safe_file(path, boundary)
    before = path.stat()
    require(before.st_size <= limit, "input file too large: " + str(path))
    h = hashlib.sha256()
    count = 0
    with path.open("rb") as source:
        while block := source.read(CHUNK):
            count += len(block)
            require(count <= limit, "growing input exceeds limit")
            h.update(block)
    after = path.stat()
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
            "input changed while reading: " + str(path))
    require(count == before.st_size, "input size changed")
    return {"bytes": count, "sha256": h.hexdigest()}

def copy_existing(path, target, boundary, limit):
    before = file_record(path, boundary, limit)
    target.parent.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256()
    count = 0
    with path.open("rb") as source, target.open("xb") as destination:
        while block := source.read(CHUNK):
            count += len(block)
            require(count <= limit, "growing copied file exceeds limit")
            destination.write(block)
            h.update(block)
    result = {"bytes": count, "sha256": h.hexdigest()}
    require(result == before == file_record(path, boundary, limit),
            "copied input changed: " + str(path))
    return result

def load_reader(root, policy):
    path = safe_file(root / policy["reader_path"], root)
    require(digest(path.read_bytes()) == policy["reader_sha256"], "reader source hash")
    spec = importlib.util.spec_from_file_location("original_accepted_reader", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def export_existing(root, output, policy, reader):
    require(os.environ["GITHUB_REPOSITORY"] == policy["repository"], "repository")
    require(os.environ["GITHUB_REF"] == policy["recovery_ref"], "recovery ref")
    require(os.environ.get("CACHE_HIT") == "true", "exact cache hit required")
    require(os.environ.get("CACHE_MATCHED_KEY") == policy["cache_key"], "cache key")
    base = "https://api.github.com/repos/" + policy["repository"]
    origin_bytes = reader.get(base + "/actions/runs/" + str(policy["cache_origin_run_id"]))
    origin = json.loads(origin_bytes)
    require(origin["id"] == policy["cache_origin_run_id"] and
            origin["head_sha"] == policy["cache_origin_source"] and
            origin["head_branch"] == policy["recovery_ref"].removeprefix("refs/heads/") and
            origin["status"] == "completed" and origin["conclusion"] == "failure" and
            origin["run_attempt"] == policy["cache_origin_run_attempt"],
            "cache origin run")
    origin_job_bytes = reader.get(base + "/actions/jobs/" + str(policy["cache_origin_job_id"]))
    origin_job = json.loads(origin_job_bytes)
    require(origin_job["id"] == policy["cache_origin_job_id"] and
            origin_job["run_id"] == policy["cache_origin_run_id"] and
            origin_job["status"] == "completed" and origin_job["conclusion"] == "failure",
            "cache origin job")
    require(any(step["name"] == "Run actions/cache/save@v4" and
                step["status"] == "completed" and step["conclusion"] == "success"
                for step in origin_job["steps"]), "origin cache save")
    pins_path = safe_file(root / policy["accepted_pins_path"], root)
    pins_raw = pins_path.read_bytes()
    require(digest(pins_raw) == policy["accepted_pins_sha256"], "accepted pins hash")
    pins = json.loads(pins_raw)
    require(pins["repository"] == policy["repository"], "accepted repository")
    artifact_bytes = reader.get(base + "/actions/artifacts/" + str(pins["artifact_id"]))
    artifact = json.loads(artifact_bytes)
    require(artifact["id"] == pins["artifact_id"] and
            artifact["name"] == pins["artifact_name"] and not artifact["expired"],
            "accepted artifact metadata")
    require(artifact["digest"] == "sha256:" + pins["zip_sha256"] and
            artifact["size_in_bytes"] == policy["accepted_zip_bytes"],
            "accepted artifact digest/size")
    require(artifact["workflow_run"]["id"] == pins["run_id"] and
            artifact["workflow_run"]["head_sha"] == pins["source_commit"],
            "accepted artifact origin")
    accepted_run_bytes = reader.get(base + "/actions/runs/" + str(pins["run_id"]))
    accepted_run = json.loads(accepted_run_bytes)
    require(accepted_run["head_sha"] == pins["source_commit"] and
            accepted_run["status"] == "completed" and
            accepted_run["conclusion"] == "success" and
            accepted_run["run_attempt"] == pins["run_attempt"], "accepted run")

    metadata = output / "original_metadata"
    metadata.mkdir()
    (metadata / "cache_origin_run.json").write_bytes(origin_bytes)
    (metadata / "cache_origin_job.json").write_bytes(origin_job_bytes)
    (metadata / "accepted_artifact.json").write_bytes(artifact_bytes)
    (metadata / "accepted_run.json").write_bytes(accepted_run_bytes)
    (metadata / "accepted_pins.json").write_bytes(pins_raw)
    identities, ancillary, mismatches = [], [], []
    total = 0
    snapshots = []
    with tempfile.TemporaryDirectory(prefix="global1-original-", dir=os.environ["RUNNER_TEMP"]) as td:
        archive = Path(td) / "accepted.zip"
        raw = reader.get(base + "/actions/artifacts/" + str(pins["artifact_id"]) + "/zip")
        require(len(raw) == policy["accepted_zip_bytes"], "accepted ZIP bytes")
        archive.write_bytes(raw)
        del raw
        _unused_writes, original_ledger, validation = reader.validate(archive, pins, root)
        require(validation["dependency_modules"] == policy["module_count"] and
                validation["checked_files"] == 3 * policy["module_count"], "original closure")
        with zipfile.ZipFile(archive) as z:
            manifest = json.loads(z.read("manifest.json"))
            for name in ("manifest.json", "verification.json",
                         "native_replay_ledger_binding.json", "kernel-replay-ok.json"):
                (metadata / name).write_bytes(z.read(name))
        for row in manifest["modules"]:
            module = row["module"]
            require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module) is not None,
                    "module path")
            stem = module.replace(".", "/")
            expected = {item["path"]: item for item in row["files"]}
            require(set(expected) == {"lean/" + stem + ext for ext in (".lean", ".olean", ".trace")},
                    "complete original triple")
            for ext in (".lean", ".olean", ".trace"):
                original_path = "lean/" + stem + ext
                current = (root / original_path if ext == ".lean" else
                           root / "lean/.lake/build/lib/lean" / (stem + ext))
                item = {"module": module, "extension": ext,
                        "current_path": str(current.relative_to(root)),
                        "original": {"bytes": expected[original_path]["bytes"],
                                     "sha256": expected[original_path]["sha256"]}}
                try:
                    observed = file_record(current, root, policy["max_file_bytes"])
                    item["observed"] = observed
                    item["matches_original"] = observed == item["original"]
                    snapshots.append((current, observed))
                except (OSError, ValueError) as error:
                    item["matches_original"] = False
                    item["error"] = str(error)
                if not item["matches_original"]:
                    mismatches.append({"module": module, "extension": ext})
                identities.append(item)
            for ext, directory in ((".ilean", "lean/.lake/build/lib/lean"),
                                   (".c", "lean/.lake/build/ir"),
                                   (".bc", "lean/.lake/build/ir")):
                relative = directory + "/" + stem + ext
                current = root / relative
                if ext == ".bc" and not current.exists() and not current.is_symlink():
                    continue
                item = {"module": module, "extension": ext, "path": relative,
                        "required": ext != ".bc"}
                target = output / "existing_cache" / relative
                try:
                    record = file_record(current, root, policy["max_file_bytes"])
                    require(total + record["bytes"] <= policy["max_total_ancillary_bytes"],
                            "total ancillary size")
                    copied = copy_existing(current, target, root, policy["max_file_bytes"])
                    total += copied["bytes"]
                    item.update(copied)
                    snapshots.append((current, copied))
                except (OSError, ValueError) as error:
                    target.unlink(missing_ok=True)
                    item["error"] = str(error)
                    mismatches.append({"module": module, "extension": ext})
                ancillary.append(item)
        ledger_path = root / "lean/.lake/kernel-replay-ok.json"
        ledger = file_record(ledger_path, root, policy["max_file_bytes"])
        ledger_matches = ledger["sha256"] == digest(original_ledger)
        if not ledger_matches:
            mismatches.append({"path": "lean/.lake/kernel-replay-ok.json"})
        snapshots.append((ledger_path, ledger))
        for path, original in snapshots:
            require(file_record(path, root, policy["max_file_bytes"]) == original,
                    "cache/source changed during export: " + str(path))
    complete = (not mismatches and len(identities) == 3 * policy["module_count"] and
                sum(item["required"] for item in ancillary) == 2 * policy["module_count"])
    receipt = {
        "schema": "p196.global1.lake-ancillary-observation.v1",
        "status": "EXACT_ANCILLARY_EXPORT" if complete else "CACHE_IDENTITY_MISMATCH",
        "cache_origin_source": policy["cache_origin_source"],
        "cache_origin_run_id": policy["cache_origin_run_id"],
        "cache_origin_job_id": policy["cache_origin_job_id"],
        "cache_origin_log_sha256": policy["cache_origin_log_sha256"],
        "cache_origin_conclusion": "failure",
        "cache_key": policy["cache_key"],
        "recovery_source": os.environ["GITHUB_SHA"],
        "recovery_run_id": os.environ["GITHUB_RUN_ID"],
        "recovery_run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "accepted_validation": validation,
        "original_triples": identities,
        "existing_ancillaries": ancillary,
        "ancillary_bytes": total,
        "cached_ledger_identity": ledger,
        "cached_ledger_matches_original": ledger_matches,
        "mismatches": mismatches,
        "eligible_for_exact_accepted_ancillary_reuse": complete,
        "provenance": "Ancillaries are preserved from the failed Global1 cache. The original accepted source/object/trace/report/ledger bytes remain the acceptance evidence.",
        "lean_invocations": 0, "replay_invocations": 0,
        "exporter_source_object_trace_ledger_writes": 0, "exporter_source_mtime_writes": 0,
        "constructed_outputs_or_replay_keys": False,
        "new_proof_acceptance_claimed": False
    }
    (output / "receipt.json").write_bytes(json_bytes(receipt))
    return complete

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--policy", required=True)
    parser.add_argument("--output-dir", required=True)
    args = parser.parse_args()
    root = Path.cwd().resolve()
    temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    output = Path(args.output_dir).resolve()
    require(output.is_relative_to(temp) and not output.is_relative_to(root),
            "output must be outside checkout under RUNNER_TEMP")
    require(not output.exists() and not output.is_symlink(), "fresh output required")
    output.mkdir(parents=True)
    policy = json.loads(Path(args.policy).read_bytes())
    (output / "policy.json").write_bytes(json_bytes(policy))
    (output / "receipt.json").write_bytes(json_bytes({"status": "EXPORT_STARTED",
        "new_proof_acceptance_claimed": False}))
    try:
        result = export_existing(root, output, policy, load_reader(root, policy))
    except Exception as error:
        (output / "receipt.json").write_bytes(json_bytes({
            "status": "REJECTED", "error": str(error),
            "new_proof_acceptance_claimed": False,
            "lean_invocations": 0, "replay_invocations": 0,
            "exporter_source_object_trace_ledger_writes": 0, "exporter_source_mtime_writes": 0}))
        raise
    receipt = json.loads((output / "receipt.json").read_bytes())
    print(json.dumps({"status": receipt["status"],
                      "original_triples": len(receipt["original_triples"]),
                      "existing_ancillaries": len(receipt["existing_ancillaries"]),
                      "ancillary_bytes": receipt["ancillary_bytes"],
                      "mismatches": receipt["mismatches"],
                      "lean_invocations": 0, "new_proof_acceptance_claimed": False},
                     sort_keys=True))
    raise SystemExit(0 if result else 1)

if __name__ == "__main__":
    main()
