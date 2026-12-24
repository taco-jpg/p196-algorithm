#!/usr/bin/env python3
"""Preserve and inspect one original canonical CI artifact; never execute proofs."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, json, os, shutil, stat, zipfile

SOURCE = "cbcc58221fcf67889ae2d6cf4bbd4bf35de2bd2d"
RUN = 51664612251
JOB = 159701897038
PINS_SHA = "bf8952319324f9d07449614498537ad23292a0136c96dcda6114c1d6671c5b31"
NAME = "serotine5-canonical-integration-51664612251-1"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read_json(data):
    return json.loads(data.decode("utf-8"))

def save_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--zip", required=True)
    ap.add_argument("--metadata", required=True)
    ap.add_argument("--pins", required=True)
    ap.add_argument("--output", required=True)
    args = ap.parse_args()
    archive, output = Path(args.zip), Path(args.output)
    assert not output.exists(), "Intake output already exists; do not repeat intake"
    output.mkdir(parents=True)
    receipt = {
        "schema": "p196-canonical-original-artifact-intake-v1",
        "status": "RUNNING", "source_commit": SOURCE, "workflow_run": RUN,
        "workflow_job": JOB, "new_mathematical_credit": False,
        "compiler_invocations": 0, "checker_invocations": 0,
        "cache_records_fabricated": False, "original_archive": str(archive),
        "canonical_compatibility_accepted": False, "errors": []
    }
    manifest = {}
    try:
        metadata_bytes = Path(args.metadata).read_bytes()
        metadata = read_json(metadata_bytes)
        pins_bytes = Path(args.pins).read_bytes()
        assert sha(pins_bytes) == PINS_SHA, "Input-pin hash mismatch"
        pins = read_json(pins_bytes)
        assert metadata["id"] > 0 and metadata["name"] == NAME
        assert metadata["workflow_run"]["id"] == RUN
        assert metadata["workflow_run"]["head_sha"] == SOURCE
        assert metadata["size_in_bytes"] == archive.stat().st_size
        hasher = hashlib.sha256()
        with archive.open("rb") as f:
            for block in iter(lambda: f.read(1 << 20), b""):
                hasher.update(block)
        archive_sha = hasher.hexdigest()
        assert metadata["digest"] == "sha256:" + archive_sha, "Original ZIP digest mismatch"
        receipt.update(artifact_id=metadata["id"], archive_sha256=archive_sha,
                       archive_bytes=archive.stat().st_size,
                       metadata_sha256=sha(metadata_bytes), pins_sha256=sha(pins_bytes))
        extracted = output / "original"
        extracted.mkdir()
        with zipfile.ZipFile(archive) as z:
            infos = z.infolist()
            names = [i.filename for i in infos]
            assert len(names) == len(set(names)), "Duplicate archive member"
            assert sum(i.file_size for i in infos) < shutil.disk_usage(output).free, "Insufficient extraction space"
            destinations = set()
            for i in infos:
                path = PurePosixPath(i.filename)
                assert not path.is_absolute() and ".." not in path.parts and "\\" not in i.filename
                canonical = path.as_posix()
                assert i.filename.rstrip("/") == canonical, "Noncanonical archive destination"
                assert canonical not in destinations, "Duplicate normalized archive destination"
                destinations.add(canonical)
                assert not stat.S_ISLNK(i.external_attr >> 16), "Archive symlink"
                assert not (i.flag_bits & 1), "Unexpected encrypted archive member"
                if i.is_dir():
                    continue
                data = z.read(i)
                dest = extracted.joinpath(*path.parts)
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
                manifest[i.filename] = {"bytes": len(data), "sha256": sha(data)}
        save_json(output / "observed_files.json", manifest)
        index_path = extracted / "artifact_files.json"
        assert index_path.is_file(), "Original artifact file index missing"
        index = read_json(index_path.read_bytes())
        original_index = index["files"]
        assert set(original_index) == set(manifest) - {"artifact_files.json"}, "Original artifact member set mismatch"
        for name, expected in original_index.items():
            assert manifest[name] == expected, ("Original artifact member hash mismatch", name)
        receipt["original_file_index_sha256"] = manifest["artifact_files.json"]["sha256"]
        receipt["artifact_files"] = len(manifest)
        for module, pin in pins["source_modules"].items():
            path = "sources/" + module.replace(".", "/") + ".lean.txt"
            assert manifest[path]["sha256"] == pin["source_sha256"], ("Source snapshot mismatch", module)
        receipt["source_snapshots_matched"] = len(pins["source_modules"])
        cache = read_json((extracted / "cache_snapshot.json").read_bytes())
        assert cache["no_synthetic_cache_records"] is True
        assert cache["snapshot_is_not_a_verification_verdict"] is True
        expected_objects = {"cache-objects/" + module.replace(".", "/") + ".olean"
                            for module in cache["objects"]}
        actual_objects = {name for name in manifest
                          if name.startswith("cache-objects/") and name.endswith(".olean")}
        assert expected_objects == actual_objects, "Cache object filename set mismatch"
        for module, binding in cache["objects"].items():
            assert module in pins["source_modules"], ("Unexpected cache module", module)
            assert binding["source_sha256"] == pins["source_modules"][module]["source_sha256"]
            name = "cache-objects/" + module.replace(".", "/") + ".olean"
            assert manifest[name] == {"sha256": binding["object_sha256"], "bytes": binding["object_bytes"]}
        receipt["genuine_original_cache_objects_preserved"] = len(cache["objects"])
        receipt["cache_delivery_complete"] = set(cache["objects"]) == set(pins["source_modules"])
        receipt["missing_cache_modules"] = sorted(set(pins["source_modules"]) - set(cache["objects"]))
        receipt["original_replay_ledger"] = manifest.get("kernel-replay-ok.json")
        receipt["cache_snapshot_is_acceptance"] = False
        records = {}
        for name in ("maintenance.json", "canonical-verification.json",
                     "original-verifier-report.json", "integration_result.json"):
            path = extracted / name
            records[name] = read_json(path.read_bytes()) if path.is_file() else None
        save_json(output / "original_primary_records.json", records)
        maintenance = records["maintenance.json"] or {}
        action = records["canonical-verification.json"] or {}
        report = records["original-verifier-report.json"] or {}
        integration = records["integration_result.json"] or {}
        receipt["maintenance_records"] = {
            name: read_json((extracted / name).read_bytes())
            for name in manifest
            if name.endswith(".json") and "/" not in name and name not in records
               and name not in {"artifact_files.json", "cache_snapshot.json", "kernel-replay-ok.json"}
        }
        passed = (maintenance.get("status") == "passed"
                  and action.get("status") == "passed"
                  and action.get("exit_code") == 0
                  and action.get("wall_timeout") is False
                  and report.get("status") == "passed"
                  and integration.get("status") == "passed")
        if passed:
            assert maintenance["source_commit"] == SOURCE
            assert maintenance["base_commit"] == pins["base_commit"]
            assert integration["source_commit"] == SOURCE
            assert integration["base_commit"] == pins["base_commit"]
            assert integration["source_pins_sha256"] == PINS_SHA
            assert integration["unchanged_verifier_sha256"] == pins["policy_files"]["tools/verify.py"]["sha256"]
            assert integration["canonical_main_publication"] is False
            assert integration["p196_status"] == "UNDECIDED"
            assert report["mode"] == "changed" and report["base"] == pins["base_commit"]
            assert report["source_commit"] == SOURCE
            assert report["verification_script_sha256"] == pins["policy_files"]["tools/verify.py"]["sha256"]
            assert report["verification_support_sha256"]["lean_source.py"] == pins["policy_files"]["tools/lean_source.py"]["sha256"]
            assert report["toolchain"] == "leanprover/lean4:v4.19.0"
            assert report["errors"] == []
            assert isinstance(report["allowed_axioms"], list)
            assert set(report["allowed_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
            assert action["name"] == "canonical-verification"
            command = action["command"]
            assert len(command) == 6
            assert command[:5] == ["python3", "tools/verify.py", "--changed", pins["base_commit"], "--report-json"]
            report_path, log_path = PurePosixPath(command[5]), PurePosixPath(action["log"])
            assert report_path.is_absolute() and log_path.is_absolute()
            assert ".." not in report_path.parts and ".." not in log_path.parts
            assert str(report_path) == command[5] and str(log_path) == action["log"]
            assert report_path.name == "original-verifier-report.json"
            assert log_path.name == "canonical-verification.log" and report_path.parent == log_path.parent
            assert action["log_sha256"] == manifest["canonical-verification.log"]["sha256"]
            assert action["cpu_limit_seconds"] == 1200 and action["wall_limit_seconds"] == 1210
            assert action["address_space_limit_bytes"] == 8589934592
            assert isinstance(action["cpu_affinity"], list) and len(action["cpu_affinity"]) == 1
            assert type(action["cpu_affinity"][0]) is int
            assert action["LEAN_NUM_THREADS"] == "1" and action["LEAN_PATH"] is None
            assert not any(name in manifest for name in ("prepare_error.json", "verify_error.json", "collect_error.json"))
            assert all(report["phases"][phase]["status"] == "passed"
                       for phase in ("rules", "build", "kernel_replay", "axioms"))
            assert report["phases"]["kernel_replay"]["incomplete_count"] == 0
            for module, pin in pins["source_modules"].items():
                assert report["source_modules_sha256"][module] == pin["source_sha256"]
            for group, endpoints in pins["registry_endpoints"].items():
                assert set(report["endpoint_audits"][group]["observed_axioms"]) == set(endpoints)
                for values in report["endpoint_audits"][group]["observed_axioms"].values():
                    assert isinstance(values, list)
                    assert set(values) <= {"propext", "Classical.choice", "Quot.sound"}
        receipt["primary_record_statuses"] = {k: (v or {}).get("status") for k, v in records.items()}
        receipt["canonical_compatibility_accepted"] = passed
        receipt["status"] = "CANONICAL_COMPATIBILITY_PASSED" if passed else "ORIGINAL_INCOMPLETE_OR_FAILED_EVIDENCE_PRESERVED"
    except Exception as exc:
        receipt["canonical_compatibility_accepted"] = False
        receipt["status"] = "REJECTED_OR_PARTIAL_ORIGINAL_EVIDENCE_PRESERVED"
        receipt["errors"].append({"type": type(exc).__name__, "message": str(exc)})
        raise
    finally:
        save_json(output / "intake_receipt.json", receipt)
        print(json.dumps({"status": receipt["status"],
                          "canonical_compatibility_accepted": receipt["canonical_compatibility_accepted"],
                          "artifact_id": receipt.get("artifact_id"),
                          "cache_objects": receipt.get("genuine_original_cache_objects_preserved"),
                          "errors": receipt["errors"]}))

if __name__ == "__main__":
    main()
