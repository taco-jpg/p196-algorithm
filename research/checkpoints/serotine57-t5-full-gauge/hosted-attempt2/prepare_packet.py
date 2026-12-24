#!/usr/bin/env python3
"""Prepare the isolated Actions packet from frozen sources; no proof execution."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
GAUGE = HERE.parents[1]
REPO = GAUGE.parent / "p196"
BASE = "aac9239b7408b7cf26e9f2349c2da48ac94bc526"
PARENT = "8fdea42aec5b4e6e2ddce10f5760ccff4c23fa72"
PACKET = "research/ci/serotine57_t5_canonical"
WORKFLOW = ".github/workflows/serotine57-t5-gauge-verify.yml"
ORDER = ["P196.X07FiveReturnFullGauge." + x for x in ("Source", "Width", "Residue", "Main")]

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def record(path, raw, kind):
    return {"path": path, "bytes": len(raw), "sha256": sha(raw), "kind": kind}

def base_bytes(path):
    return subprocess.check_output(["git", "-C", str(REPO), "show", BASE + ":" + path])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--helper", type=Path, default=HERE / "reuse_imports.py")
    parser.add_argument("--source-dir", type=Path, default=GAUGE / "canonical/lean/P196/X07FiveReturnFullGauge")
    parser.add_argument("--source-hashes-json", type=Path, default=HERE / "repaired-source-hashes.json")
    args = parser.parse_args()
    expected_sources = json.loads(args.source_hashes_json.read_text())
    if set(expected_sources) != {"Source", "Width", "Residue", "Main"}:
        raise SystemExit("Exactly four reviewed source hashes required")
    helper = args.helper.read_bytes()
    ast.parse(helper)
    imported_raw = (GAUGE / "cache_export/input-manifest.json").read_bytes()
    if sha(imported_raw) != "7e42a94b8a299317ff307aeec9f2d32894503649f1904a2801342e56aa22c2bd":
        raise SystemExit("Accepted source manifest changed")
    imported = json.loads(imported_raw)
    if len(imported["modules"]) != 38:
        raise SystemExit("Expected 38 unchanged imports")
    registry_raw = (GAUGE / "canonical/X07FiveReturnFullGauge.json").read_bytes()
    if sha(registry_raw) != "04646c32855fa1bed0f67a48a5d7e3bf65b724c4f68b5b0e3212fc56c3b63823":
        raise SystemExit("Reviewed registry changed")
    registry = json.loads(registry_raw)["X07FiveReturnFullGauge"]
    if registry["modules"] != ORDER or len(registry["endpoints"]) != 30:
        raise SystemExit("Registry scope mismatch")
    report_path = "reports/research/X07FiveReturnFullGauge/SOURCE_ONLY.md"
    report_raw = (GAUGE / "canonical" / report_path).read_bytes()
    if sha(report_raw) != "29d349a49ac27449565ee8830c80ad37d9fffec87b12af208042029a322c0556":
        raise SystemExit("Reviewed source-only report changed")
    payload, files, source_paths = {}, [], []
    for module in ORDER:
        name = module.rsplit(".", 1)[1]
        path = "lean/" + module.replace(".", "/") + ".lean"
        raw = (args.source_dir / (name + ".lean")).read_bytes()
        if sha(raw) != expected_sources[name]:
            raise SystemExit("Reviewed candidate changed: " + module)
        payload[path] = raw
        files.append(record(path, raw, "new_source_candidate"))
        source_paths.append(path)
    registry_path = "lean/registry.d/X07FiveReturnFullGauge.json"
    payload[registry_path], payload[report_path] = registry_raw, report_raw
    files += [record(registry_path, registry_raw, "new_registry"), record(report_path, report_raw, "source_only_report")]
    for module in imported["import_order"]:
        row = imported["modules"][module]
        raw = base_bytes(row["source_path"])
        if sha(raw) != row["source_sha256"] or len(raw) != row["source_bytes"]:
            raise SystemExit("Unchanged dependency source mismatch: " + module)
        files.append(record(row["source_path"], raw, "unchanged_import_source"))
    for path in ("tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json", "lean/registry.json"):
        files.append(record(path, base_bytes(path), "unchanged_canonical_input"))
    donor_raw = (HERE / "import-donor.json").read_bytes()
    donor = json.loads(donor_raw)
    if donor["bootstrapped_inputs_sha256"] != "c502b1c447ba1f9f5dee335a52b0ba1243b7a9d8ca197c89080f3231918b1b26":
        raise SystemExit("Unexpected immutable donor")
    payload[PACKET + "/reuse_imports.py"] = helper
    payload[PACKET + "/import-donor.json"] = donor_raw
    files += [record(PACKET + "/reuse_imports.py", helper, "artifact_reuse_helper"), record(PACKET + "/import-donor.json", donor_raw, "immutable_accepted_donor")]
    template = (HERE / "workflow.template.yml.txt").read_bytes()
    if template.count(b"__P196_MANIFEST_SHA256__") != 2:
        raise SystemExit("Unexpected workflow manifest placeholder count")
    manifest = {
        "schema": "p196-t5-gauge-canonical-reuse-v1", "mode": "REUSE_IMMUTABLE_ACCEPTED_IMPORTS", "donor_artifact_id": 17795473441, "donor_run_id": 51653028348, "status": "SOURCE_ONLY_PREPARED_NOT_EXECUTED",
        "repository": "taco-jpg/p196-algorithm", "branch": "ci/serotine57-t5-gauge", "publication_parent": PARENT,
        "base_commit": BASE, "new_module_order": ORDER, "new_source_paths": source_paths, "endpoint_count": 30,
        "unchanged_import_count": 38, "unchanged_import_order": imported["import_order"], "unchanged_import_roots": imported["roots"],
        "files": sorted(files, key=lambda row: row["path"]), "workflow_path": WORKFLOW, "workflow_template_sha256": sha(template),
        "canonical_verifier": "python3 -B tools/verify.py --changed " + BASE + " --report-json $P196_EVIDENCE/verification.json",
        "resource_limits": {"cpu_count": 1, "address_space_bytes": 8589934592, "cpu_seconds": 1200, "whole_batch_term_seconds": 1190, "whole_batch_kill_grace_seconds": 10, "lean_jobs": 1, "kernel_replay_jobs": 1, "kernel_replay_batch_size": 1},
        "old_source_restoration_policy": "Reuse the immutable donor fresh accepted objects and complete Lake auxiliaries after exact file checks. No old dependency compilation or replay. Historical keys do not authorize object acceptance.",
        "proof_failure_recovery": "Retain an immutable recovered-import artifact before the new-source gate. Source repairs must consume that artifact with exact pins rather than rebuild old imports.",
        "native_executions_during_preparation": 0, "old_dependency_builds": 0, "old_dependency_replays": 0, "cache_save": False, "main_writes": False,
    }
    raw = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    digest = sha(raw)
    payload[PACKET + "/input-manifest.json"] = raw
    workflow = template.replace(b"P196_EXPECTED_MANIFEST_SHA256: __P196_MANIFEST_SHA256__", ("P196_EXPECTED_MANIFEST_SHA256: " + digest).encode())
    if workflow.count(digest.encode()) != 1:
        raise SystemExit("Workflow pin substitution failed")
    payload[WORKFLOW] = workflow
    for name, content in payload.items():
        path = HERE / "payload" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
    (HERE / "input-manifest.json").write_bytes(raw)
    preparation = {"status": "PREPARED_NOT_EXECUTED", "manifest_sha256": digest, "workflow_sha256": sha(workflow), "workflow_template_sha256": sha(template), "helper_sha256": sha(helper), "payload_files": [record(name, content, "publication_payload") for name, content in sorted(payload.items())], "source_count": 4, "unchanged_import_count": 38, "native_executions": 0, "external_mutations": 0}
    (HERE / "preparation.json").write_text(json.dumps(preparation, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in preparation.items() if k != "payload_files"}, indent=2))

if __name__ == "__main__":
    main()
