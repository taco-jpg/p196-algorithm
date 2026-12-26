#!/usr/bin/env python3
"""Bind the unchanged positive-sample packet to the auditor's supported file map."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
MANIFEST = "reports/research/Actual196PositiveSampleProvenance/publication_manifest.json"
RECEIPT = "reports/research/Actual196PositiveSampleProvenance/verification.json"
ORIGINAL_COMMIT = "ebecf62e083034c8faae625e69c190530974ed38"
ORIGINAL_BLOB = "c6662317c0cb1e8d019cf79916e3beea0c71cf71"
ORIGINAL_SHA256 = "6952e15895549c9bef0628c61ff070cf3439e5cc0cbee200b09a1e30ea9f2ca0"
RECEIPT_BLOB = "4d4f40dd4c41aed9013e3f5cbc6d1167c39d17de"
RECEIPT_SHA256 = "b18ac0b6eb67a00800e03ce4977f699d51a12aea49b56a768412089941f80f67"
VALIDATOR = "research/checkpoints/4363-t240-fifth/verify-positive-manifest-binding.py"

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    old_raw = subprocess.check_output(["git", "show", ORIGINAL_COMMIT + ":" + MANIFEST], cwd=ROOT)
    assert blob(old_raw) == ORIGINAL_BLOB and sha(old_raw) == ORIGINAL_SHA256
    old = json.loads(old_raw)
    current_raw = (ROOT / MANIFEST).read_bytes()
    current = json.loads(current_raw)
    assert set(current) == set(old) | {"files", "integrity_binding"}
    assert {k: v for k, v in current.items() if k not in {"files", "integrity_binding"}} == old
    binding = current["integrity_binding"]
    assert binding["original_commit"] == ORIGINAL_COMMIT
    assert binding["original_manifest_git_blob"] == ORIGINAL_BLOB
    assert binding["original_manifest_sha256"] == ORIGINAL_SHA256
    assert binding["canonical_receipt_git_blob"] == RECEIPT_BLOB
    assert binding["canonical_receipt_sha256"] == RECEIPT_SHA256
    assert binding["validator"] == VALIDATOR

    receipt_raw = (ROOT / RECEIPT).read_bytes()
    assert blob(receipt_raw) == RECEIPT_BLOB and sha(receipt_raw) == RECEIPT_SHA256
    receipt = json.loads(receipt_raw)
    assert receipt["status"] == "passed" and receipt["errors"] == []
    group = old["project"]
    registry_raw = (ROOT / old["registry_path"]).read_bytes()
    assert sha(registry_raw) == old["registry_sha256"]
    assert blob(registry_raw) == old["registry_git_blob"]
    registry = json.loads(registry_raw)[group]
    modules = old["modules"]
    dependencies = old["canonical_dependencies"]
    names = [m["module"] for m in modules]
    dependency_names = [m["module"] for m in dependencies]
    assert len(set(names)) == len(names) == old["source_count"] == 5
    assert len(set(dependency_names)) == len(dependency_names) == old["canonical_dependency_count"] == 9
    assert set(names).isdisjoint(dependency_names)
    assert set(registry["modules"]) == set(names)
    assert set(receipt["phases"]["kernel_replay"]["accepted_module_keys"]) == set(names)
    direct = {n for m in modules for n in m["imports"]} - set(names)
    assert direct == set(dependency_names)

    expected_files = {}
    for entry in modules + dependencies:
        name = entry["module"]
        path = entry["path"]
        assert path == "lean/" + name.replace(".", "/") + ".lean"
        raw = (ROOT / path).read_bytes()
        assert len(raw) == entry["bytes"]
        assert sha(raw) == entry["source_sha256"] == receipt["source_modules_sha256"][name]
        assert blob(raw) == entry["git_blob"]
        assert path not in expected_files
        expected_files[path] = {"sha256": entry["source_sha256"], "bytes": entry["bytes"]}
    for entry in modules:
        actual_imports = [
            word for line in (ROOT / entry["path"]).read_text().splitlines()
            if line.startswith("import ") for word in line.removeprefix("import ").split()
        ]
        assert actual_imports == entry["imports"], entry["module"]

    endpoints = [e for m in modules for e in m["printed_endpoints"]]
    endpoint_modules = {e: m["module"] for m in modules for e in m["printed_endpoints"]}
    observed = receipt["endpoint_audits"][group]["observed_axioms"]
    assert len(endpoints) == len(set(endpoints)) == old["audited_endpoint_count"] == 51
    assert endpoint_modules == registry["endpoint_modules"]
    assert set(endpoints) == set(registry["endpoints"]) == set(observed)
    assert receipt["phases"]["axioms"]["endpoint_entries_checked"] == 51
    assert all(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} for axioms in observed.values())
    expected_files[old["registry_path"]] = {"sha256": old["registry_sha256"], "bytes": len(registry_raw)}
    expected_files[RECEIPT] = {"sha256": RECEIPT_SHA256, "bytes": len(receipt_raw)}
    assert len(expected_files) == 16 and current["files"] == expected_files
    result = {
        "status": "PASS_EXACT_PUBLICATION_METADATA_BINDING",
        "original_commit": ORIGINAL_COMMIT,
        "original_manifest_git_blob": ORIGINAL_BLOB,
        "original_manifest_sha256": ORIGINAL_SHA256,
        "current_manifest_sha256": sha(current_raw),
        "canonical_receipt_git_blob": RECEIPT_BLOB,
        "canonical_receipt_sha256": RECEIPT_SHA256,
        "canonical_source_commit": receipt["source_commit"],
        "source_count": 5, "direct_dependency_count": 9, "endpoint_count": 51,
        "file_identity_count": 16, "all_original_fields_preserved": True,
        "new_Lean_compiler_calls": 0, "new_kernel_replays": 0,
        "scope": "Metadata integrity and correspondence only; reuses the existing canonical acceptance receipt."
    }
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
