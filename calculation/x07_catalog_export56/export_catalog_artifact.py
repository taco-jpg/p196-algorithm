#!/usr/bin/env python3
"""Read one original catalog artifact and export exact bytes; never run the catalog."""
from __future__ import annotations
import argparse
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import zipfile

PINS = {
    "calculation/x07_adaptive_collision/recovery/accepted171/export_accepted171.py":
        "e5f4a29542d27113a99a8f18b7c44238889636f1f49ca4e3a98fea6f5550d4d3",
    "calculation/x07_finite_aggregate/download.py":
        "3f528a4ec2b4dd3c5d631024a45e3e72cf491d3638610df4f39e0d10f496839b",
    "calculation/x07_finite_aggregate/intake.py":
        "a04e622a3d44c9aea2d11145308a3775cdb496735565bbc244dca128875f5ce9",
    "tools/research_catalog.py":
        "ba673f5824240c29fc9c86113b1eaac3cf279c7496650ec9c20d7146d116a9bd",
    "tools/test_catalog_active_scope.py":
        "1c7426fee5e8f78d39681b259b41e38cd5b06ca3d2411c1b122f60ba32506bdc",
}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, "Cannot load pinned module")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--policy", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    root, out = Path.cwd(), args.out.resolve()
    require(not out.exists(), "Export directory already exists")
    out.mkdir(parents=True)
    for name, expected in PINS.items():
        require(sha((root / name).read_bytes()) == expected, "Source pin changed: " + name)
    E = load_module("catalog_original_recovery_exporter",
        root / "calculation/x07_adaptive_collision/recovery/accepted171/export_accepted171.py")
    sys.path.insert(0, str(root / "calculation/x07_finite_aggregate"))
    D = load_module("catalog_original_artifact_downloader",
        root / "calculation/x07_finite_aggregate/download.py")
    policy = E.parse_json(args.policy.read_bytes())
    require(policy["repository"] == "taco-jpg/p196-algorithm", "Wrong repository")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root).decode().strip()
    require(head == policy["source_commit"], "Wrong source checkout")
    require(not subprocess.check_output(["git", "status", "--porcelain=v1", "-z"], cwd=root),
            "Source checkout is not clean")
    api = D.GitHub(policy["repository"], os.environ.get("GITHUB_TOKEN", ""))
    run = api.json("/actions/runs/" + str(policy["run_id"]))
    require(run["status"] == "completed" and run["conclusion"] == "success",
            "Catalog workflow did not succeed")
    require(run["head_sha"] == policy["workflow_commit"] and
            str(run["run_attempt"]) == str(policy["run_attempt"]) and
            run["path"] == policy["workflow_path"], "Workflow binding changed")
    rows = [r for r in api.artifacts(policy["run_id"]) if r["id"] == policy["artifact_id"]]
    require(len(rows) == 1, "Missing or duplicate original artifact")
    artifact = rows[0]
    require(not artifact["expired"] and artifact["name"] == policy["artifact_name"] and
            artifact["size_in_bytes"] == policy["artifact_bytes"] and
            artifact["digest"] == "sha256:" + policy["artifact_sha256"],
            "Original artifact identity changed")
    archive = out / "original_catalog_artifact.zip"
    api.download(policy["artifact_id"], archive)
    archive_pin = {"sha256": policy["artifact_sha256"], "bytes": policy["artifact_bytes"]}
    inventory = E.archive_inventory(archive, archive_pin)
    with zipfile.ZipFile(archive) as zipped:
        receipt_bytes = zipped.read("receipt.json")
        receipt = E.parse_json(receipt_bytes)
        require(receipt["status"] == "PASS", "Original catalog receipt is not PASS")
        require(receipt["source_commit"] == policy["source_commit"] and
                receipt["checked_out_commit"] == policy["source_commit"] and
                receipt["base_source_commit"] == policy["source_commit"] and
                receipt["protected_input_basis"] == policy["source_commit"],
                "Catalog source binding changed")
        require(receipt["workflow_commit"] == policy["workflow_commit"] and
                str(receipt["workflow_run_id"]) == str(policy["run_id"]) and
                str(receipt["workflow_run_attempt"]) == str(policy["run_attempt"]),
                "Original receipt workflow binding changed")
        require(receipt["unexpected_changed_paths"] == [] and
                receipt["protected_input_changes"] == [], "Protected inputs changed")
        require(receipt["catalog_tool_sha256"] == PINS["tools/research_catalog.py"],
                "Original generator differs")
        expected_commands = [
            ["python3", "tools/research_catalog.py", "--write"],
            ["python3", "tools/research_catalog.py", "--check"],
        ]
        require([x["command"] for x in receipt["invocations"]] == expected_commands and
                all(x["returncode"] == 0 for x in receipt["invocations"]),
                "Not one successful write and one successful check")
        constants = {}
        for node in ast.parse((root / "tools/research_catalog.py").read_text()).body:
            if isinstance(node, ast.Assign):
                for target in node.targets:
                    if isinstance(target, ast.Name) and target.id in ("OUTPUTS", "OBSOLETE_OUTPUTS"):
                        constants[target.id] = ast.literal_eval(node.value)
        outputs = list(constants["OUTPUTS"])
        obsolete = set(constants["OBSOLETE_OUTPUTS"])
        require(len(outputs) == 12 and receipt["declared_outputs"] == outputs and
                set(receipt["obsolete_outputs"]) == obsolete, "Declared output set changed")
        require(len({r["path"] for r in receipt["generated_files"]}) == 12,
                "Duplicate or incomplete generated-file record")
        generated = {r["path"]: r for r in receipt["generated_files"]}
        require(set(generated) == set(outputs), "Generated output coverage changed")
        require({r["path"] for r in receipt["changed_files"]} <= set(outputs) | obsolete,
                "Unexpected changed file")
        summary = E.parse_json(zipped.read("generated-files/docs/catalog/summary.json"))
        require(summary == receipt["generated_summary"], "Generated summary binding changed")
        blobs = []
        for name in outputs:
            member = "generated-files/" + name
            item = generated[name]
            require(item["artifact_path"] == member and member in inventory,
                    "Generated member identity changed")
            data = zipped.read(member)
            require(len(data) == item["bytes"] and sha(data) == item["sha256"] and
                    receipt["after"][name] == item["sha256"], "Generated member digest differs")
            target = out / member
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            blobs.append({"path": name, "export_name": member, "bytes": len(data),
                          "sha256": sha(data), "git_blob": git_blob})
        (out / "receipt.json").write_bytes(receipt_bytes)
    (out / "artifact_metadata.json").write_bytes(E.canonical(artifact))
    (out / "workflow_run.json").write_bytes(E.canonical(run))
    manifest = {
        "schema": "p196-catalog-original-artifact-export-v1",
        "status": "PASS_EXACT_ORIGINAL_ARTIFACT_AND_GENERATED_OUTPUTS",
        "policy": policy, "source_pins": PINS, "archive_pin": archive_pin,
        "original_archive_inventory": inventory,
        "original_receipt_sha256": sha(receipt_bytes),
        "generated_blob_pins": blobs,
        "deleted_obsolete_paths": [r["path"] for r in receipt["changed_files"] if not r["exists"]],
        "exporter": "unchanged accepted171 emit_export",
        "catalog_invocations_in_this_export": 0,
        "Lean_invocations": 0, "test_invocations": 0, "Git_writes": 0,
    }
    (out / "export_manifest.json").write_bytes(E.canonical(manifest))
    E.OUTPUT_NAMES = tuple(["original_catalog_artifact.zip", "receipt.json",
        "artifact_metadata.json", "workflow_run.json", "export_manifest.json"] +
        [r["export_name"] for r in blobs])
    export_inventory = {name: E.file_pin(out / name) for name in E.OUTPUT_NAMES}
    (out / "export_inventory.json").write_bytes(E.canonical(export_inventory))
    require(not subprocess.check_output(["git", "status", "--porcelain=v1", "-z"], cwd=root),
            "Read-only export changed checkout")
    E.emit_export(out, export_inventory)
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
