#!/usr/bin/env python3
"""Run the unchanged canonical checkpoint auditor against this prefix only.

The temporary Git inventory retains the exact repository-relative prefix.
The final report is an output, excluded from its own input inventory and
from the checkpoint's file map to avoid a self-referential digest.
This is metadata validation, never Lean or canonical active-tree acceptance.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--verifier", required=True)
args = parser.parse_args()
checkpoint = Path(__file__).resolve().parents[1]
verifier = Path(args.verifier).resolve()
report_path = checkpoint / "metadata_precheck/prefix_audit_after.json"
prefix = Path("research/checkpoints/serotine33-original100")
inputs = [p for p in checkpoint.rglob("*") if p.is_file()
          and p != report_path
          and not any(part.startswith(".metadata_fixture_") for part in p.parts)]
fixture = Path(tempfile.mkdtemp(prefix=".metadata_fixture_", dir=checkpoint))
try:
    subprocess.run(["git", "init", "-q", str(fixture)], check=True)
    for source in inputs:
        target = fixture / prefix / source.relative_to(checkpoint)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(source)
    spec = importlib.util.spec_from_file_location("unchanged_checkpoint_auditor", verifier)
    auditor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(auditor)
    auditor.ROOT = fixture
    auditor.DATA = fixture / "docs/audit"
    result = auditor.run(False)
    result["scope"] = (
        "ISOLATED PREFIX ONLY: research/checkpoints/serotine33-original100. "
        "Unchanged canonical audit_checkpoints.run(False) against a temporary "
        "Git inventory; ROOT and DATA point only to that isolated fixture. "
        "The final report is excluded from its own input inventory. "
        "No full-repository, Lean, registry, catalog, or active-source gate run."
    )
    result["verifier_source_sha256"] = hashlib.sha256(verifier.read_bytes()).hexdigest()
    result["verifier_source_path"] = str(verifier)
    result["input_file_count"] = len(inputs)
    result["checkpoint_manifest_sha256"] = hashlib.sha256(
        (checkpoint / "manifest.json").read_bytes()).hexdigest()
    result["excluded_generated_output"] = "metadata_precheck/prefix_audit_after.json"
    report_path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in (
        "scope", "manifest_count", "file_record_count", "failure_count",
        "status_counts", "input_file_count", "checkpoint_manifest_sha256",
        "verifier_source_sha256")}, indent=2))
    raise SystemExit(1 if result["failure_count"] else 0)
finally:
    shutil.rmtree(fixture)
