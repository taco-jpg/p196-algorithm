#!/usr/bin/env python3
"""Bind the completed genuine prefix before any new P196 proof compilation."""
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def main():
    need(__debug__, "Python optimization is forbidden")
    root = Path.cwd()
    here = Path(__file__).resolve().parent
    source = json.loads((here / "source_manifest.json").read_text())
    pin = source["genuine_import_cache"]
    need(pin["status"] == "BOUND_COMPLETED_FACTORING_PREFIX", "Actual prefix export is not bound")
    for name, identity in source["files"].items():
        relative = ".github/workflows/research-41ada-native-closure-factoring.yml" if name == "../../../.github/workflows/research-41ada-native-closure-factoring.yml" else name
        path = root / relative
        need(path.is_file() and path.stat().st_size == identity["bytes"] and
             sha(path) == identity["sha256"], "Pinned source changed: " + name)
    need(sha(root / "lean/lakefile.toml") == "e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647" and
         not (root / "lean/lakefile.lean").exists(), "Canonical package configuration differs")
    need(json.loads((root / "lean/lake-manifest.json").read_text()).get("packages") == [],
         "Unexpected external package")
    downloaded = Path(os.environ["RUNNER_TEMP"]) / pin["download_subdirectory"]
    bundle_root = downloaded / pin["bundle_directory"]
    metadata = bundle_root / pin["bundle_filename"]
    need(sha(metadata) == pin["bundle_sha256"], "Completed prefix metadata differs")
    bundle = json.loads(metadata.read_text())
    need(bundle["schema"] == "p196-canonical-import-cache-repair-v2" and
         bundle["status"] == "FACTORING_PREFIX_READY" and bundle["cache_only"] is True and
         bundle["official_kernel_replays"] == bundle["ledger_writes"] == bundle["solver_calls"] == 0 and
         bundle["new_proof_acceptance"] is False, "Incomplete or differently scoped prefix")
    for key in ("source_base", "inventory_sha256", "plan_sha256", "producer_sha256", "producer_commit"):
        need(bundle[key] == pin[key], "Producer identity differs: " + key)
    rows = bundle["modules"]
    need([row["module"] for row in rows] == pin["modules"] and len(rows) == 20,
         "Prefix module coverage differs")
    retained = {row["module"]: row["prior_acceptance"]["accepted_key"]
                for row in rows if row["prior_acceptance"] is not None}
    expected = {row["module"]: row["accepted_key"] for group in source["accepted_dependency_receipts"]
                for row in group["required_modules"]}
    need(retained == expected and len(expected) == 4, "Original accepted-key coverage differs")
    need({row["sha256"] for row in bundle["prior_receipts"]} ==
         {group["report_sha256"] for group in source["accepted_dependency_receipts"]},
         "Original receipt coverage differs")
    compiler = Path(subprocess.check_output(["elan", "which", "lean"], cwd=root / "lean", text=True).strip()).resolve()
    lake = Path(subprocess.check_output(["elan", "which", "lake"], cwd=root / "lean", text=True).strip()).resolve()
    version = subprocess.check_output([str(compiler), "--version"], text=True).strip()
    need(sha(compiler) == bundle["compiler_sha256"] and sha(lake) == bundle["lake_sha256"] and
         version == bundle["compiler_version"], "Official runtime differs from genuine prefix")
    need(bundle["toolchain"] == (root / "lean/lean-toolchain").read_text().strip() ==
         "leanprover/lean4:v4.19.0", "Toolchain differs")
    output = Path(sys.argv[1])
    need(not output.exists(), "Use a fresh prefix binding receipt")
    record = {"schema": "p196-factoring-genuine-prefix-binding-v2",
              "status": "PASS_COMPLETED_PREFIX_SOURCE_AND_RUNTIME_BINDING",
              "bundle_sha256": pin["bundle_sha256"], "artifact_id": pin["artifact_id"],
              "producer_run": pin["run_id"], "producer_commit": pin["producer_commit"],
              "compiler_sha256": bundle["compiler_sha256"], "lake_sha256": bundle["lake_sha256"],
              "compiler_version": version, "llvm_backend": bundle["llvm_backend"],
              "module_count": 20, "historical_official_keys": retained,
              "live_trace_acceptance_not_inferred": True, "active_ledger_imports": 0,
              "p196_compilations": 0, "official_kernel_replays": 0, "solver_calls": 0,
              "ledger_writes": 0, "new_proof_acceptance": False,
              "outer_zip_digest_recomputed": False}
    output.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({"status": record["status"], "modules": 20, "retained_keys": 4}))

if __name__ == "__main__":
    main()

