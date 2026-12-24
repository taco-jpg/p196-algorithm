#!/usr/bin/env python3
"""Preserve genuine existing Lake auxiliaries after a successful official gate."""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
EXPORTER = "calculation/direct196_odd_overflow_5c8c/recovery/global1_ancillaries/export_existing_ancillaries.py"
EXPORTER_SHA256 = "11dab3c1847e559ed4bfc3a85988860fa383bb8b7151e87666a61779c625d4f2"
MAX_FILE = 268435456
MAX_TOTAL = 1073741824

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--closure-dir", required=True)
    parser.add_argument("--cache-export-dir", required=True)
    args = parser.parse_args()
    root = Path.cwd().resolve()
    temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    output = Path(args.closure_dir).resolve()
    cache = Path(args.cache_export_dir).resolve()
    if not (output.is_relative_to(temp) and cache.is_relative_to(temp) and
            not output.is_relative_to(root) and not cache.is_relative_to(root)):
        raise ValueError("existing bounded RUNNER_TEMP outputs required")
    source = root / EXPORTER
    if hashlib.sha256(source.read_bytes()).hexdigest() != EXPORTER_SHA256:
        raise ValueError("reviewed observation helper hash")
    spec = importlib.util.spec_from_file_location("original_aux_observer", source)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    require = helper.require
    metadata_paths = [output / name for name in ("manifest.json", "verification.json",
                      "native_replay_ledger_binding.json", "kernel-replay-ok.json")]
    metadata_paths += [cache / "receipt.json", cache / "original_metadata/manifest.json",
                       cache / "policy.json"]
    metadata_snapshots = [(path, temp, helper.file_record(path, temp, MAX_FILE))
                          for path in metadata_paths]
    load = lambda path: json.loads(helper.safe_file(path, temp).read_bytes())
    manifest = load(output / "manifest.json")
    report = load(output / "verification.json")
    binding = load(output / "native_replay_ledger_binding.json")
    prior = load(cache / "receipt.json")
    original = load(cache / "original_metadata/manifest.json")
    policy = load(cache / "policy.json")
    require(prior["status"] == "EXACT_REQUIRED_ANCILLARY_SUBSET_EXPORT" and
            prior["eligible_for_declared_import_closure_subset_reuse"] and
            prior["recovery_source"] == os.environ["GITHUB_SHA"],
            "same-source validated pre-gate closure")
    require(report["status"] == "passed" and
            report["source_commit"] == os.environ["GITHUB_SHA"] and
            manifest["source_commit"] == os.environ["GITHUB_SHA"] and
            manifest["gate_status"] == "passed" and
            not manifest["missing_sources"] and not manifest["missing_objects"],
            "successful original gate and complete triple export")
    require(binding["status"] == "EXACT_OFFICIAL_LEDGER_COPY" and
            binding["source_commit"] == os.environ["GITHUB_SHA"] and
            binding["report_sha256"] == helper.file_record(
                output / "verification.json", temp, MAX_FILE)["sha256"] and
            binding["ledger_sha256"] == helper.file_record(
                output / "kernel-replay-ok.json", temp, MAX_FILE)["sha256"],
            "unchanged official report and ledger binding")
    expected_new = set(policy["selected_roots"])
    require(set(report["requested_build_modules"]) == expected_new and
            len(expected_new) == 7, "exact seven selected modules")
    original_rows = {row["module"]: row for row in original["modules"]}
    rows = {row["module"]: row for row in manifest["modules"]}
    require(len(original_rows) == 160 and len(rows) == len(manifest["modules"]) and
            set(rows) == set(original_rows) | expected_new, "exact 167-module package")
    omitted = set(prior["required_import_closure"]["omitted_ancillary_modules"])
    require(omitted == {"P196.Direct196Overflow.FirstHitSharpAllTimes"} and
            not omitted & set(prior["required_import_closure"]["reachable_modules"]),
            "only unreachable ancillary omission")
    target_root = output / "lake_ancillaries"
    require(not target_root.exists(), "fresh nonhidden ancillary directory")
    target_root.mkdir()
    records, missing, snapshots, total = [], [], list(metadata_snapshots), 0
    for name in sorted(rows):
        require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", name) is not None,
                "valid module path")
        stem = name.replace(".", "/")
        row = rows[name]
        files = {entry["path"]: entry for entry in row["files"]}
        require(set(files) == {"lean/" + stem + ext for ext in (".lean", ".olean", ".trace")},
                "complete source/object/trace binding")
        if name in original_rows:
            require(files == {entry["path"]: entry for entry in original_rows[name]["files"]},
                    "old accepted triple changed after gate: " + name)
        else:
            require(row["selected_by_report"] and row["current_gate_kernel_acceptance"],
                    "new selected module lacks original acceptance")
        identity = {}
        for ext in (".lean", ".olean", ".trace"):
            relative = "lean/" + stem + ext
            current = (root / relative if ext == ".lean" else
                       root / "lean/.lake/build/lib/lean" / (stem + ext))
            expected = {"bytes": files[relative]["bytes"], "sha256": files[relative]["sha256"]}
            require(helper.file_record(current, root, MAX_FILE) == expected and
                    helper.file_record(output / relative, temp, MAX_FILE) == expected,
                    "same current and archived triple")
            identity[ext] = expected
            snapshots.append((current, root, expected))
            snapshots.append((output / relative, temp, expected))
        for ext, directory in ((".ilean", "lean/.lake/build/lib/lean"),
                               (".c", "lean/.lake/build/ir"),
                               (".bc", "lean/.lake/build/ir")):
            current = root / directory / (stem + ext)
            if not current.exists() and not current.is_symlink():
                if ext == ".bc":
                    continue
                require(name in omitted, "required auxiliary missing: " + name + ext)
                missing.append({"module": name, "extension": ext})
                continue
            before = helper.file_record(current, root, MAX_FILE)
            require(total + before["bytes"] <= MAX_TOTAL, "bounded auxiliary export")
            relative = "lake_ancillaries/" + stem + ext
            copied = helper.copy_existing(current, output / relative, root, MAX_FILE)
            total += copied["bytes"]
            records.append(dict(copied, module=name, extension=ext, path=relative,
                                original_cache_path=directory + "/" + stem + ext,
                                same_triple=identity))
            snapshots.append((current, root, copied))
    for path, boundary, expected in snapshots:
        require(helper.file_record(path, boundary, MAX_FILE) == expected,
                "input changed during auxiliary export")
    receipt = {
        "schema": "p196.genuine-lake-auxiliary-export.v1",
        "status": "EXACT_EXISTING_AUXILIARY_BYTES",
        "source_commit": os.environ["GITHUB_SHA"],
        "run_id": os.environ["GITHUB_RUN_ID"],
        "manifest_sha256": helper.file_record(output / "manifest.json", temp, MAX_FILE)["sha256"],
        "report_sha256": binding["report_sha256"],
        "native_ledger_sha256": binding["ledger_sha256"],
        "pre_gate_cache_receipt_sha256": helper.file_record(cache / "receipt.json", temp, MAX_FILE)["sha256"],
        "module_count": len(rows), "files": records,
        "bytes": total, "missing_unreachable_auxiliaries": missing,
        "complete_all_module_auxiliaries": not missing,
        "existing_bytes_only": True, "timestamps_or_trace_keys_constructed": False,
        "lean_invocations": 0, "replay_invocations": 0,
        "additional_proof_acceptance_claimed": False
    }
    (output / "lake_auxiliaries.json").write_bytes(helper.json_bytes(receipt))
    print(json.dumps({"status": receipt["status"], "files": len(records),
                      "bytes": total, "missing": missing}, sort_keys=True))

if __name__ == "__main__":
    main()
