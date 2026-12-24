#!/usr/bin/env python3
"""Package a completed aggregate gate without starting Lean or changing a ledger."""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import driver as aggregate
from download import GitHub, artifact_requests
from intake import (strict_json, digest, validate_artifact_metadata, validate_extracted_zip,
                    validate_preparation, validate_module_receipt, require_same_snapshot,
                    unique_imports, package_manifest, unchanged_package)
from bundle import Builder, canonical, require, sha_bytes, sha_file

def committed_file(root, commit, relative):
    data = subprocess.run(["git", "show", commit + ":" + relative], cwd=root,
                          capture_output=True, check=True).stdout
    expected = sha_bytes(data)
    require(expected == digest(root / relative), "Runtime input differs from committed source: " + relative)
    return expected

def validate_completed(gate, config, plan, inventory_path, source_commit, run_id, run_attempt):
    context = strict_json(gate.context_path)
    require(context.get("status") == "ready" and context.get("source_commit") == source_commit,
            "Aggregate preparation is not accepted for this source")
    require(str(context.get("run_id")) == str(run_id)
            and str(context.get("run_attempt")) == str(run_attempt), "Aggregate run identity differs")
    require(context.get("plan_sha256") == digest(gate.manifest_path)
            and context.get("foundation_driver_sha256") == config["finite"]["driver_sha256"]
            and context.get("aggregate_driver_sha256") == digest(Path(aggregate.__file__)),
            "Accepted aggregate implementation/configuration changed")
    require(context.get("ledger_written") is False and context.get("imported_leaf_replays_performed") == 0,
            "Unexpected aggregate replay/ledger scope")
    require(gate.protected_inputs() == context.get("protected_inputs"), "Protected inputs changed")
    summary_path = gate.directory / "summary.json"
    summary = strict_json(summary_path)
    require(summary.get("status") == "passed" and summary.get("ledger_written") is False
            and summary.get("imported_leaf_replays_performed") == 0
            and summary.get("historical_leaf_count") == 61
            and summary.get("historical_common_count") == 2, "Aggregate completion did not pass")
    intake_path = gate.context_path.parent / "finite_intake.json"
    require(digest(intake_path) == context.get("finite_intake_sha256")
            == summary.get("historical_intake_sha256"), "Accepted finite intake changed")
    intake = strict_json(intake_path)
    require(intake.get("status") == "passed" and intake.get("leaf_receipts_checked") == 61
            and intake.get("common_receipts_checked") == 16 and intake.get("unique_modules") == 63,
            "Finite cohort is incomplete")
    require(digest(inventory_path) == context.get("inventory_sha256"), "Original artifact inventory changed")
    inventory = strict_json(inventory_path)
    require(inventory.get("status") == "downloaded_not_mathematically_validated", "Invalid original discovery")
    expected = {row["name"]: row for row in artifact_requests(config, plan)}
    expected[config["base"]["artifact_name"]] = {"kind": "base", "name": config["base"]["artifact_name"]}
    rows = {row["name"]: row for row in inventory["artifacts"]}
    require(len(rows) == len(inventory["artifacts"]) and set(rows) == set(expected), "Incomplete artifact cohort")
    for name, row in rows.items():
        require(all(row.get(key) == value for key, value in expected[name].items()), "Artifact assignment changed")
        origin = config["base"] if row["kind"] == "base" else config["finite"]
        pin = {"name": name, "run_id": origin["run_id"], "source_commit": origin["source_commit"]}
        if row["kind"] == "base":
            pin.update(id=origin["artifact_id"], zip_sha256=origin["zip_sha256"])
        expected_hash = validate_artifact_metadata(row["metadata"], pin)
        require(sha_file(row["archive"]) == row.get("zip_sha256") == expected_hash, "Original ZIP changed")
        validate_extracted_zip(row["archive"], row["directory"])
    return context, summary, intake, inventory, rows

def original_report_archive(config, path, evidence_directory):
    path = Path(path)
    expected = config["base"]
    if path.exists():
        require(sha_file(path) == expected["report_zip_sha256"], "Wrong provided original verification ZIP")
        return path
    api = GitHub(config["repository"], os.environ.get("GITHUB_TOKEN", ""))
    found = [row for row in api.artifacts(expected["run_id"])
             if row["id"] == expected["report_artifact_id"]]
    require(len(found) == 1, "Missing original verification artifact")
    row = found[0]
    validate_artifact_metadata(row, {"id": expected["report_artifact_id"],
        "run_id": expected["run_id"], "source_commit": expected["source_commit"],
        "zip_sha256": expected["report_zip_sha256"]})
    path.parent.mkdir(parents=True, exist_ok=True)
    api.download(row["id"], path)
    require(sha_file(path) == expected["report_zip_sha256"]
            and path.stat().st_size == row["size_in_bytes"], "Downloaded verification ZIP changed")
    evidence_directory.mkdir(parents=True, exist_ok=True)
    (evidence_directory / "base_verification_artifact.json").write_bytes(canonical(row))
    return path

def package(args):
    config, policy = strict_json(args.manifest), strict_json(args.policy)
    require(policy["repository"] == config["repository"] == "taco-jpg/p196-algorithm", "Wrong repository")
    require(config["base"]["source_commit"] == policy["accepted_base_source_commit"], "Unreviewed accepted-base source")
    root = aggregate.ROOT
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root,
                          capture_output=True, text=True, check=True).stdout.strip()
    require(head == args.source_commit, "Packaging checkout differs from external source pin")
    foundation = aggregate.load_foundation(config)
    plan = aggregate.load_finite_plan(config, foundation)
    gate = aggregate.make_gate_class(foundation)(args, config, plan)
    for relative in policy["runtime_sources"]:
        committed_file(root, args.source_commit, relative)
    for path in (args.manifest, args.policy):
        relative = Path(path).resolve().relative_to(root).as_posix()
        committed_file(root, args.source_commit, relative)
    context, summary, intake, inventory, rows = validate_completed(
        gate, config, plan, args.inventory, args.source_commit, args.run_id, args.run_attempt)
    finite = config["finite"]
    prefix = f'x07-finite-{finite["run_id"]}-{finite["run_attempt"]}'
    preparations, records, packages, receipt_index = {}, [], [], []
    for shard in range(8):
        folder = Path(rows[f"{prefix}-s{shard}-prepare"]["directory"])
        preparations[shard] = (folder, validate_preparation(folder, finite, plan))
        packages.append((f"evidence/finite/prepare-s{shard}", folder))
        for slot, entry in enumerate(plan["common_modules"]):
            package_path = Path(rows[f"{prefix}-s{shard}-common{slot}"]["directory"])
            record = validate_module_receipt(package_path, folder, preparations[shard][1],
                                             entry, finite, plan, foundation, shard)
            records.append(record)
            packages.append((f"evidence/finite/common-s{shard}-{slot}", package_path))
            receipt_index.append({"kind": "historical", "module": entry["module"], "shard": shard,
                "receipt_path": f"evidence/finite/common-s{shard}-{slot}/receipt.json",
                "receipt_sha256": record["receipt_sha256"]})
    for entry in plan["leaves"]:
        shard = entry["shard"]
        folder, preparation = preparations[shard]
        package_path = Path(rows[f'{prefix}-s{shard}-leaf{entry["slot"]}']["directory"])
        record = validate_module_receipt(package_path, folder, preparation,
                                         entry, finite, plan, foundation, shard)
        records.append(record)
        packages.append((f'evidence/finite/leaf-s{shard}-{entry["slot"]}', package_path))
        receipt_index.append({"kind": "historical", "module": entry["module"], "shard": shard,
            "receipt_path": f'evidence/finite/leaf-s{shard}-{entry["slot"]}/receipt.json',
            "receipt_sha256": record["receipt_sha256"]})
    require(len(records) == 77, "Incomplete historical receipt copies")
    imported = unique_imports(records, [row["module"] for row in plan["common_modules"] + plan["leaves"]])
    require(imported == gate.imported and records == intake["all_receipt_copies"], "Historical intake differs from original acceptance")
    for record in records:
        require_same_snapshot(record["snapshot"], gate.raw_snapshot(record["module"]))
    fresh, fresh_summary = {}, []
    for entry in gate.leaves:
        record = gate.validate_fresh_dependency(entry["module"])
        require_same_snapshot(record["snapshot"], gate.snapshot(entry["module"]))
        fresh[entry["module"]] = record
        fresh_summary.append({"module": entry["module"], "source_sha256": record["source_sha256"],
            "olean_sha256": record["olean_sha256"], "receipt_sha256": record["receipt_sha256"],
            "endpoints": entry["endpoints"], "fresh_replay_in_this_job": True})
        packages.append(("evidence/aggregate/" + gate.aggregate_directory(entry["module"]).name,
                         gate.aggregate_directory(entry["module"])))
        receipt_index.append({"kind": "fresh_aggregate", "module": entry["module"],
            "receipt_path": "evidence/aggregate/" + gate.aggregate_directory(entry["module"]).name + "/receipt.json",
            "receipt_sha256": record["receipt_sha256"]})
    require(fresh_summary == summary.get("fresh_modules"), "Fresh aggregate completion scope changed")
    base_row = rows[config["base"]["artifact_name"]]
    evidence_directory = Path(args.out) / "durability_inputs"
    report_zip = original_report_archive(config, args.base_report_zip, evidence_directory)
    builder = Builder(base_row["archive"], report_zip, config["base"], policy["native_evidence"])
    evidence_snapshots = []
    validated_packages = {record["package"]: record["package_manifest"]
                          for record in records + list(fresh.values())}
    packages.append(("evidence/aggregate/prepare", gate.context_path.parent))
    for logical, folder in packages:
        captured = validated_packages.get(str(folder))
        if captured is None:
            captured = package_manifest(folder)
        builder.add_tree(logical, folder, captured)
        evidence_snapshots.append((folder, captured))
    builder.add("evidence/aggregate/summary.json", gate.directory / "summary.json")
    builder.add("evidence/aggregate/discovery.json", args.inventory, context["inventory_sha256"])
    if evidence_directory.is_dir():
        builder.add_tree("evidence/durability_inputs", evidence_directory)
    builder.add("configuration/aggregate-manifest.json", args.manifest, context["plan_sha256"])
    policy_sha256 = committed_file(root, args.source_commit, Path(args.policy).resolve().relative_to(root).as_posix())
    builder.add("configuration/durability-policy.json", args.policy, policy_sha256)
    for relative in sorted(set(policy["runtime_sources"]) | set(gate.plan["protected_sha256"])
                           | set(gate.plan["protected_git_blobs"])):
        runtime_sha256 = committed_file(root, args.source_commit, relative)
        builder.add("runtime/" + relative, root / relative, runtime_sha256)
    closure = []
    recovered = context["dependency_recovery"]["recovered"]
    for module in gate.closure(list(gate.all_entries)):
        accepted = imported.get(module) or fresh.get(module) or recovered.get(module)
        require(accepted is not None, "Unaccounted dependency object")
        relative = foundation.module_rel(module)
        source = foundation.LEAN / relative
        obj = foundation.LEAN / ".lake/build/lib/lean" / relative.with_suffix(".olean")
        source_logical = "closure/lean/" + relative.as_posix()
        object_logical = "closure/lean/" + relative.with_suffix(".olean").as_posix()
        builder.add(source_logical, source, accepted["source_sha256"])
        builder.add(object_logical, obj, accepted["olean_sha256"])
        row = {"module": module, "imports": gate.dependencies(module),
               "source_path": source_logical, "source_sha256": accepted["source_sha256"],
               "object_path": object_logical, "object_sha256": accepted["olean_sha256"],
               "trace_path": None, "trace_sha256": accepted["trace_sha256"],
               "acceptance_origin": "historical_finite" if module in imported else
                                    "fresh_aggregate" if module in fresh else "exact_accepted_base_recovery"}
        trace = obj.with_suffix(".trace")
        if accepted["trace_sha256"] is not None:
            row["trace_path"] = "closure/lean/" + relative.with_suffix(".trace").as_posix()
            builder.add(row["trace_path"], trace, accepted["trace_sha256"])
        else:
            require(not trace.exists(), "Unexpected dependency trace")
        closure.append(row)
    scope = {"aggregate_source_commit": args.source_commit,
             "aggregate_run_id": str(args.run_id), "aggregate_run_attempt": str(args.run_attempt),
             "aggregate_manifest_sha256": context["plan_sha256"],
             "aggregate_summary_sha256": digest(gate.directory / "summary.json"),
             "aggregate_preparation_sha256": digest(gate.context_path),
             "historical_intake_sha256": digest(gate.context_path.parent / "finite_intake.json"),
             "durability_policy_sha256": policy_sha256,
             "finite_source_commit": finite["source_commit"], "finite_run_id": finite["run_id"],
             "historical_leaf_modules": 61, "historical_common_modules": 2,
             "historical_receipt_copies": 77, "fresh_aggregate_modules": fresh_summary,
             "toolchain": config["aggregate"]["toolchain"],
             "official_checker": config["aggregate"]["official_checker"],
             "accepted_base": config["base"], "native_evidence": policy["native_evidence"]}
    evidence = {"preparations": 8, "historical_receipt_copies": 77,
                "fresh_aggregate_receipts": len(fresh), "original_receipt_bytes_rewritten": False,
                "closure_module_count": len(closure), "receipts": receipt_index}
    report = builder.write(args.package_out, scope, closure, evidence, policy["max_archive_bytes"])
    # Check the exact evidence snapshots again after writing. Historical copies
    # must still equal the original digest-pinned ZIPs; fresh receipts must still
    # satisfy the existing reader and match the bytes archived above.
    for row in rows.values():
        require(sha_file(row["archive"]) == row["zip_sha256"], "Original artifact changed while packaging")
        validate_extracted_zip(row["archive"], row["directory"])
    for entry in gate.leaves:
        require(gate.validate_fresh_dependency(entry["module"]) == fresh[entry["module"]],
                "Fresh receipt/log binding changed while packaging")
    for folder, captured in evidence_snapshots:
        unchanged_package(folder, captured)
    require(digest(args.manifest) == context["plan_sha256"] and digest(args.policy) == policy_sha256,
            "Committed configuration changed while packaging")
    require(gate.protected_inputs() == context["protected_inputs"], "Protected inputs changed while packaging")
    require(digest(gate.context_path) == scope["aggregate_preparation_sha256"]
            and digest(gate.directory / "summary.json") == scope["aggregate_summary_sha256"],
            "Original aggregate receipt changed while packaging")
    return report

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("manifest", "policy", "out", "inventory", "package-out", "base-report-zip"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--run-attempt", required=True)
    args = parser.parse_args()
    args.slot = None
    try:
        report = package(args)
        print(canonical({"status": report["status"], "archives": report["archives"],
                         "manifest_sha256": report["manifest_sha256"]}).decode())
        return 0
    except Exception as error:
        args.package_out.mkdir(parents=True, exist_ok=True)
        (args.package_out / "pack_failure.json").write_bytes(canonical({"status": "failed", "error": repr(error)}))
        print("Durable packaging blocked; see pack_failure.json", file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
