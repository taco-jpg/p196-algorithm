#!/usr/bin/env python3
"""Exact accepted184 recovery relative to observed accepted171; no proof execution."""
from __future__ import annotations
import argparse
import base64
import copy
import json
from pathlib import Path
import sys
import zipfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "accepted171"))
import export_accepted171 as Previous
from export_accepted171 import (
    ORIGINAL_NAMES, INTAKE_NAMES, require, parse_json, file_pin, archive_inventory,
    read_zip_json, validate_origin, file_table, validate_intake, write_zip, write_json)

OUTPUT_NAMES = ("accepted184_delta.zip", "accepted184_evidence.zip",
                "recovery_map.json", "verified_recovery_receipt.json")
SHARED_HELPER = Path(Previous.__file__)

def relation_plan(prior, current, policy):
    previous = policy["previous"]
    old = {row["path"]: row for row in prior["files"]}
    require(len(old) == len(prior["files"]) == previous["closure_files"] == 921,
            "Prior171 file count differs")
    require(prior["status"] == previous["status"]
            and prior["original_source_commit"] == previous["source_commit"]
            and prior["original_run_id"] == previous["run_id"]
            and prior["closure_modules"] == previous["closure_modules"]
            and prior["closure_files"] == previous["closure_files"]
            and prior["missing_components"] == []
            and prior["proof_processes_started"] == 0
            and prior["active_lean_objects_restored"] is False
            and prior["native_ledger_entries_created_or_modified"] is False,
            "Prior171 recovery provenance differs")
    for name, row in old.items():
        require(row["archive"] in prior["archives"], "Missing inherited archive locator")
        require(current.get(name) == {"sha256": row["sha256"], "bytes": row["bytes"]},
                "Old accepted171 file changed or disappeared: " + name)
    new_modules = policy["new_modules"]
    require(len(new_modules) == len(set(new_modules)) == 14,
            "Expected exactly14 distinct new closure modules")
    new_names = {"lean/" + module.replace(".", "/") + ext
                 for module in new_modules for ext in (".lean", ".olean", ".trace")}
    require(len(new_names) == 42 and not set(old) & new_names
            and set(current) == set(old) | new_names,
            "New closure is not exactly old921 plus14 complete triples")
    require(len(current) == policy["accepted"]["closure_files"] == 963,
            "Original184 closure size differs")
    files = [copy.deepcopy(old[name]) for name in sorted(old)]
    files.extend({"path": name, **current[name], "archive": "delta184", "member": name}
                 for name in sorted(new_names))
    return sorted(files, key=lambda row: row["path"]), sorted(new_names)

def export(policy, policy_path, prior_path, intake, cache, out):
    require(policy["schema"] == 1 and policy["repository"] == "taco-jpg/p196-algorithm",
            "Wrong export policy")
    require(file_pin(prior_path)["sha256"] == policy["previous"]["map_sha256"],
            "Observed accepted171 map SHA256 differs")
    prior = parse_json(prior_path.read_bytes())
    initial_inputs = {"policy": file_pin(policy_path), "prior_map": file_pin(prior_path),
                      "shared_helper": file_pin(SHARED_HELPER)}
    require(initial_inputs["shared_helper"]["sha256"] == policy["shared_helper_sha256"],
            "Validated shared recovery helper changed")
    dep_path, ver_path = cache / "dependencies.zip", cache / "verification.zip"
    dep_inventory = archive_inventory(dep_path, policy["original_artifacts"]["dependencies"])
    ver_inventory = archive_inventory(ver_path, policy["original_artifacts"]["verification"])
    with zipfile.ZipFile(dep_path) as dep, zipfile.ZipFile(ver_path) as ver:
        manifest = read_zip_json(dep, "manifest.json")
        report = read_zip_json(dep, "verification.json")
        binding = read_zip_json(dep, "native_replay_ledger_binding.json")
        registry = read_zip_json(dep, "project.registry.json")
        validate_origin(policy, manifest, report, binding, registry, dep_inventory)
        current, modules = file_table(manifest)
        require(len(modules) == policy["accepted"]["closure_modules"], "Closure module count differs")
        require(all(dep_inventory.get(name) == pin for name, pin in current.items()),
                "Original source/object/trace bytes differ from manifest")
        require({name for name in dep_inventory if name.startswith("lean/P196/")} == set(current),
                "Unlisted P196 bytes in original dependency archive")
        for module, row in modules.items():
            require(report["source_modules_sha256"][module] == row["source_sha256"],
                    "Report source closure differs")
        require(ver_inventory["x07.json"] == dep_inventory["verification.json"],
                "The two original report copies differ")
        snapshots = validate_intake(policy, intake, dep_inventory, ver_inventory, manifest, modules)
        files, delta_names = relation_plan(prior, current, policy)
        out.mkdir(parents=True, exist_ok=True)
        marker = out / ".accepted184-recovery-owner.json"
        owner = {"schema": 1, "source_commit": policy["accepted"]["source_commit"],
                 "scope": "accepted184 exact-byte recovery only"}
        if marker.exists():
            require(parse_json(marker.read_bytes()) == owner, "Export directory has another owner")
        else:
            require(not any(out.iterdir()), "Nonempty unowned export directory")
            write_json(marker, owner)
        delta_pin = write_zip(out / "accepted184_delta.zip",
                              [(name, (dep, name), current[name]) for name in delta_names])
        evidence_entries = [("original/" + name, (dep, name), dep_inventory[name])
                            for name in ORIGINAL_NAMES]
        evidence_entries.append(("original-verification/x07.log", (ver, "x07.log"),
                                 ver_inventory["x07.log"]))
        evidence_entries.extend(("intake/" + name, intake / name, snapshots[name])
                                for name in INTAKE_NAMES)
        evidence_pin = write_zip(out / "accepted184_evidence.zip", evidence_entries)
    archives = {name: copy.deepcopy(pin) for name, pin in prior["archives"].items()
                if name in {row["archive"] for row in prior["files"]}}
    for pin in archives.values():
        if "commit" not in pin:
            pin["commit"] = policy["previous"]["commit"]
    archives["delta184"] = {**delta_pin, "path": policy["destination_prefix"] + "/accepted184_delta.zip"}
    archives["evidence184"] = {**evidence_pin, "path": policy["destination_prefix"] + "/accepted184_evidence.zip"}
    expected = policy["accepted"]
    mapping = {
        "schema": "p196.accepted184.recovery-map.v1",
        "status": "COMPLETE_EXACT_BYTE_RECOVERY_MAP",
        "original_source_commit": expected["source_commit"], "original_run_id": expected["run_id"],
        "toolchain": policy["toolchain"], "selected_modules": expected["selected_modules"],
        "closure_modules": len(modules), "closure_files": len(files),
        "previous_recovery": {**policy["previous"], "unchanged_files": len(prior["files"])},
        "archives": archives, "files": files,
        "original_dependency_archive": policy["original_artifacts"]["dependencies"],
        "original_verification_archive": policy["original_artifacts"]["verification"],
        "original_metadata": [{"output_path": name, "archive": "evidence184",
                              "member": "original/" + name, **dep_inventory[name]}
                             for name in ORIGINAL_NAMES],
        "original_binding": binding,
        "inherited_locator_validation": f"The exact prior map was authenticated. All{len(prior['files'])} inherited source/object/trace digests were independently compared with the authenticated original184 ZIP. Earlier durable archives were not redownloaded.",
        "new_objects_copied_from_original_accepted_artifact_only": True, "new_delta_entries": len(delta_names),
        "missing_components": [], "proof_processes_started": 0,
        "active_lean_objects_restored": False, "native_ledger_entries_created_or_modified": False
    }
    if "numeric_source_normalization" in prior:
        mapping["numeric_source_normalization"] = copy.deepcopy(prior["numeric_source_normalization"])
    write_json(out / "recovery_map.json", mapping)
    require(file_pin(policy_path) == initial_inputs["policy"]
            and file_pin(prior_path) == initial_inputs["prior_map"]
            and file_pin(SHARED_HELPER) == initial_inputs["shared_helper"],
            "An authenticated input changed during export")
    for name, pin in snapshots.items():
        require(file_pin(intake / name) == pin, "Validated intake evidence changed")
    require(file_pin(dep_path) == {k: policy["original_artifacts"]["dependencies"][k]
                                  for k in ("sha256", "bytes")}
            and file_pin(ver_path) == {k: policy["original_artifacts"]["verification"][k]
                                      for k in ("sha256", "bytes")},
            "An original pinned archive changed during export")
    receipt = {
        "schema": 1, "status": "PASS_EXACT_BYTE_RECOVERY_ONLY",
        "original_source_commit": expected["source_commit"], "original_run_id": expected["run_id"],
        "selected_modules": expected["selected_modules"], "closure_modules": len(modules),
        "closure_files_checked": len(files), "old_files_unchanged": len(prior["files"]),
        "new_object_entries": 14, "new_delta_entries": delta_names,
        "new_objects_copied_from_original_accepted_artifact_only": True, "original_metadata_files_checked": len(ORIGINAL_NAMES),
        "original_binding": binding, "input_file_pins": initial_inputs,
        "intake_evidence_pins": snapshots, "script_sha256": file_pin(Path(__file__))["sha256"],
        "map_sha256": file_pin(out / "recovery_map.json")["sha256"],
        "delta_archive": delta_pin, "evidence_archive": evidence_pin,
        "missing_components": [], "proof_processes_started": 0,
        "active_lean_objects_restored": False, "native_ledger_entries_created_or_modified": False,
        "prior_archives_redownloaded_or_replayed": False
    }
    write_json(out / "verified_recovery_receipt.json", receipt)
    inventory = {name: file_pin(out / name) for name in OUTPUT_NAMES}
    write_json(out / "export_inventory.json", inventory)
    return receipt, inventory

def emit_export(out, inventory):
    for name in OUTPUT_NAMES:
        path, pin = out / name, inventory[name]
        require(file_pin(path) == pin, "Export changed before log transport")
        blocks = (pin["bytes"] + 12287) // 12288
        print("P196_RECOVERY_EXPORT_HEADER " + json.dumps({"name": name, **pin, "chunks": blocks}), flush=True)
        with path.open("rb") as source:
            index = 0
            while True:
                block = source.read(12288)
                if not block:
                    break
                print("P196_RECOVERY_EXPORT_CHUNK " + json.dumps(
                    {"name": name, "index": index, "base64": base64.b64encode(block).decode("ascii")},
                    separators=(",", ":")), flush=True)
                index += 1
        require(index == blocks and file_pin(path) == pin, "Export changed during log transport")
        print("P196_RECOVERY_EXPORT_END " + json.dumps({"name": name, **pin, "chunks": blocks}), flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("policy", "prior-map", "intake", "cache", "out"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--emit-base64", action="store_true")
    args = parser.parse_args()
    try:
        policy = parse_json(args.policy.read_bytes())
        receipt, inventory = export(policy, args.policy, args.prior_map,
                                    args.intake, args.cache, args.out)
        print(json.dumps(receipt, sort_keys=True), flush=True)
        if args.emit_base64:
            emit_export(args.out, inventory)
        return 0
    except Exception as error:
        print(json.dumps({"status": "FAILED_NO_RECOVERY_ACCEPTANCE", "error": repr(error),
                          "proof_processes_started": 0,
                          "native_ledger_entries_created_or_modified": False}), file=sys.stderr, flush=True)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
