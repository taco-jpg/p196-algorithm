#!/usr/bin/env python3
"""Export the exact accepted171 recovery delta. No Lean, shell, Git writes, or ledger edits."""
from __future__ import annotations
import argparse
import base64
import copy
import hashlib
import json
from pathlib import Path, PurePosixPath
import stat
import sys
import zipfile

CHUNK = 1024 * 1024
ORIGINAL_NAMES = (
    "manifest.json", "verification.json", "kernel-replay-ok.json",
    "native_replay_ledger_binding.json", "project.registry.json", "lean/lean-toolchain")
INTAKE_NAMES = (
    "receipt.json", "original_pins.json", "original_input_pins.json",
    "run_metadata.json", "artifact_metadata.json", "manifest_file_checks.json",
    "all_original_archive_members.json")
OUTPUT_NAMES = (
    "accepted171_delta.zip", "accepted171_evidence.zip",
    "recovery_map.json", "verified_recovery_receipt.json")

def require(condition, message):
    if not condition:
        raise ValueError(message)

def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result

def parse_json(data):
    return json.loads(data, object_pairs_hook=no_duplicate_keys)

def canonical(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def digest(source):
    h, count = hashlib.sha256(), 0
    while True:
        block = source.read(CHUNK)
        if not block:
            return {"sha256": h.hexdigest(), "bytes": count}
        h.update(block)
        count += len(block)

def file_pin(path):
    with Path(path).open("rb") as source:
        return digest(source)

def validate_name(name, directory=False):
    require(isinstance(name, str) and name and "\\" not in name,
            "Invalid archive member name")
    target = name[:-1] if directory and name.endswith("/") else name
    parts = target.split("/")
    require(not target.startswith("/") and all(p not in ("", ".", "..") for p in parts),
            "Unsafe archive member name: " + name)
    require(str(PurePosixPath(target)) == target, "Noncanonical archive path")

def archive_inventory(path, pin):
    require(file_pin(path) == {"sha256": pin["sha256"], "bytes": pin["bytes"]},
            "Archive SHA256/size mismatch: " + str(path))
    result, names = {}, set()
    with zipfile.ZipFile(path) as archive:
        for info in archive.infolist():
            require(info.filename not in names, "Duplicate ZIP member: " + info.filename)
            names.add(info.filename)
            validate_name(info.filename, info.is_dir())
            require(not stat.S_ISLNK(info.external_attr >> 16), "ZIP symlink is forbidden")
            if info.is_dir():
                continue
            with archive.open(info) as source:
                value = digest(source)
            require(value["bytes"] == info.file_size, "ZIP member size differs")
            result[info.filename] = value
    return result

def read_zip_json(archive, name):
    return parse_json(archive.read(name))

def file_table(manifest):
    result, modules = {}, {}
    for row in manifest["modules"]:
        module = row["module"]
        require(module not in modules, "Duplicate module")
        modules[module] = row
        prefix = "lean/" + module.replace(".", "/")
        require({f["path"] for f in row["files"]} ==
                {prefix + ext for ext in (".lean", ".olean", ".trace")}
                and len(row["files"]) == 3, "Incomplete source/object/trace triple")
        for entry in row["files"]:
            name = entry["path"]
            validate_name(name)
            require(name not in result, "Duplicate manifest file")
            require(type(entry["bytes"]) is int and entry["bytes"] >= 0,
                    "Invalid manifest byte count")
            result[name] = {"sha256": entry["sha256"], "bytes": entry["bytes"]}
        require(result[prefix + ".lean"]["sha256"] == row["source_sha256"]
                and result[prefix + ".olean"]["sha256"] == row["olean_sha256"],
                "Manifest module identity differs")
    require(len(modules) == manifest["module_count"], "Manifest module count differs")
    require(all(dep in modules for row in modules.values() for dep in row["imports"]
                if dep.startswith("P196.")), "Incomplete P196 import closure")
    return result, modules

def validate_origin(policy, manifest, report, binding, registry, inventory):
    expected = policy["accepted"]
    for name, sha256 in expected["original_sha256"].items():
        require(inventory.get(name, {}).get("sha256") == sha256,
                "Original pinned metadata differs: " + name)
    require(manifest["source_commit"] == expected["source_commit"]
            and manifest["github_sha"] == expected["source_commit"]
            and str(manifest["run_id"]) == str(expected["run_id"])
            and str(manifest["run_attempt"]) == str(expected["run_attempt"]),
            "Original manifest origin differs")
    require(manifest["gate_status"] == "passed"
            and manifest["report_matches_checkout"] is True
            and manifest["report_matches_toolchain"] is True
            and manifest["source_closure_complete"] is True
            and manifest["object_closure_complete"] is True
            and not manifest["missing_objects"] and not manifest["missing_sources"],
            "Original closure is not fully accepted")
    require(manifest["toolchain"] == report["toolchain"] == policy["toolchain"]
            and manifest["report_sha256"] == expected["original_sha256"]["verification.json"],
            "Original toolchain/report differs")
    require(report["status"] == "passed"
            and report["source_commit"] == expected["source_commit"],
            "Original report origin/status differs")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][phase]["status"] == "passed", "Incomplete original phase")
    require(binding["status"] == "EXACT_OFFICIAL_LEDGER_COPY"
            and binding["entries_created_or_modified"] is False
            and binding["source_commit"] == expected["source_commit"]
            and str(binding["run_id"]) == str(expected["run_id"])
            and binding["accepted_selected_modules"] == expected["selected_modules"]
            and binding["ledger_sha256"] == inventory["kernel-replay-ok.json"]["sha256"]
            and binding["report_sha256"] == inventory["verification.json"]["sha256"],
            "Original native ledger binding differs")
    require(inventory["project.registry.json"]["sha256"] == manifest["registry_file_sha256"]
            and inventory["lean/lean-toolchain"]["sha256"] == manifest["toolchain_file_sha256"],
            "Registry/toolchain bytes differ")
    require(len(registry["X07AdaptiveZeros"]["modules"]) == expected["selected_modules"]
            and len(set(registry["X07AdaptiveZeros"]["modules"])) == expected["selected_modules"],
            "Original selected registry scope differs")

def relation_plan(prior, current, guarded, policy):
    old = {f["path"]: f for f in prior["files"]}
    previous = policy["previous"]
    require(len(old) == len(prior["files"]) == previous["closure_files"],
            "Prior map file count differs")
    require(prior["status"] == previous["status"]
            and prior["original_source_commit"] == previous["source_commit"]
            and prior["original_run_id"] == previous["run_id"]
            and prior["closure_modules"] == previous["closure_modules"]
            and prior["closure_files"] == previous["closure_files"]
            and prior["missing_components"] == []
            and prior["proof_processes_started"] == 0
            and prior["active_lean_objects_restored"] is False
            and prior["native_ledger_entries_created_or_modified"] is False,
            "Prior recovery provenance differs")
    for name, row in old.items():
        require(row["archive"] in prior["archives"], "Missing inherited archive locator")
        require(current.get(name) == {"sha256": row["sha256"], "bytes": row["bytes"]},
                "Old accepted file changed or disappeared: " + name)
    new_names = {f"lean/{m.replace('.', '/')}{ext}"
                 for m in policy["new_modules"] for ext in (".lean", ".olean", ".trace")}
    require(set(current) == set(old) | new_names and not set(old) & new_names,
            "The new closure is not exactly the old closure plus two complete triples")
    require(len(current) == policy["accepted"]["closure_files"],
            "New closure file count differs")
    objects = {name for name in new_names if name.endswith(".olean")}
    require(set(guarded) == objects | {"manifest.json"}, "Guarded archive inventory differs")
    result = [copy.deepcopy(old[name]) for name in sorted(old)]
    delta = []
    for name in sorted(new_names):
        pin = current[name]
        if name.endswith(".olean"):
            require(guarded[name] == pin, "Guarded object does not match original171: " + name)
            archive = "guarded171"
        else:
            archive = "delta171"
            delta.append(name)
        result.append({"path": name, **pin, "archive": archive, "member": name})
    require(len(objects) == 2 and len(delta) == 4, "Unexpected minimal delta size")
    return sorted(result, key=lambda row: row["path"]), delta

def write_zip(path, entries):
    """Entries are (output member, input file or (ZipFile, member), expected digest)."""
    temporary = path.with_suffix(path.suffix + ".tmp")
    names = set()
    with zipfile.ZipFile(temporary, "w", compression=zipfile.ZIP_DEFLATED,
                         compresslevel=9) as target:
        for name, locator, expected in sorted(entries, key=lambda row: row[0]):
            validate_name(name)
            require(name not in names, "Duplicate output archive entry")
            names.add(name)
            info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            source = locator[0].open(locator[1]) if isinstance(locator, tuple) else Path(locator).open("rb")
            h, size = hashlib.sha256(), 0
            with source, target.open(info, "w") as output:
                while True:
                    block = source.read(CHUNK)
                    if not block:
                        break
                    h.update(block)
                    size += len(block)
                    output.write(block)
            require({"sha256": h.hexdigest(), "bytes": size} == expected,
                    "Validated evidence changed while packaging: " + name)
    temporary.replace(path)
    pin = file_pin(path)
    require(archive_inventory(path, pin) == {name: expected for name, _, expected in entries},
            "Archive readback differs")
    return pin

def write_json(path, value):
    data = canonical(value)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_bytes(data)
    temporary.replace(path)

def validate_intake(policy, intake, dep_inventory, ver_inventory, manifest, modules):
    snapshots = {}
    for name in INTAKE_NAMES:
        path = intake / name
        snapshots[name] = file_pin(path)
    data = {name: parse_json((intake / name).read_bytes()) for name in INTAKE_NAMES}
    receipt, pins = data["receipt.json"], data["original_pins.json"]
    expected = policy["accepted"]
    require(receipt["status"] == "passed"
            and receipt["lean_invocations"] == 0 and receipt["new_ledger_entries"] == 0
            and receipt["reader_sha256"] == policy["intake_reader_sha256"]
            and receipt["native_ledger_parsed_or_modified"] is False
            and receipt["original_pins"] == pins,
            "The unchanged read-only intake did not pass")
    require(pins["source_commit"] == expected["source_commit"]
            and str(pins["run_id"]) == str(expected["run_id"])
            and str(pins["run_attempt"]) == str(expected["run_attempt"])
            and pins["selected_modules_from_original_binding"] == expected["selected_modules"]
            and pins["closure_modules"] == expected["closure_modules"]
            and pins["manifest_files_checked"] == expected["closure_files"]
            and pins["toolchain"] == policy["toolchain"],
            "Intake scope differs")
    for key, member in (("manifest_sha256", "manifest.json"),
                        ("report_sha256", "verification.json"),
                        ("native_ledger_sha256", "kernel-replay-ok.json"),
                        ("native_binding_sha256", "native_replay_ledger_binding.json"),
                        ("registry_sha256", "project.registry.json")):
        require(pins[key] == dep_inventory[member]["sha256"], "Intake metadata digest differs")
    input_pins = data["original_input_pins.json"]
    require(input_pins == policy["intake_input_pins"], "Intake used different original artifact pins")
    run = data["run_metadata.json"]
    require(run["head_sha"] == expected["source_commit"]
            and str(run["id"]) == str(expected["run_id"])
            and str(run["run_attempt"]) == str(expected["run_attempt"])
            and run["status"] == "completed" and run["conclusion"] == "success",
            "Intake recorded a different or unsuccessful run")
    require(data["all_original_archive_members.json"] ==
            {"dependencies": dep_inventory, "verification": ver_inventory},
            "Intake archive inventory differs")
    checked = {row["module"]: row for row in data["manifest_file_checks.json"]}
    require(len(checked) == len(data["manifest_file_checks.json"]) == len(modules),
            "Intake module checks are incomplete")
    for module, row in modules.items():
        require(checked[module] == {"module": module, "source_sha256": row["source_sha256"],
                "olean_sha256": row["olean_sha256"], "files_checked": 3},
                "Intake module check differs")
    for name in ORIGINAL_NAMES:
        require(file_pin(intake / "original" / name) == dep_inventory[name],
                "Original intake copy differs: " + name)
    for name in ("x07.json", "x07.log"):
        require(file_pin(intake / "original-verification" / name) == ver_inventory[name],
                "Original verification intake copy differs")
    for kind, pin in policy["original_artifacts"].items():
        metadata = data["artifact_metadata.json"][kind]
        require(metadata["id"] == pin["artifact_id"]
                and metadata["size_in_bytes"] == pin["bytes"]
                and str(metadata["workflow_run"]["id"]) == str(expected["run_id"])
                and metadata["workflow_run"]["head_sha"] == expected["source_commit"],
                "Recorded artifact metadata differs")
    return snapshots

def export(policy, policy_path, prior_path, guarded_path, intake, cache, out):
    require(policy["schema"] == 1 and policy["repository"] == "taco-jpg/p196-algorithm",
            "Wrong export policy")
    require(file_pin(prior_path)["sha256"] == policy["previous"]["map_sha256"],
            "Prior accepted169 map SHA256 differs")
    prior = parse_json(prior_path.read_bytes())
    initial_inputs = {"policy": file_pin(policy_path), "prior_map": file_pin(prior_path),
                      "guarded": file_pin(guarded_path)}
    dep_path, ver_path = cache / "dependencies.zip", cache / "verification.zip"
    dep_inventory = archive_inventory(dep_path, policy["original_artifacts"]["dependencies"])
    ver_inventory = archive_inventory(ver_path, policy["original_artifacts"]["verification"])
    guarded_inventory = archive_inventory(guarded_path, policy["guarded_archive"])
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
        files, delta_names = relation_plan(prior, current, guarded_inventory, policy)
        out.mkdir(parents=True, exist_ok=True)
        marker = out / ".accepted171-recovery-owner.json"
        owner = {"schema": 1, "source_commit": policy["accepted"]["source_commit"],
                 "scope": "accepted171 exact-byte recovery only"}
        if marker.exists():
            require(parse_json(marker.read_bytes()) == owner, "Export directory has another owner")
        else:
            require(not any(out.iterdir()), "Nonempty unowned export directory")
            write_json(marker, owner)
        delta_pin = write_zip(out / "accepted171_delta.zip",
                              [(name, (dep, name), current[name]) for name in delta_names])
        evidence_entries = [("original/" + name, (dep, name), dep_inventory[name])
                            for name in ORIGINAL_NAMES]
        evidence_entries.append(("original-verification/x07.log", (ver, "x07.log"),
                                 ver_inventory["x07.log"]))
        evidence_entries.extend(("intake/" + name, intake / name, snapshots[name])
                                for name in INTAKE_NAMES)
        evidence_pin = write_zip(out / "accepted171_evidence.zip", evidence_entries)
    archives = {name: copy.deepcopy(pin) for name, pin in prior["archives"].items()
                if name in {row["archive"] for row in prior["files"]}}
    for pin in archives.values():
        if "commit" not in pin:
            pin["commit"] = policy["previous"]["commit"]
    archives["guarded171"] = {k: v for k, v in policy["guarded_archive"].items()
                             if k != "members"}
    archives["delta171"] = {**delta_pin, "path": policy["destination_prefix"] + "/accepted171_delta.zip"}
    archives["evidence171"] = {**evidence_pin, "path": policy["destination_prefix"] + "/accepted171_evidence.zip"}
    expected = policy["accepted"]
    mapping = {
        "schema": "p196.accepted171.recovery-map.v1",
        "status": "COMPLETE_EXACT_BYTE_RECOVERY_MAP",
        "original_source_commit": expected["source_commit"], "original_run_id": expected["run_id"],
        "toolchain": policy["toolchain"], "selected_modules": expected["selected_modules"],
        "closure_modules": len(modules), "closure_files": len(files),
        "previous_recovery": {**policy["previous"], "unchanged_files": len(prior["files"])},
        "archives": archives, "files": files,
        "original_dependency_archive": policy["original_artifacts"]["dependencies"],
        "original_verification_archive": policy["original_artifacts"]["verification"],
        "original_metadata": [{"output_path": name, "archive": "evidence171",
                              "member": "original/" + name, **dep_inventory[name]}
                             for name in ORIGINAL_NAMES],
        "original_binding": binding,
        "inherited_locator_validation": f"The exact prior map was authenticated. All{len(prior['files'])} inherited source/object/trace digests were independently compared with the authenticated original171 ZIP. Earlier durable archives were not redownloaded.",
        "new_object_bytes_duplicated": 0, "new_source_trace_entries": len(delta_names),
        "missing_components": [], "proof_processes_started": 0,
        "active_lean_objects_restored": False, "native_ledger_entries_created_or_modified": False
    }
    if "numeric_source_normalization" in prior:
        mapping["numeric_source_normalization"] = copy.deepcopy(prior["numeric_source_normalization"])
    write_json(out / "recovery_map.json", mapping)
    require(file_pin(policy_path) == initial_inputs["policy"]
            and file_pin(prior_path) == initial_inputs["prior_map"]
            and file_pin(guarded_path) == initial_inputs["guarded"],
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
        "matching_guarded_objects_reused": 2, "new_delta_entries": delta_names,
        "new_object_bytes_duplicated": 0, "original_metadata_files_checked": len(ORIGINAL_NAMES),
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
    for name in ("policy", "prior-map", "guarded-zip", "intake", "cache", "out"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--emit-base64", action="store_true")
    args = parser.parse_args()
    try:
        policy = parse_json(args.policy.read_bytes())
        receipt, inventory = export(policy, args.policy, args.prior_map, args.guarded_zip,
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
