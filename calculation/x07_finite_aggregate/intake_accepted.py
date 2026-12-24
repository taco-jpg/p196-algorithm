#!/usr/bin/env python3
"""Read-only intake of an explicitly pinned original accepted gate; no Lean or ledger edits."""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import sys
import zipfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "durability"))
from download import GitHub
from intake import validate_artifact_metadata
from bundle import canonical, parse_json, require, sha_bytes, sha_file, zip_members

REPOSITORY = "taco-jpg/p196-algorithm"
def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical(value))

def download_known(api, kind, pin, cache, source_commit, run_id):
    row = api.json(f"/actions/artifacts/{pin['id']}")
    validate_artifact_metadata(row, {**pin, "run_id": run_id, "source_commit": source_commit})
    destination = cache / (kind + ".zip")
    if destination.exists() and (sha_file(destination) != pin["zip_sha256"]
                                 or destination.stat().st_size != row["size_in_bytes"]):
        destination.unlink()  # Only this script's named, invalid download cache.
    if not destination.exists():
        api.download(pin["id"], destination)
    require(sha_file(destination) == pin["zip_sha256"]
            and destination.stat().st_size == row["size_in_bytes"], "Original artifact ZIP mismatch")
    return destination, row

def copy_original(archive, member, destination, expected):
    destination.parent.mkdir(parents=True, exist_ok=True)
    with archive.open(member) as source, destination.open("wb") as output:
        shutil.copyfileobj(source, output, 1024 * 1024)
    require(sha_file(destination) == expected, "Original evidence copy changed")

def validate_pins(pins):
    require(pins.get("schema") == 1 and pins.get("repository") == REPOSITORY, "Wrong intake pin schema/repository")
    require(re.fullmatch(r"[0-9a-f]{40}", pins.get("source_commit") or "") is not None,
            "Missing exact accepted source commit")
    for key in ("run_id", "run_attempt"):
        require(str(pins.get(key, "")).isdigit() and int(pins[key]) > 0, "Missing exact " + key)
    require(re.fullmatch(r"[0-9a-f]{64}", pins.get("report_sha256") or "") is not None,
            "Missing original report SHA256")
    count = pins.get("expected_selected_modules")
    require(type(count) is int and count > 0, "Missing exact selected-module count")
    artifacts = pins.get("artifacts", {})
    require(set(artifacts) == {"dependencies", "verification"}, "Exactly two known artifact pins are required")
    for kind, pin in artifacts.items():
        require(type(pin.get("id")) is int and pin["id"] > 0, "Missing exact " + kind + " artifact ID")
        require(re.fullmatch(r"[0-9a-f]{64}", pin.get("zip_sha256") or "") is not None,
                "Missing exact " + kind + " ZIP SHA256")
    return pins

def run(out, cache, pins):
    pins = validate_pins(pins)
    SOURCE = pins["source_commit"]
    RUN, ATTEMPT = str(pins["run_id"]), str(pins["run_attempt"])
    REPORT_SHA256 = pins["report_sha256"]
    ARTIFACTS = pins["artifacts"]
    SELECTED = pins["expected_selected_modules"]
    out.mkdir(parents=True, exist_ok=True)
    cache.mkdir(parents=True, exist_ok=True)
    receipt = {"schema": 1, "status": "incomplete", "source_commit": SOURCE,
               "run_id": RUN, "run_attempt": ATTEMPT, "started_at_utc": datetime.now(timezone.utc).isoformat(),
               "lean_invocations": 0, "new_ledger_entries": 0,
               "scope": "Original pinned accepted-gate artifact integrity and exact-byte recovery only"}
    try:
        api = GitHub(REPOSITORY, os.environ.get("GITHUB_TOKEN", ""))
        run_metadata = api.json(f"/actions/runs/{RUN}")
        require(run_metadata.get("head_sha") == SOURCE
                and str(run_metadata.get("id")) == RUN
                and str(run_metadata.get("run_attempt")) == ATTEMPT
                and run_metadata.get("status") == "completed"
                and run_metadata.get("conclusion") == "success", "Wrong or unsuccessful pinned accepted run")
        write_json(out / "run_metadata.json", run_metadata)
        archives, metadata = {}, {}
        for kind, pin in ARTIFACTS.items():
            archives[kind], metadata[kind] = download_known(api, kind, pin, cache, SOURCE, RUN)
        write_json(out / "artifact_metadata.json", metadata)
        # Streams every original archive member; keeps only file metadata in RAM.
        members = zip_members(archives["dependencies"])
        verification_members = zip_members(archives["verification"])
        with zipfile.ZipFile(archives["dependencies"]) as archive:
            manifest_bytes = archive.read("manifest.json")
            report_bytes = archive.read("verification.json")
            binding_bytes = archive.read("native_replay_ledger_binding.json")
            manifest, report, binding = (parse_json(data) for data in
                                         (manifest_bytes, report_bytes, binding_bytes))
            require(sha_bytes(report_bytes) == REPORT_SHA256 == manifest.get("report_sha256"),
                    "Original report differs from the pinned accepted-gate hash")
            for key, expected in (("source_commit", SOURCE), ("run_id", RUN), ("run_attempt", ATTEMPT)):
                require(str(manifest.get(key)) == expected, "Original manifest origin differs")
            require(manifest.get("gate_status") == "passed"
                    and manifest.get("report_matches_checkout") is True
                    and manifest.get("report_matches_toolchain") is True
                    and manifest.get("source_closure_complete") is True
                    and manifest.get("object_closure_complete") is True
                    and not manifest.get("missing_objects") and not manifest.get("missing_sources"),
                    "Original manifest is incomplete")
            require(report.get("status") == "passed" and report.get("source_commit") == SOURCE
                    and report.get("toolchain") == manifest.get("toolchain") == "leanprover/lean4:v4.19.0",
                    "Original report/toolchain provenance differs")
            for phase in ("rules", "build", "kernel_replay", "axioms"):
                require(report.get("phases", {}).get(phase, {}).get("status") == "passed",
                        "Original verification has an incomplete phase")
            modules = manifest["modules"]
            by_module = {row["module"]: row for row in modules}
            require(len(by_module) == len(modules) == manifest["module_count"], "Duplicate manifest module")
            declared, checked = set(), []
            for row in modules:
                module = row["module"]
                prefix = "lean/" + module.replace(".", "/")
                file_rows = {entry["path"]: entry for entry in row["files"]}
                require(len(file_rows) == len(row["files"])
                        and {prefix + ".lean", prefix + ".olean"}.issubset(file_rows)
                        and set(file_rows).issubset({prefix + ".lean", prefix + ".olean", prefix + ".trace"}),
                        "Invalid module source/object export")
                for name, pin in file_rows.items():
                    require(name not in declared, "Repeated manifest file")
                    declared.add(name)
                    require(members.get(name) == {"sha256": pin["sha256"], "bytes": pin["bytes"]},
                            "Original manifest file bytes differ: " + name)
                require(file_rows[prefix + ".lean"]["sha256"] == row["source_sha256"]
                        == report["source_modules_sha256"][module]
                        and file_rows[prefix + ".olean"]["sha256"] == row["olean_sha256"],
                        "Module source/object identity differs")
                require(all(name in by_module for name in row["imports"] if name.startswith("P196.")),
                        "Original P196 import closure is incomplete")
                checked.append({"module": module, "source_sha256": row["source_sha256"],
                                "olean_sha256": row["olean_sha256"], "files_checked": len(file_rows)})
            require(members.get("lean/lean-toolchain", {}).get("sha256") == manifest["toolchain_file_sha256"],
                    "Original toolchain file differs")
            require(members.get("project.registry.json", {}).get("sha256") == manifest["registry_file_sha256"],
                    "Original registry differs")
            ledger_hash = members["kernel-replay-ok.json"]["sha256"]
            require(binding.get("status") == "EXACT_OFFICIAL_LEDGER_COPY"
                    and binding.get("entries_created_or_modified") is False
                    and binding.get("source_commit") == SOURCE
                    and str(binding.get("run_id")) == RUN
                    and binding.get("accepted_selected_modules") == SELECTED
                    and binding.get("ledger_sha256") == ledger_hash
                    and binding.get("report_sha256") == REPORT_SHA256,
                    "Original native ledger binding differs")
            for name in ("manifest.json", "verification.json", "kernel-replay-ok.json",
                         "native_replay_ledger_binding.json", "project.registry.json", "lean/lean-toolchain"):
                copy_original(archive, name, out / "original" / name, members[name]["sha256"])
        require(verification_members.get("x07.json", {}).get("sha256") == REPORT_SHA256,
                "Independent verification ZIP report differs from dependency ZIP report")
        with zipfile.ZipFile(archives["verification"]) as archive:
            for name in ("x07.json", "x07.log"):
                require(name in verification_members, "Missing original verification member")
                copy_original(archive, name, out / "original-verification" / name,
                              verification_members[name]["sha256"])
        for kind, pin in ARTIFACTS.items():
            require(sha_file(archives[kind]) == pin["zip_sha256"], "Original ZIP changed during intake")
        write_json(out / "all_original_archive_members.json",
                   {"dependencies": members, "verification": verification_members})
        write_json(out / "manifest_file_checks.json", checked)
        pins = {
            "source_commit": SOURCE, "run_id": RUN, "run_attempt": ATTEMPT,
            "dependency_artifact_id": ARTIFACTS["dependencies"]["id"],
            "dependency_zip_sha256": ARTIFACTS["dependencies"]["zip_sha256"],
            "verification_artifact_id": ARTIFACTS["verification"]["id"],
            "verification_zip_sha256": ARTIFACTS["verification"]["zip_sha256"],
            "manifest_sha256": members["manifest.json"]["sha256"],
            "report_sha256": REPORT_SHA256, "native_ledger_sha256": ledger_hash,
            "native_binding_sha256": members["native_replay_ledger_binding.json"]["sha256"],
            "native_binding": binding, "selected_modules_from_original_binding": SELECTED,
            "closure_modules": len(modules), "manifest_files_checked": len(declared),
            "registry_sha256": manifest["registry_file_sha256"],
            "toolchain": manifest["toolchain"],
        }
        write_json(out / "original_pins.json", pins)
        receipt.update(status="passed", original_pins=pins,
                       original_archive_member_count=len(members) + len(verification_members),
                       native_ledger_parsed_or_modified=False,
                       unlisted_dependency_members=sorted(set(members) - declared),
                       kernel_replay_original_scalar_fields={
                           key: value for key, value in report["phases"]["kernel_replay"].items()
                           if value is None or isinstance(value, (str, int, float, bool))})
        print(json.dumps(pins, sort_keys=True), flush=True)
    except Exception as error:
        receipt["status"] = "failed"
        receipt["error"] = repr(error)
        print(json.dumps({"status": "failed", "error": repr(error)}), file=sys.stderr, flush=True)
    receipt["completed_at_utc"] = datetime.now(timezone.utc).isoformat()
    receipt["reader_sha256"] = sha_file(Path(__file__))
    write_json(out / "receipt.json", receipt)
    return 0 if receipt["status"] == "passed" else 1

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--pins", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    try:
        pins = validate_pins(parse_json(args.pins.read_bytes()))
        shutil.copyfile(args.pins, args.out / "original_input_pins.json")
        return run(args.out, args.cache, pins)
    except Exception as error:
        write_json(args.out / "receipt.json", {"status": "blocked", "error": repr(error),
            "reader_sha256": sha_file(Path(__file__)), "lean_invocations": 0, "new_ledger_entries": 0})
        print(json.dumps({"status": "blocked", "error": repr(error)}), file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
