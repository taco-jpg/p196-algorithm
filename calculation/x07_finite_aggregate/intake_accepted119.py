#!/usr/bin/env python3
"""Read-only intake of two fixed original accepted119 artifacts; no Lean or ledger edits."""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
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
SOURCE = "fadae8ae14b2a578e51b5959ca1c2069882d08fb"
RUN = "51581456110"
REPORT_SHA256 = "d1e5296d77eb3de99e5a50c71507016e58eaea07f8d7aa79142e8902f8b47a5b"
ARTIFACTS = {
    "dependencies": {"id": 17767216069, "zip_sha256": "c48f6947743fadf294a13a251f65ddaac5e7c6c4a854fd1043c9eec5dfe8bafa"},
    "verification": {"id": 17767280994, "zip_sha256": "69cd243b9dab18c04bd7a42c1eb8bf17bc568dba031ddc867153df5862d287c8"},
}

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical(value))

def download_known(api, kind, pin, cache):
    row = api.json(f"/actions/artifacts/{pin['id']}")
    validate_artifact_metadata(row, {**pin, "run_id": RUN, "source_commit": SOURCE})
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

def run(out, cache):
    out.mkdir(parents=True, exist_ok=True)
    cache.mkdir(parents=True, exist_ok=True)
    receipt = {"schema": 1, "status": "incomplete", "source_commit": SOURCE,
               "run_id": RUN, "run_attempt": "1", "started_at_utc": datetime.now(timezone.utc).isoformat(),
               "lean_invocations": 0, "new_ledger_entries": 0,
               "scope": "Original accepted119 artifact integrity and exact-byte recovery only"}
    try:
        api = GitHub(REPOSITORY, os.environ.get("GITHUB_TOKEN", ""))
        run_metadata = api.json(f"/actions/runs/{RUN}")
        require(run_metadata.get("head_sha") == SOURCE
                and str(run_metadata.get("id")) == RUN
                and str(run_metadata.get("run_attempt")) == "1"
                and run_metadata.get("status") == "completed"
                and run_metadata.get("conclusion") == "success", "Wrong or unsuccessful accepted119 run")
        write_json(out / "run_metadata.json", run_metadata)
        archives, metadata = {}, {}
        for kind, pin in ARTIFACTS.items():
            archives[kind], metadata[kind] = download_known(api, kind, pin, cache)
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
                    "Original report differs from the reported accepted119 hash")
            for key, expected in (("source_commit", SOURCE), ("run_id", RUN), ("run_attempt", "1")):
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
                    and binding.get("accepted_selected_modules") == 119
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
            "source_commit": SOURCE, "run_id": RUN, "run_attempt": "1",
            "dependency_artifact_id": ARTIFACTS["dependencies"]["id"],
            "dependency_zip_sha256": ARTIFACTS["dependencies"]["zip_sha256"],
            "verification_artifact_id": ARTIFACTS["verification"]["id"],
            "verification_zip_sha256": ARTIFACTS["verification"]["zip_sha256"],
            "manifest_sha256": members["manifest.json"]["sha256"],
            "report_sha256": REPORT_SHA256, "native_ledger_sha256": ledger_hash,
            "native_binding_sha256": members["native_replay_ledger_binding.json"]["sha256"],
            "native_binding": binding, "selected_modules_from_original_binding": 119,
            "closure_modules": len(modules), "manifest_files_checked": len(declared),
            "registry_sha256": manifest["registry_file_sha256"],
            "toolchain": manifest["toolchain"],
        }
        write_json(out / "original119_pins.json", pins)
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
    args = parser.parse_args()
    return run(args.out, args.cache)

if __name__ == "__main__":
    raise SystemExit(main())
