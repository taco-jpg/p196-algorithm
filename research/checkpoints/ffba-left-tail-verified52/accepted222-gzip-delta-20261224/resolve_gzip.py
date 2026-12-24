#!/usr/bin/env python3
"""Resolve only the five known gzip catalogue gaps in the prior inventory."""
import argparse
import copy
import csv
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import zipfile

PRIOR_ZIP_SHA = "52b7fb6f90d81a1d42db489e794e2e29d7a1695c40ca609917493cad6fad21a6"
PRIOR_ZIP_BYTES = 53628597
PRIOR_REPORT_SHA = "c6323268967125168584771a87e4d2949fb611d9b6a65939e64dd46c46cbf3ac"
PRIOR_SUMMARY_SHA = "93015367f486c3857d3cc2616e7073b32674911c81d93e25219491e904cbacd3"
PRIOR_RESTORE_SHA = "516bf7a38e7443b5c8dbf713161ffdb5147e736f8ded5147dabca4ff0d07cf94"
MANIFEST_SHA = "ecb1858ecb558b66cbd3220f3754167cc1600747ab64c39c6c2f35bef6eb6d77"
FIELDS = ["archive", "archive_sha256", "container", "member", "occurrence",
          "member_id", "entry_type", "bytes", "sha256", "kind", "link_target",
          "imports", "identical_active_files", "verification"]
MAX_GZIP = 32 * 1024 * 1024
MAX_CSV = 256 * 1024 * 1024
MAX_FIELD = 16 * 1024 * 1024
MAX_ROWS = 2000000
CHUNK = 1024 * 1024
HEX = re.compile(r"[0-9a-f]{64}\Z")
CONTROLS = re.compile(rb"[\x00-\x08\x0b\x0c\x0e-\x1f]")
CATALOG_MEMBER = "p196-algorithm/p196-algorithm/docs/catalog/archives.csv.gz"
NESTED_MEMBER = "_temp/ffba-left-forward-input/original.zip"
NESTED_SHA = "1c54a6a348bb3a4a2049698266ba545e6164374e03591eb093f835b64efbb0cf"
NESTED_BYTES = 18731959

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def file_hash(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            h.update(block)
    return h.hexdigest()

def require(condition, message):
    if not condition:
        raise ValueError(message)

def atomic_json(path, value):
    path = Path(path)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.replace(tmp, path)

def exact_member(archive, name, limit):
    infos = [i for i in archive.infolist() if i.filename == name]
    require(len(infos) == 1, "Missing or duplicate selected ZIP member")
    info = infos[0]
    require(not info.is_dir() and not info.flag_bits & 1, "Selected ZIP member is unavailable")
    require(info.file_size <= limit, "Selected ZIP member exceeds bound")
    raw = archive.read(info)
    require(len(raw) == info.file_size, "Selected ZIP member size differs")
    return raw

def pinned_json(archive, basename, wanted):
    matches = []
    for info in archive.infolist():
        if info.filename == basename or info.filename.endswith("/" + basename):
            require(info.file_size <= 16 * 1024 * 1024, "Inventory JSON exceeds bound")
            raw = exact_member(archive, info.filename, 16 * 1024 * 1024)
            if digest(raw) == wanted:
                matches.append((raw, json.loads(raw)))
    require(len(matches) == 1, "Exact prior inventory evidence is missing or ambiguous")
    return matches[0]

def inspect_catalog(raw):
    require(len(raw) <= MAX_GZIP and raw.startswith(b"\x1f\x8b"), "Expected bounded gzip")
    count = 0
    expanded = 0
    h = hashlib.sha256()
    csv.field_size_limit(MAX_FIELD)
    with tempfile.TemporaryFile("w+b") as tmp:
        with gzip.GzipFile(fileobj=io.BytesIO(raw), mode="rb") as stream:
            while True:
                block = stream.read(CHUNK)
                if not block:
                    break
                expanded += len(block)
                require(expanded <= MAX_CSV, "Expanded CSV exceeds bound")
                require(CONTROLS.search(block) is None, "CSV contains binary control bytes")
                h.update(block)
                tmp.write(block)
        tmp.seek(0)
        with io.TextIOWrapper(tmp, encoding="utf-8", errors="strict", newline="") as text:
            reader = csv.reader(text, strict=True)
            require(next(reader, None) == FIELDS, "Catalogue CSV schema differs")
            for values in reader:
                count += 1
                require(count <= MAX_ROWS and len(values) == len(FIELDS), "CSV shape exceeds scope")
                row = dict(zip(FIELDS, values))
                require(HEX.fullmatch(row["archive_sha256"]) is not None, "Bad catalogue archive digest")
                require(row["entry_type"] in {"file", "directory", "symlink", "hardlink", "special"},
                        "Unknown catalogue entry type")
                require(row["kind"] in {"lean-source", "archive-material"}, "Unknown catalogue kind")
                require(row["occurrence"].isdigit() and int(row["occurrence"]) >= 1,
                        "Bad catalogue occurrence")
                require(row["bytes"].isdigit(), "Bad catalogue byte count")
                ident = json.loads(row["member_id"])
                require(isinstance(ident, list) and len(ident) == 2
                        and ident[0] == row["archive"] and type(ident[1]) is int and ident[1] > 0,
                        "Bad catalogue member identity")
                if row["entry_type"] == "file":
                    require(HEX.fullmatch(row["sha256"]) is not None, "Bad catalogue content digest")
                else:
                    require(row["sha256"] == "" and int(row["bytes"]) == 0,
                            "Nonfile catalogue metadata differs")
                require(row["verification"] == "frozen release; outside active lake build",
                        "Unexpected catalogue verification field")
    return {"status": "BOUNDED_UTF8_METADATA_CSV_ONLY", "gzip_sha256": digest(raw),
            "gzip_bytes": len(raw), "csv_sha256": h.hexdigest(), "csv_bytes": expanded,
            "rows": count, "fields": FIELDS, "native_object_payload": False}

CONFIG_SHA = "49ebe103eda8eec524867b73490577a123ebb9e4dd5c39ce69672162780f62ca"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", required=True)
    parser.add_argument("--prior-zip", required=True)
    parser.add_argument("--original-zips", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    config_path = Path(args.config)
    require(file_hash(config_path) == CONFIG_SHA, "Frozen continuation config differs")
    config = json.loads(config_path.read_text(encoding="utf-8"))
    prior_zip = Path(args.prior_zip).resolve()
    originals = Path(args.original_zips).resolve()
    output = Path(args.output).resolve()
    require(output != originals and output not in originals.parents
            and originals not in output.parents, "Output overlaps archive input directory")
    require(prior_zip != output and output not in prior_zip.parents,
            "Output overlaps prior archive")
    output.mkdir(parents=True, exist_ok=False)
    audit = {"schema": "p196-five-gzip-delta-audit/v1", "status": "INCOMPLETE",
             "prior_inventory_sha256": PRIOR_REPORT_SHA,
             "matched_object_count_preserved": 137,
             "missing_exact_object_modules": None, "catalog_checks": [],
             "lean_or_object_entries_rewalked": 0,
             "compiler_or_replay_invoked": False}
    atomic_json(output / "delta_status.json", audit)
    try:
        require(prior_zip.stat().st_size == PRIOR_ZIP_BYTES
                and file_hash(prior_zip) == PRIOR_ZIP_SHA, "Prior inventory ZIP differs")
        with zipfile.ZipFile(prior_zip) as archive:
            report_raw, report = pinned_json(archive, "inventory.json", PRIOR_REPORT_SHA)
            summary_raw, summary = pinned_json(archive, "SUMMARY.json", PRIOR_SUMMARY_SHA)
            restore_raw, restore = pinned_json(archive, "restore_map.json", PRIOR_RESTORE_SHA)
        require(report["manifest_sha256"] == MANIFEST_SHA
                and report["source_count_verified"] == 222
                and report["source_graph_verified"] is True
                and report["errors"] == []
                and report["matched_exact_accepted_object_count"] == 137,
                "Prior report scope differs")
        require(summary["inventory_sha256"] == PRIOR_REPORT_SHA
                and summary["matched_exact_accepted_object_count"] == 137,
                "Prior summary differs")
        require(restore["manifest_sha256"] == MANIFEST_SHA
                and len(restore["modules"]) == 222, "Prior restore map differs")
        artifacts = config["original_artifacts"]
        expected_flags = [{"artifact_id": int(a["id"]), "member": a["selected_member"]}
                          for a in artifacts]
        require(len(artifacts) == 5 and len({a["id"] for a in artifacts}) == 5
                and report["unsupported_container_entries"] == expected_flags,
                "The unresolved set is not precisely the five frozen members")
        require({r["id"] for r in report["artifact_results"]} == {a["id"] for a in artifacts}
                and all(r["inspection_status"] == "PARTIAL_UNSUPPORTED_CONTAINER"
                        and r["unsupported_containers"] == 1
                        for r in report["artifact_results"]), "Prior scans were incomplete elsewhere")
        missing = report["not_found_in_inspected_inputs"]
        require(len(missing) == 85
                and {r["module"] for r in missing}
                == {r["module"] for r in restore["modules"] if r["object_path"] is None},
                "Provisional missing set differs")
        (output / "prior_inventory.json").write_bytes(report_raw)
        (output / "prior_SUMMARY.json").write_bytes(summary_raw)
        (output / "prior_restore_map.json").write_bytes(restore_raw)
        preserved = output / "preserved_exact137_inventory.zip"
        shutil.copyfile(prior_zip, preserved)
        require(file_hash(preserved) == PRIOR_ZIP_SHA, "Preserved prior ZIP differs")
        payloads = output / "catalog_payloads"
        payloads.mkdir()
        cache = {}
        for spec in artifacts:
            artifact_id = int(spec["id"])
            original = originals / (str(artifact_id) + ".zip")
            require(original.stat().st_size == spec["size_in_bytes"]
                    and file_hash(original) == spec["sha256"], "Original ZIP differs")
            expected_member = (NESTED_MEMBER + "!/" + CATALOG_MEMBER
                               if artifact_id == 17779893923 else CATALOG_MEMBER)
            require(spec["selected_member"] == expected_member, "Selected member scope differs")
            with zipfile.ZipFile(original) as archive:
                if artifact_id == 17779893923:
                    nested = exact_member(archive, NESTED_MEMBER, NESTED_BYTES)
                    require(len(nested) == NESTED_BYTES and digest(nested) == NESTED_SHA,
                            "Known nested original ZIP differs")
                    with zipfile.ZipFile(io.BytesIO(nested)) as inner:
                        raw = exact_member(inner, CATALOG_MEMBER, MAX_GZIP)
                else:
                    raw = exact_member(archive, CATALOG_MEMBER, MAX_GZIP)
            raw_sha = digest(raw)
            reused_check = raw_sha in cache
            audit["active_catalog"] = {"artifact_id": artifact_id,
                                       "selected_member": expected_member,
                                       "gzip_sha256": raw_sha}
            atomic_json(output / "delta_status.json", audit)
            if not reused_check:
                (payloads / (raw_sha + ".csv.gz")).write_bytes(raw)
                cache[raw_sha] = inspect_catalog(raw)
            item = {"artifact_id": artifact_id, "selected_member": expected_member,
                    "identical_payload_check_reused": reused_check, **cache[raw_sha]}
            audit["catalog_checks"].append(item)
            atomic_json(output / "delta_status.json", audit)
        require(len(audit["catalog_checks"]) == 5, "Not all five gaps resolved")
        audit.pop("active_catalog", None)
        audit["status"] = "ALL_FIVE_GZIP_GAPS_RESOLVED"
        audit["missing_exact_object_modules"] = missing
        audit["absence_scope"] = "Only the five original pinned artifacts and their inspected contents"
        audit["global_unavailability_asserted"] = False
        atomic_json(output / "delta_status.json", audit)
        completed = copy.deepcopy(report)
        completed["status"] = "COMPLETE_REQUESTED_ARTIFACT_INVENTORY"
        completed["all_requested_artifacts_inspected"] = True
        completed["fully_scanned_artifact_ids"] = sorted(a["id"] for a in artifacts)
        completed["missing_exact_object_modules"] = missing
        completed["unsupported_container_entries"] = []
        completed["resolved_gzip_container_entries"] = audit["catalog_checks"]
        completed["prior_inventory_sha256"] = PRIOR_REPORT_SHA
        completed["completion_config_sha256"] = CONFIG_SHA
        completed["completion_audit_sha256"] = file_hash(output / "delta_status.json")
        completed["object_storage"] = {
            "kind": "PRESERVED_PRIOR_INVENTORY_ZIP",
            "path": "preserved_exact137_inventory.zip",
            "sha256": PRIOR_ZIP_SHA, "bytes": PRIOR_ZIP_BYTES,
            "members": "Use each unchanged original staged_path inside this ZIP",
            "objects_rewalked_in_delta": 0}
        for row in completed["artifact_results"]:
            row["original_inspection_status"] = row["inspection_status"]
            row["inspection_status"] = "EXACT_ZIP_COMPLETE_WITH_GZIP_METADATA_DELTA"
            row["unsupported_containers"] = 0
        atomic_json(output / "completed_inventory.json", completed)
        completed_restore = copy.deepcopy(restore)
        completed_restore["status"] = completed["status"]
        completed_restore["prior_restore_map_sha256"] = PRIOR_RESTORE_SHA
        completed_restore["object_storage"] = completed["object_storage"]
        atomic_json(output / "completed_restore_map.json", completed_restore)
        atomic_json(output / "completion.json", {
            "schema": "p196-exact222-inventory-completion/v1",
            "status": "COMPLETE_REQUESTED_ARTIFACT_INVENTORY",
            "prior_inventory_sha256": PRIOR_REPORT_SHA,
            "completed_inventory_sha256": file_hash(output / "completed_inventory.json"),
            "completed_restore_map_sha256": file_hash(output / "completed_restore_map.json"),
            "delta_audit_sha256": file_hash(output / "delta_status.json"),
            "source_manifest_sha256": MANIFEST_SHA,
            "matched_exact_pairs": 137, "absent_within_scoped_inputs": 85,
            "global_unavailability_asserted": False,
            "compiler_or_replay_invoked": False})
        print((output / "completion.json").read_text(encoding="utf-8"), end="")
    except Exception as exc:
        audit["status"] = "FAILED_OR_PARTIAL_DO_NOT_DECLARE_ABSENCE"
        audit["missing_exact_object_modules"] = None
        audit["error_class"] = type(exc).__name__
        if isinstance(exc, ValueError):
            audit["error"] = str(exc)[:240]
        atomic_json(output / "delta_status.json", audit)
        raise

if __name__ == "__main__":
    main()
