#!/usr/bin/env python3
"""Inspect one pinned original failed artifact as data; never execute or install it."""
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import zipfile

def require(ok, message):
    if not ok:
        raise ValueError(message)

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON object key")
        result[key] = value
    return result

def parse_json(data):
    def invalid_constant(value):
        raise ValueError("Non-finite JSON constant: " + value)
    return json.loads(data, object_pairs_hook=unique_object,
                      parse_constant=invalid_constant)

def record(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}

def check_record(data, pin, label):
    require(record(data) == {"bytes": pin["bytes"], "sha256": pin["sha256"]},
            "Original byte identity differs: " + label)

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def safe_member_name(name):
    require(isinstance(name, str) and 0 < len(name) <= 2048, "Invalid member name")
    require("\\" not in name and ":" not in name and "\0" not in name,
            "Noncanonical member name")
    require(not name.startswith("/"), "Absolute member name")
    parts = name.rstrip("/").split("/")
    require(all(part not in ("", ".", "..") for part in parts), "Unsafe member path")
    require(PurePosixPath(name.rstrip("/")).as_posix() == name.rstrip("/"),
            "Noncanonical member path")
    return name

def product_paths(module):
    stem = module.replace(".", "/")
    lib = "lean/.lake/build/lib/lean/" + stem
    ir = "lean/.lake/build/ir/" + stem
    return [ir + ".c", ir + ".c.hash", lib + ".ilean", lib + ".ilean.hash",
            lib + ".olean", lib + ".olean.hash", lib + ".trace"]

def all_strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, list):
        for item in value:
            yield from all_strings(item)
    elif isinstance(value, dict):
        for item in value.values():
            yield from all_strings(item)

def inspect_ilean(data, target, source_text):
    try:
        value = parse_json(data)
    except (ValueError, UnicodeError) as error:
        return {"parse_status": "UNPARSED_ORIGINAL_BYTES_PRESERVED",
                "error": str(error), "compiled_proof_claim": False}
    if not isinstance(value, dict):
        return {"parse_status": "UNEXPECTED_JSON_SHAPE", "compiled_proof_claim": False}
    result = {
        "parse_status": "JSON_PARSED", "top_level_keys": sorted(value),
        "version": value.get("version"), "module": value.get("module"),
        "reference_metadata_only": True, "compiled_proof_claim": False,
        "diagnostic_payload_in_schema": False,
        "module_matches_expected": value.get("module") == target["module"],
    }
    if value.get("module") != target["module"]:
        result["parse_status"] = "UNEXPECTED_ILEAN_MODULE"
        return result
    refs = value.get("references")
    if value.get("version") != 3 or not isinstance(refs, dict):
        result["parse_status"] = "UNEXPECTED_ILEAN_SCHEMA"
        return result
    declarations = []
    for number, line in enumerate(source_text.splitlines(), 1):
        found = re.match(r"^\s*(private\s+)?(?:theorem|lemma|def|abbrev)\s+([A-Za-z0-9_'.]+)", line)
        if found:
            declarations.append({"name": found.group(2), "source_line_1based": number,
                                 "private": bool(found.group(1))})
    definitions = []
    usage_total = 0
    for identity_text, info in refs.items():
        require(isinstance(info, dict), "Unexpected reference information")
        require(set(info) == {"definition", "usages"}, "Unexpected reference fields")
        require(isinstance(info["usages"], list), "Unexpected reference usages")
        usage_total += len(info["usages"])
        for location in ([info["definition"]] if info["definition"] is not None else []) + info["usages"]:
            require(isinstance(location, list) and len(location) in (4, 13),
                    "Unexpected reference location encoding")
            require(all(isinstance(x, int) and not isinstance(x, bool) and x >= 0
                        for x in location[:4]), "Invalid reference range")
        if info["definition"] is None:
            continue
        decoded_identity = parse_json(identity_text)
        names = list(all_strings(decoded_identity))
        matching = [item for item in declarations
                    if any(name == item["name"] or name.endswith("." + item["name"])
                           for name in names)]
        definitions.append({
            "identity_json_key": identity_text,
            "decoded_identity": decoded_identity,
            "definition_location": info["definition"],
            "source_name_matches": matching,
            "usage_count": len(info["usages"]),
            "meaning": "Recorded definition/reference location, not a checked proof certificate",
        })
    endpoint_name = target["endpoint"].rsplit(".", 1)[1]
    result.update({
        "reference_count": len(refs), "usage_location_count": usage_total,
        "definition_record_count": len(definitions),
        "definition_records": definitions, "source_declaration_catalog": declarations,
        "endpoint_definition_recorded": any(
            any(item["name"] == endpoint_name for item in row["source_name_matches"])
            for row in definitions),
        "maximum_recorded_definition_line_0based":
            max((row["definition_location"][0] for row in definitions), default=None),
        "progress_limit": "A recorded source location does not establish successful elaboration, kernel acceptance, or elapsed-time localization.",
    })
    return result

def metadata_guard(p, metadata):
    expected = p["artifact"]
    require(metadata["id"] == expected["id"] and metadata["name"] == expected["name"]
            and metadata["size_in_bytes"] == expected["bytes"]
            and metadata["digest"] == "sha256:" + expected["sha256"]
            and metadata["expired"] is False, "Original artifact metadata mismatch")
    require(metadata["workflow_run"]["id"] == p["run_id"]
            and metadata["workflow_run"]["head_sha"] == p["candidate"],
            "Original artifact producer mismatch")

def main():
    if len(sys.argv) == 4 and sys.argv[1] == "--metadata-only":
        p = parse_json(Path(sys.argv[2]).read_bytes())
        metadata = parse_json(Path(sys.argv[3]).read_bytes())
        metadata_guard(p, metadata)
        print(json.dumps({"status": "ORIGINAL_METADATA_MATCHED_NO_PAYLOAD_READ",
                          "artifact_id": p["artifact"]["id"], "run_id": p["run_id"]},
                         sort_keys=True))
        return
    require(len(sys.argv) == 5,
            "Usage: inspect_original_progress.py PLAN_JSON ARTIFACT_METADATA_JSON ORIGINAL_ZIP FRESH_OUTPUT_DIR")
    plan_path, metadata_path, zip_path = (Path(arg).resolve(strict=True) for arg in sys.argv[1:4])
    output_arg = Path(sys.argv[4])
    require(not output_arg.exists() and not output_arg.is_symlink(), "Output path already exists")
    output = output_arg.absolute()
    p = parse_json(plan_path.read_bytes())
    metadata = parse_json(metadata_path.read_bytes())
    expected = p["artifact"]
    metadata_guard(p, metadata)
    require(zip_path.is_file() and zip_path.stat().st_size == expected["bytes"],
            "Original ZIP size mismatch")
    digest = hashlib.sha256()
    with zip_path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    require(digest.hexdigest() == expected["sha256"], "Original ZIP digest mismatch")
    saved = {}
    with zipfile.ZipFile(zip_path, "r") as archive:
        infos = archive.infolist()
        require(len(infos) <= p["limits"]["max_zip_entries"], "Too many ZIP entries")
        names, files = set(), {}
        total = 0
        for info in infos:
            safe_member_name(info.filename)
            require(info.filename not in names, "Duplicate ZIP entry")
            names.add(info.filename)
            require(not (info.flag_bits & 1), "Encrypted ZIP entry")
            mode = info.external_attr >> 16
            require(not stat.S_ISLNK(mode), "Symlink ZIP entry")
            require(stat.S_IFMT(mode) in (0, stat.S_IFREG, stat.S_IFDIR),
                    "Special ZIP entry")
            if info.is_dir():
                continue
            require(0 <= info.file_size <= p["limits"]["max_member_bytes"],
                    "Member exceeds bounded inspection size")
            total += info.file_size
            files[info.filename] = info
        require(total <= p["limits"]["max_total_uncompressed_bytes"],
                "Archive exceeds bounded uncompressed size")
        require(len(files) == p["archive_file_count"], "Original ZIP file count mismatch")

        def read_member(name):
            require(name in files, "Missing selected original member: " + name)
            data = archive.read(files[name])
            require(len(data) == files[name].file_size, "ZIP member length mismatch")
            return data

        binding_raw = read_member(p["binding_file"])
        check_record(binding_raw, p["original_pins"][p["binding_file"]], p["binding_file"])
        binding = parse_json(binding_raw)
        require(binding["source_commit"] == p["candidate"]
                and str(binding["run_id"]) == str(p["run_id"])
                and str(binding["run_attempt"]) == str(p["run_attempt"]),
                "Original binding producer mismatch")
        require(isinstance(binding["files"], dict)
                and len(binding["files"]) == p["binding_count"], "Original binding count mismatch")
        require(binding["missing"] == p["expected_missing"], "Original missing inventory mismatch")
        require(set(files) == set(binding["files"]) | {p["binding_file"]},
                "ZIP/binding coverage mismatch")
        saved[p["binding_file"]] = binding_raw

        def bound_member(name):
            data = read_member(name)
            check_record(data, binding["files"][name], name)
            if name in p["original_pins"]:
                check_record(data, p["original_pins"][name], name)
            saved[name] = data
            return data

        report = parse_json(bound_member(p["report_path"]))
        intake = parse_json(bound_member(p["intake_path"]))
        log_raw = bound_member(p["log_path"])
        log = log_raw.decode("utf-8")
        ledger_raw = bound_member(p["ledger_path"])
        ledger = parse_json(ledger_raw)
        require(p["acceptance_path"] not in files and p["acceptance_path"] in binding["missing"],
                "Unexpected acceptance member")
        targets = []
        for target in p["targets"]:
            source_raw = bound_member(target["source_path"])
            require(git_blob(source_raw) == target["source_git_blob"],
                    "Original fresh source Git identity mismatch")
            source = source_raw.decode("utf-8")
            products = []
            ilean = None
            for name in product_paths(target["module"]):
                present = name in files
                row = {"path": name, "present": present,
                       "listed_missing": name in binding["missing"]}
                require(present != row["listed_missing"], "Product coverage is inconsistent")
                if present:
                    data = bound_member(name)
                    row["identity"] = record(data)
                    if name.endswith(".ilean"):
                        try:
                            ilean = inspect_ilean(data, target, source)
                        except (ValueError, TypeError, KeyError) as error:
                            ilean = {
                                "parse_status": "UNEXPECTED_REFERENCE_SCHEMA_ORIGINAL_BYTES_PRESERVED",
                                "error": str(error), "compiled_proof_claim": False,
                            }
                    elif name.endswith(".trace"):
                        try:
                            row["trace_json"] = parse_json(data)
                        except (ValueError, UnicodeError):
                            row["trace_utf8_if_valid"] = data.decode("utf-8", errors="replace")
                products.append(row)
            targets.append({
                "module": target["module"], "source_git_blob": target["source_git_blob"],
                "endpoint": target["endpoint"], "products": products,
                "ilean": ilean, "key_present_in_original_live_ledger": target["module"] in ledger,
                "compiled_proof_or_acceptance_claim": False,
            })
        selected_fields = lambda obj, keys: {key: obj[key] for key in keys if key in obj}
        diagnosis_lines = [{"line_1based": i, "text": line}
                           for i, line in enumerate(log.splitlines(), 1)
                           if re.search(r"error:|unsolved goals|sorryAx|out of memory|panic|timeout|timed out", line, re.I)]
        current_names = {
            p["report_path"], p["log_path"], p["intake_path"],
            *(name for target in p["targets"] for name in product_paths(target["module"])),
        }
        progress_like = [
            name for name in sorted(files)
            if name.endswith(".log") or name.endswith(".trace")
            or "stdout" in name.lower() or "stderr" in name.lower()
        ]
        current_progress_members = [name for name in progress_like if name in current_names]
        other_progress_members = [name for name in progress_like if name not in current_names]
        result = {
            "schema": "serotine90-original-failed-artifact-progress-inspection-v1",
            "status": "READ_ONLY_ORIGINAL_DATA_INSPECTED_NO_ACCEPTANCE",
            "candidate": p["candidate"], "run_id": p["run_id"], "job_id": p["job_id"],
            "artifact": expected, "zip_identity_checked": True,
            "original_binding_identity": record(binding_raw),
            "archive_files": len(files), "bound_payloads": len(binding["files"]),
            "original_missing": binding["missing"],
            "targets": targets,
            "saved_report_top_level_keys": sorted(report),
            "saved_report_fields": selected_fields(report, [
                "status", "mode", "source_commit", "head", "base",
                "requested_build_modules", "requested_audit_projects",
                "phases", "errors", "endpoint_audits"]),
            "intake_fields": selected_fields(intake, [
                "status", "carrier_commit", "target_modules", "candidate_base_commit",
                "installed_original_files", "installed_dependency_fingerprints",
                "target_products_absent", "target_ledger_entry_absent"]),
            "verification_log_identity": record(log_raw),
            "verification_log_line_count": len(log.splitlines()),
            "verification_log_diagnostic_lines": diagnosis_lines,
            "verification_log_last_lines": log.splitlines()[-40:],
            "current_progress_member_catalog": current_progress_members,
            "historical_or_unclassified_progress_members_not_interpreted": other_progress_members,
            "original_live_ledger_identity": record(ledger_raw),
            "selected_original_files": {name: record(data) for name, data in saved.items()},
            "limits": [
                "Ilean v3 contains references and definition locations, not kernel proof objects or a diagnostics log.",
                "Ilean emission is not conditional on hasErrors=false in the pinned Lean frontend.",
                "Recorded declarations or positions do not establish successful proof completion or a slow lemma.",
                "ZIP timestamps are not used to infer original compilation order.",
                "Only current explicit files are interpreted; nested original producer logs remain historical provenance.",
                "Unpersisted captured process stdout cannot be reconstructed by this inspection.",
            ],
            "activity": {"compiler": 0, "lake": 0, "replay": 0, "source_edits": 0,
                         "ledger_edits": 0, "ref_edits": 0, "network_calls_by_driver": 0,
                         "old_accepted_objects_selected": 0},
        }
    output.mkdir(parents=True, exist_ok=False)
    for name, data in saved.items():
        safe_member_name(name)
        destination = output / "selected-original" / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
    (output / "inspection.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "selected_files": len(saved),
                      "targets": len(result["targets"]), "acceptance": False}, sort_keys=True))

if __name__ == "__main__":
    main()
