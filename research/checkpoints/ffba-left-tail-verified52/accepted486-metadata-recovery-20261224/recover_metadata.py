#!/usr/bin/env python3
"""Recover exact original ZIP metadata; never import any proof or intake code."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import stat
import zipfile

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def emit(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists(), "Output already exists: " + str(path))
    with path.open("xb") as stream:
        stream.write(raw)

def emit_json(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    emit(path, raw)
    return {"bytes":len(raw), "sha256":digest(raw)}

def file_digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def safe_name(name):
    p = PurePosixPath(name)
    require(name and not name.startswith("/") and "\\" not in name
            and not any(x in ("", ".", "..") for x in name.rstrip("/").split("/"))
            and p.as_posix() == name.rstrip("/"), "Unsafe ZIP name: " + name)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", required=True)
    parser.add_argument("--artifact", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    inputs_path, archive_path, output = map(Path, (args.inputs, args.artifact, args.output))
    inputs = json.loads(inputs_path.read_bytes())
    require(inputs["schema"] == "p196-accepted486-original33-metadata-recovery-inputs/v1",
            "Input schema differs")
    output.mkdir(parents=True, exist_ok=False)
    report = {
        "schema":"p196-accepted486-original33-metadata-recovery-report/v1",
        "status":"INCOMPLETE_METADATA_RECOVERY",
        "inputs_sha256":file_digest(inputs_path),
        "script_sha256":file_digest(Path(__file__)),
        "original_artifact":inputs["artifact"],
        "original_run":inputs["original_run"],
        "original_job":inputs["original_job"],
        "original_head":inputs["original_head"],
        "compiler_calls":0, "checker_calls":0, "intake_calls":0,
        "accepted_rows_calls":0, "prepare_calls":0, "read_intake_calls":0,
        "numeric_queries":0, "object_member_reads":0,
        "accepted_count_changed":False, "new_mathematical_credit":False,
        "execution_context":"HOSTED_STDLIB_METADATA_ONLY"
    }
    try:
        spec, counts = inputs["artifact"], inputs["expected_counts"]
        require(archive_path.stat().st_size == spec["bytes"]
                and file_digest(archive_path) == spec["sha256"],
                "Original archive size or SHA256 differs")
        inventory, current, prior = [], {}, {}
        with zipfile.ZipFile(archive_path) as archive:
            infos = archive.infolist()
            require(0 < len(infos) <= 20000, "Original member count outside bounded metadata scope")
            if counts["zip_members"] is not None:
                require(len(infos) == counts["zip_members"], "Original member count differs")
            names = [i.filename for i in infos]
            require(len(names) == len(set(names)), "Duplicate ZIP names")
            total = 0
            for info in infos:
                safe_name(info.filename)
                require(not info.flag_bits & 1, "Encrypted ZIP member")
                require(not stat.S_ISLNK(info.external_attr >> 16), "ZIP symlink")
                total += info.file_size
                inventory.append({
                    "path":info.filename, "bytes":info.file_size,
                    "compressed_bytes":info.compress_size, "crc32":info.CRC,
                    "compression":info.compress_type, "is_directory":info.is_dir()
                })
            require(total <= 3 * 1024**3, "Original expanded size exceeds metadata budget")
            file_names = {i.filename for i in infos if not i.is_dir()}
            expanded_text = 0

            def read_metadata(name, expected_sha=None, retain=True):
                nonlocal expanded_text
                safe_name(name)
                require(name in file_names, "Missing original member: " + name)
                require(not name.endswith((".olean", ".ilean", ".pyc"))
                        and "__pycache__" not in PurePosixPath(name).parts,
                        "Binary object or cache is outside metadata recovery")
                info = archive.getinfo(name)
                require(info.file_size <= 16 * 1024**2, "Oversized metadata member")
                raw = archive.read(name)
                raw.decode("utf-8")
                expanded_text += len(raw)
                require(expanded_text <= 160 * 1024**2, "Metadata byte budget exceeded")
                pin = {"bytes":len(raw), "sha256":digest(raw)}
                if expected_sha is not None:
                    require(pin["sha256"] == expected_sha, "Metadata digest differs: " + name)
                recorded = inputs["recorded_member_hashes"].get(name)
                if recorded is not None:
                    require(pin["sha256"] == recorded, "Recorded original pin differs: " + name)
                published = inputs["expected_published_files"].get(name)
                if published is not None:
                    require(pin == published, "Published original file differs: " + name)
                receipt = inputs["original_receipt_pins"].get(name)
                if receipt is not None:
                    require(pin == receipt, "Original stdout receipt differs: " + name)
                if retain:
                    if name in current:
                        require(current[name] == pin, "Repeated metadata member changed")
                    else:
                        emit(output/"recovered"/name, raw)
                        current[name] = pin
                return raw, pin

            for name in sorted(file_names):
                if name.startswith("prior_"):
                    _, pin = read_metadata(name, retain=False)
                    prior[name] = pin
            if counts["prior_history_members"] is not None:
                require(len(prior) == counts["prior_history_members"], "Prior history count differs")
            for prefix, key in [("published_sources/","published_sources"),
                                ("published_controls/","published_controls"),
                                ("published_intake/","published_intake")]:
                selected = sorted(n for n in file_names if n.startswith(prefix)
                                  and not n.endswith(".pyc")
                                  and "__pycache__" not in PurePosixPath(n).parts)
                require(len(selected) == counts[key], "Current metadata partition differs: " + prefix)
                for name in selected:
                    read_metadata(name)
            require(set(inputs["expected_published_files"]).issubset(current),
                    "A pinned original published file was not recovered")
            for name in inputs["exact_root_members"]:
                read_metadata(name)
            for name in sorted(n for n in file_names if n.startswith("new_target_gate/")):
                read_metadata(name)
            prior_config = json.loads((output/"recovered/published_intake/cohort_binding.json").read_bytes())
            for name, expected in prior_config["prior_history_members"].items():
                require(name in prior and prior[name] == expected,
                        "Prior original470 history pin differs: " + name)
            accepted = json.loads((output/"recovered/accepted470.json").read_bytes())
            core_raw = (output/"recovered/published_intake/accepted470_core.json").read_bytes()
            require(digest(core_raw) == inputs["accepted470_core_sha256"],
                    "Original accepted470 core differs")
            core = json.loads(core_raw)
            fields = ("module", "source_sha256", "object_sha256", "imports")
            projection = [{k: row[k] for k in fields} for row in accepted]
            require(len(projection) == counts["prior_accepted_pairs"] and projection == core["pairs"],
                    "Original accepted470 manifest projection/order differs")
            plan = json.loads((output/"recovered/plan.json").read_bytes())
            gate = json.loads((output/"recovered/new_target_gate/receipt.json").read_bytes())
            require(len(plan["new_targets"]) == len(gate["targets"]) == counts["targets"],
                    "Current target metadata count differs")
            require(gate["new_objects_checked"] == counts["passed"]
                    and gate["endpoint_audits_checked"] == counts["endpoint_audits"]
                    and len(gate["failed_modules"]) == counts["failed"]
                    and len(gate["blocked_modules"]) == counts["blocked"]
                    and gate["accepted_object_pairs_unchanged"] == counts["prior_accepted_pairs"]
                    and gate["accepted_dependency_compilations_in_this_gate"] == 0
                    and gate["accepted_dependency_replays"] == 0
                    and gate["requested_endpoint_audits"] == counts["requested_endpoint_audits"],
                    "Recorded original partition differs")

            def member(path):
                marker = "/p196_exact470_completion33/"
                require(marker in path, "Unexpected original record path")
                relative = path.split(marker, 1)[1]
                safe_name(relative)
                return relative

            for row, record in zip(plan["new_targets"], gate["targets"]):
                require(row["module"] == record["module"]
                        and row["source_sha256"] == record["source_sha256"],
                        "Original target/source binding differs")
                source, pin = read_metadata("lean/"+row["target_source_path"], row["source_sha256"])
                require(pin["bytes"] == row["source_utf8_bytes"], "Original source size differs")
                if "builder_receipt" not in record:
                    require(record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS",
                            "Unrecorded original target status")
                    continue
                rb, _ = read_metadata(member(record["builder_receipt"]), record["builder_receipt_sha256"])
                receipt = json.loads(rb)
                snapshot, _ = read_metadata(member(receipt["source_snapshot"]), row["source_sha256"])
                require(snapshot == source, "Original source snapshot differs")
                for step in receipt["steps"]:
                    read_metadata(member(step["log"]), step["log_sha256"])
                if record["status"] == "PASSED":
                    audit = record["imported_endpoint_audit"]
                    raw, _ = read_metadata(member(audit["command"][-1]))
                    expected = ("import "+row["module"]+"\n"+
                                "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
                    require(raw == expected, "Original imported-audit source differs")
                    read_metadata(member(audit["log"]), audit["log_sha256"])
            require(set(inputs["original_receipt_pins"]).issubset(current),
                    "An original stdout receipt was not recovered")
            for name, sha256 in inputs["recorded_member_hashes"].items():
                require(name in current and current[name]["sha256"] == sha256,
                        "A recorded current metadata pin was not recovered")
        report["output_pins"] = {
            "member_inventory.json":emit_json(output/"member_inventory.json", inventory),
            "prior_history_pins.json":emit_json(output/"prior_history_pins.json", prior),
            "current_metadata_pins.json":emit_json(output/"current_metadata_pins.json", current)
        }
        report.update({
            "status":"PASS_EXACT_ORIGINAL_ARCHIVE_METADATA_RECOVERY_ONLY",
            "zip_members":len(inventory), "prior_history_members":len(prior),
            "current_metadata_members":len(current),
            "stdout_receipts_matched":len(inputs["original_receipt_pins"]),
            "ignored_published_cache_members":sorted(n for n in file_names
                if n.startswith(("published_sources/", "published_controls/", "published_intake/"))
                and (n.endswith(".pyc") or "__pycache__" in PurePosixPath(n).parts)),
            "metadata_bytes_read":expanded_text,
            "plan":current["plan.json"], "accepted470_manifest":current["accepted470.json"],
            "original_gate":current["new_target_gate/receipt.json"],
            "full_object_CRC_recheck":"NOT_EXECUTED; individual object members were not opened",
            "full_archive_sha256_verified":True,
            "expected_published_files_matched":len(inputs["expected_published_files"]),
            "original470_manifest_projection_matches":True,
            "metadata_discovery_counts_were_not_predicted":True,
            "original_backing_file_reused_or_replaced":False,
            "original_library_saved":False,
            "metadata_member_CRC":"CHECKED_BY_ZIPFILE_WHEN_READING_EACH_METADATA_MEMBER",
            "original_proof_gate_reexecuted":False,
            "source_statuses_modified":False,
            "library_original_saved_again":False
        })
    except Exception as exc:
        report.update({"status":"FAILED_METADATA_RECOVERY", "error_class":type(exc).__name__,
                       "error":str(exc)})
        emit_json(output/"report.json", report)
        raise
    emit_json(output/"report.json", report)
    print(json.dumps(report, indent=2, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
