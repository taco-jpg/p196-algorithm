#!/usr/bin/env python3
"""Bind one actual successful source-workspace intake to the exact 4dea restorer."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import signal
import stat
import sys
import types

ROOT = Path("/workspace/library-files/.p196-review104")
EXTERNAL = Path("/workspace/library-files/.p196-continuation104")
INTAKE = EXTERNAL / "intake"
OUTPUT = EXTERNAL / "workspace_restoration_bindings"
RESTORATION = EXTERNAL / "restoration"
RESTORER = {"git_blob": "4dead009193c3f52f6e4dd1b7c9ef10ef17eeae3", "bytes": 52276,
            "sha256": "9a579971849a1c3caf58fe8e85ad86de7cdbff857bb90e53ffc1ff6b7d5ab490"}
INTAKE_SOURCE = {"git_blob": "68022c69bb8725706e5d39816c90d58f84097dc7", "bytes": 20551,
                 "sha256": "60a1df0a2f542c91ad166cd888e2ff519cb384aadcc2266bc04ec478be230406"}
CHECKPOINT_FILES = {"archive": "source-preparation-workspace.tar.gz",
                    "manifest": "workspace-members.json", "export_receipt": "receipt.json"}
EXPORT_STEP = "Retain the actual workspace and every completed preparation"
WORK_SECONDS = 270
CLEANUP_SECONDS = 30
MAX_REQUEST = 262144
MAX_METADATA = 128 * 1024**2

def need(value, message):
    if not value:
        raise RuntimeError(message)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, "Duplicate request key")
        result[key] = value
    return result

def parse(raw):
    def invalid(_value):
        raise RuntimeError("Nonfinite request value")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=invalid)

def load_restorer(descriptor):
    need(type(descriptor) is dict and set(descriptor) == {"path", "git_blob", "bytes", "sha256"},
         "Exact restorer source descriptor required")
    path = Path(descriptor["path"])
    need(path.is_absolute() and path.resolve(strict=True) == path
         and not path.is_relative_to(ROOT), "Restorer source must be outside absent ROOT")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        info = os.fstat(stream.fileno())
        need(stat.S_ISREG(info.st_mode) and info.st_size == RESTORER["bytes"], "Restorer source size/type differs")
        raw = stream.read(RESTORER["bytes"] + 1)
    need(identity(raw) == RESTORER == {key: descriptor[key] for key in RESTORER}, "Corrected restorer bytes differ")
    name = "_p196_verified_workspace_restoration_contract"
    need(name not in sys.modules, "Verified restorer module name is occupied")
    module = types.ModuleType(name)
    module.__file__, module.__package__, module.__loader__ = str(path), "", None
    module.__spec__ = importlib.util.spec_from_loader(name, loader=None, origin=str(path))
    sys.modules[name] = module
    exec(compile(raw, str(path), "exec", dont_inherit=True), module.__dict__)
    return module, raw

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--request-sha256", required=True)
    args = parser.parse_args()
    M = None
    output_inode = None
    source_states = []
    receipt = {"schema": "p196.actual-workspace-restoration-request-binding.v1",
               "status": "STARTED", "executed": True,
               "derived_custody_not_original_receipt": True,
               "workspace_restorations": 0, "canonical_writes": 0, "native_runs": 0,
               "remote_ref_writes": 0, "artifact_downloads": 0,
               "original_receipts_recreated": False,
               "maximum_seconds": WORK_SECONDS + CLEANUP_SECONDS}

    def interrupted(_signum, _frame):
        raise RuntimeError("Workspace request binding deadline or interruption")

    def hard_stop(_signum, _frame):
        os.write(2, b"P196_WORKSPACE_BINDER_CLEANUP_DEADLINE\n")
        os._exit(124)

    def own_output():
        M.real_ancestry(OUTPUT)
        info = OUTPUT.lstat()
        need(stat.S_ISDIR(info.st_mode) and (info.st_dev, info.st_ino) == output_inode,
             "Owned binding output changed")

    def write(name, raw):
        own_output()
        need(type(name) is str and name and Path(name).name == name, "Fresh direct evidence filename required")
        path = OUTPUT / name
        with os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), "wb") as stream:
            stream.write(raw); stream.flush(); os.fsync(stream.fileno())
        need(M.read_file(path, len(raw), True)[1] == raw, "Binding output readback differs")
        return {"path": str(path), **identity(raw)}

    def pin(value, maximum):
        need(type(value) is dict, "Identity object required")
        result = {key: value[key] for key in ("git_blob", "bytes", "sha256")}
        M.oid(result["git_blob"]); M.sha256(result["sha256"])
        need(type(result["bytes"]) is int and 0 <= result["bytes"] <= maximum, "Identity byte bound differs")
        return result

    def read(label, descriptor, maximum, collect=True):
        need(type(descriptor) is dict and set(descriptor) == {"path", "git_blob", "bytes", "sha256"},
             "Exact descriptor required: " + label)
        path = M.absolute(descriptor["path"])
        need(not any(M.overlaps(path, destination) for destination in (ROOT, OUTPUT, RESTORATION)),
             "Input overlaps an output: " + label)
        expected = pin(descriptor, maximum)
        observed, raw, state = M.read_file(path, expected["bytes"], collect)
        need(observed == expected, "Actual input identity differs: " + label)
        source_states.append({"label": label, "path": path, "identity": observed, "state": state})
        return raw

    def positive(value, label):
        need(type(value) is int and value > 0, "Actual positive provider number required: " + label)
        return value

    try:
        need(sys.platform == "linux" and sys.flags.isolated == 1 and sys.flags.optimize == 0
             and sys.dont_write_bytecode and os.environ.get("PYTHONOPTIMIZE") == "0",
             "Linux with explicit PYTHONOPTIMIZE=0 and -I -B is required")
        signal.signal(signal.SIGALRM, interrupted)
        signal.signal(signal.SIGINT, interrupted)
        signal.signal(signal.SIGTERM, interrupted)
        signal.setitimer(signal.ITIMER_REAL, WORK_SECONDS)
        need(args.request.is_absolute() and args.request.resolve(strict=True) == args.request
             and not args.request.is_relative_to(ROOT), "Real outside-ROOT request required")
        with os.fdopen(os.open(args.request, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
            need(stat.S_ISREG(os.fstat(stream.fileno()).st_mode), "Regular request required")
            request_raw = stream.read(MAX_REQUEST + 1)
        need(len(request_raw) <= MAX_REQUEST and hashlib.sha256(request_raw).hexdigest() == args.request_sha256,
             "Root binding request digest differs")
        q = parse(request_raw)
        need(type(q) is dict and set(q) == {
            "schema", "binder_source", "restorer_source", "helper_sources", "intake_source",
            "intake_request", "intake_receipt", "source_export_controller"}
            and q["schema"] == "p196.workspace-restoration-request-binding.request.v1"
            and set(q["helper_sources"]) == {"materializer_safety", "exporter"}, "Root binding schema differs")
        R, restorer_raw = load_restorer(q["restorer_source"])
        M, helper_raw = R.bootstrap_source(q["helper_sources"]["materializer_safety"], R.HELPERS,
                                          "_p196_workspace_request_binding_safety")
        I, intake_source_raw = R.bootstrap_source(q["intake_source"], INTAKE_SOURCE,
                                                  "_p196_exact_composition_intake")
        need(R.ROOT == ROOT and I.ROOT == ROOT and I.OUTPUT == INTAKE
             and I.LABELS == {"source-workspace"}, "Accepted source boundaries differ")
        M.oid(q["source_export_controller"])
        M.sha256(args.request_sha256)
        M.absent(ROOT); M.absent(OUTPUT); M.absent(RESTORATION)
        need(EXTERNAL.resolve(strict=True) == EXTERNAL and EXTERNAL.is_dir(), "Real external parent required")
        for descriptor in (q["binder_source"], q["restorer_source"], q["intake_source"],
                           q["intake_request"], q["intake_receipt"], *q["helper_sources"].values()):
            path = M.absolute(descriptor["path"])
            need(not any(M.overlaps(path, destination) for destination in (ROOT, OUTPUT, RESTORATION)),
                 "Control or actual input overlaps an output")
        need(not M.overlaps(args.request, OUTPUT) and not M.overlaps(args.request, RESTORATION),
             "Binding request overlaps output")
        own_raw = read("binder-source", q["binder_source"], MAX_METADATA)
        need(M.absolute(q["binder_source"]["path"]) == Path(__file__).resolve(strict=True), "Executed binder source differs")
        need(read("restorer-source", q["restorer_source"], MAX_METADATA) == restorer_raw,
             "Held restorer source differs")
        need(read("helper-source", q["helper_sources"]["materializer_safety"], MAX_METADATA) == helper_raw,
             "Held safety helper source differs")
        need(read("intake-source", q["intake_source"], MAX_METADATA) == intake_source_raw,
             "Held intake source differs")
        exporter_raw = read("exporter-source", q["helper_sources"]["exporter"], MAX_METADATA)
        need(identity(exporter_raw) == R.EXPORTER, "Original exporter source differs")
        need(q["intake_request"]["path"] == str(INTAKE / "request.json")
             and q["intake_receipt"]["path"] == str(INTAKE / "receipt.json"), "Actual intake paths differ")
        intake_request_raw = read("intake-request", q["intake_request"], MAX_METADATA)
        intake_receipt_raw = read("intake-receipt", q["intake_receipt"], MAX_METADATA)
        request, intake = M.decode_json(intake_request_raw), M.decode_json(intake_receipt_raw)
        # Reuse the exact accepted intake's request/context validator only; no intake API/run method.
        I.validate_request(request)
        need(intake["schema"] == "p196.continuation-artifact-intake.v1"
             and intake["status"] == "passed" and intake["executed"] is True
             and intake["request"] == identity(intake_request_raw)
             and intake["controller"] == request["controller"], "Completed genuine intake binding differs")
        for name in ("canonical_writes", "native_runs", "remote_ref_writes"):
            M.same_type_equal(intake[name], 0, "intake." + name)
        need(intake["original_receipts_recreated"] is False and intake["main_publication"] is False,
             "Original intake provenance scope differs")
        execution, control = intake["execution"], request["controller"]
        need(execution["controller_commit"] == control["commit"] and execution["job"] == control["job"]
             and positive(execution["run_id"], "current run") == int(os.environ["GITHUB_RUN_ID"])
             and positive(execution["run_attempt"], "current attempt") == int(os.environ["GITHUB_RUN_ATTEMPT"]),
             "Actual intake execution context differs")
        labels = {"source-workspace"}
        need(len(intake["artifacts"]) == 1 and {item["label"] for item in intake["artifacts"]} == labels,
             "Completed one-artifact intake universe differs")
        for entry in intake["artifacts"]:
            original_request = next(item for item in request["artifacts"] if item["label"] == entry["label"])
            need(entry["request"] == original_request
                 and entry["status"] == "AUTHENTICATED_BYTES_EXTRACTED_NOT_EXECUTED"
                 and entry["authenticated_acquisition"] is True and entry["safe_extraction"] is True,
                 "An original intake artifact did not complete")
        item = next(entry for entry in intake["artifacts"] if entry["label"] == "source-workspace")
        original = item["request"]
        need(original["controller_commit"] == q["source_export_controller"],
             "Root-approved successful source exporter controller differs")
        OUTPUT.mkdir(mode=0o700)
        info = OUTPUT.lstat(); output_inode = (info.st_dev, info.st_ino)
        receipt.update(request={"path": str(args.request), **identity(request_raw)},
                       binder_source=q["binder_source"], restorer_source=q["restorer_source"],
                       successful_source_controller=q["source_export_controller"])
        for name, raw in (
            ("root-request.json", request_raw), ("executed-binder.py", own_raw),
            ("verified-restorer.py", restorer_raw), ("verified-safety-helper.py", helper_raw),
            ("verified-intake.py", intake_source_raw), ("verified-exporter.py", exporter_raw),
            ("original-intake-request.json", intake_request_raw), ("original-intake-receipt.json", intake_receipt_raw)):
            write(name, raw)
        folder = INTAKE / "source-workspace"
        roles = {"provider-run.json", "provider-job.json", "provider-jobs.json", "provider-artifact.json"}
        need(set(item["provider_metadata"]) == roles, "All four original provider records are required")
        provider, provider_raw, provider_pins = {}, {}, {}
        for name in sorted(roles):
            descriptor = {"path": str(folder / name), **pin(item["provider_metadata"][name], 8 * 1024**2)}
            raw = read(name, descriptor, 8 * 1024**2)
            provider[name], provider_raw[name], provider_pins[name] = M.decode_json(raw), raw.decode("utf-8"), descriptor
            write("original-" + name, raw)
        run, job, jobs, artifact = (provider[name] for name in (
            "provider-run.json", "provider-job.json", "provider-jobs.json", "provider-artifact.json"))
        need(run["repository"]["full_name"] == "taco-jpg/p196-algorithm"
             and positive(run["id"], "source run") == original["run_id"]
             and positive(run["run_attempt"], "source attempt") == original["attempt"]
             and run["head_sha"] == q["source_export_controller"] and run["event"] == "push"
             and run["status"] == "completed" and run["conclusion"] == "success",
             "Actual successful original source run differs")
        need(positive(job["id"], "source job") == original["job_id"]
             and job["name"] == "final_prepare" and job["run_id"] == run["id"]
             and job["run_attempt"] == run["run_attempt"] and job["head_sha"] == run["head_sha"]
             and job["status"] == "completed" and job["conclusion"] == "success",
             "Actual successful original source job differs")
        need(type(jobs["total_count"]) is int and type(jobs["jobs"]) is list
             and jobs["total_count"] == len(jobs["jobs"]) <= 30, "Actual attempt jobs response is incomplete")
        selected = [entry for entry in jobs["jobs"] if entry.get("id") == job["id"]]
        need(len(selected) == 1, "Original job is not unique in actual attempt response")
        for key in ("id", "name", "run_id", "head_sha", "status", "conclusion"):
            M.same_type_equal(selected[0][key], job[key], "attempt job." + key)
        need(type(job["steps"]) is list, "Actual original job steps are absent")
        steps = [step for step in job["steps"] if step.get("name") == EXPORT_STEP]
        need(len(steps) == 1 and type(steps[0]["number"]) is int and steps[0]["number"] > 0
             and steps[0]["status"] == "completed" and steps[0]["conclusion"] == "success",
             "Actual original workspace exporter step did not succeed uniquely")
        outer_zip = pin(item["original_zip"], I.MAX_ZIP)
        need(positive(artifact["id"], "source artifact") == original["artifact_id"]
             and artifact["name"] == original["artifact_name"] and artifact["expired"] is False
             and artifact["size_in_bytes"] == outer_zip["bytes"] == original["zip"]["bytes"]
             and artifact["digest"] == "sha256:" + outer_zip["sha256"]
             and outer_zip["sha256"] == original["zip"]["sha256"]
             and artifact["workflow_run"]["id"] == run["id"]
             and artifact["workflow_run"]["head_sha"] == run["head_sha"],
             "Actual source artifact digest or ownership differs")
        extracted_descriptor = {"path": str(folder / "extracted-members.json"),
                                **pin(item["extraction"]["manifest"], MAX_METADATA)}
        members_raw = read("extracted-members", extracted_descriptor, MAX_METADATA)
        members = M.decode_json(members_raw)
        need(members["schema"] == "p196.original-artifact-extracted-members.v1"
             and members["artifact_id"] == artifact["id"] and members["original_zip"] == original["zip"]
             and members["archived_code_executed"] is False and type(members["files"]) is list,
             "Actual extraction manifest provenance differs")
        rows, total = {}, 0
        for row in members["files"]:
            name = R.workspace_path(row["path"])
            need(name not in rows and set(row) == {
                "path", "bytes", "sha256", "git_blob", "source_zip_mode", "materialized_mode"}
                and type(row["source_zip_mode"]) is int and row["source_zip_mode"] >= 0
                and row["materialized_mode"] == "100600", "Extraction member shape differs")
            rows[name] = pin(row, I.MAX_ALL_EXTRACTED)
            total += rows[name]["bytes"]
            need(len(rows) <= original["max_members"] and total <= original["max_uncompressed_bytes"],
                 "Original extraction manifest exceeds its exact declared bounds")
        need(type(members["file_count"]) is int and members["file_count"] == len(rows)
             == item["extraction"]["file_count"]
             and type(members["total_bytes"]) is int and members["total_bytes"] == total
             == item["extraction"]["total_bytes"], "Original extraction census differs")
        # Same bounded unique-common-prefix pattern as accepted 010499; only these three roles.
        suffix = CHECKPOINT_FILES["archive"]
        prefixes = []
        for name in rows:
            if name == suffix or name.endswith("/" + suffix):
                prefix = name[:-len(suffix)]
                if all(prefix + relative in rows for relative in CHECKPOINT_FILES.values()):
                    prefixes.append(prefix)
        need(len(prefixes) == 1, "Exactly one genuine complete checkpoint prefix is required")
        prefix = prefixes[0]
        checkpoint_root = folder / "members" / prefix
        M.real_ancestry(checkpoint_root)
        need(checkpoint_root.is_dir() and checkpoint_root.is_relative_to(folder / "members"),
             "Actual checkpoint prefix is outside extracted members")
        inputs, selected_raw = {}, {}
        for role, relative in CHECKPOINT_FILES.items():
            descriptor = {"path": str(checkpoint_root / relative), **rows[prefix + relative]}
            maximum = R.MAX_ARCHIVE if role == "archive" else MAX_METADATA
            selected_raw[role] = read("checkpoint-" + role, descriptor, maximum, role != "archive")
            need(stat.S_IMODE(Path(descriptor["path"]).lstat().st_mode) == 0o600,
                 "Selected original extraction mode differs")
            inputs[role] = descriptor
        exported = M.decode_json(selected_raw["export_receipt"])
        manifest = M.decode_json(selected_raw["manifest"])
        need(exported["schema"] == "p196.source-preparation-workspace-export.v1"
             and exported["status"] == "SOURCE_WORKSPACE_RETAINED_NOT_ACCEPTED"
             and exported["executed"] is True and exported["source_root"] == str(ROOT)
             and exported["controller_commit"] == run["head_sha"]
             and exported["run_id"] == str(run["id"]) and exported["run_attempt"] == str(run["run_attempt"])
             and exported["all_archived_members_verified"] is True, "Actual original exporter receipt differs")
        need(exported["archive"]["path"] == CHECKPOINT_FILES["archive"]
             and pin(exported["archive"], R.MAX_ARCHIVE) == pin(inputs["archive"], R.MAX_ARCHIVE)
             and exported["manifest"]["path"] == CHECKPOINT_FILES["manifest"]
             and pin(exported["manifest"], MAX_METADATA) == pin(inputs["manifest"], MAX_METADATA),
             "Original exporter does not bind the selected archive/manifest bytes")
        need(manifest["schema"] == "p196.actual-source-preparation-workspace-files.v1"
             and manifest["root"] == str(ROOT) and manifest["original_raw_index_identity_claimed"] is False
             and type(manifest["new_materializer_index"]) is dict
             and manifest["new_materializer_index"]["path"] == "final_union/.git/index"
             and manifest["new_materializer_index"]["kind"] == "file",
             "Actual exported workspace/new-index manifest differs")
        for name, expected in {"native_verification": "not-run", "final_acceptance": False,
                               "canonical_applications": 0, "main_updated": False,
                               "original_historical_receipts_recreated": False}.items():
            M.same_type_equal(exported[name], expected, "original exporter." + name)
        write("original-extracted-members.json", members_raw)
        write("original-workspace-members.json", selected_raw["manifest"])
        write("original-export-receipt.json", selected_raw["export_receipt"])
        bound = {
            "repository": run["repository"]["full_name"], "job": job["name"],
            "run_status": run["status"], "exporter_step_conclusion": steps[0]["conclusion"],
            "authenticated_acquisition": item["authenticated_acquisition"],
            "safe_extraction": item["safe_extraction"],
            "workspace_archive_sha256": inputs["archive"]["sha256"],
            "workspace_manifest_sha256": inputs["manifest"]["sha256"],
            "export_receipt_sha256": inputs["export_receipt"]["sha256"],
            "run_id": run["id"], "run_attempt": run["run_attempt"],
            "controller_commit": run["head_sha"], "job_id": job["id"],
            "artifact_id": artifact["id"], "artifact_bytes": outer_zip["bytes"],
            "artifact_sha256": outer_zip["sha256"]}
        derived = {
            "schema": "p196.actual-source-workspace-derived-custody.v1",
            "derived_custody_not_original_receipt": True,
            "bindings": bound, "observed_intake_source": q["intake_source"],
            "root_approved_source_controller": q["source_export_controller"],
            "original_intake_receipt": q["intake_receipt"], "original_intake_request": q["intake_request"],
            "original_intake_receipt_complete_utf8": intake_receipt_raw.decode("utf-8"),
            "original_intake_request_complete_utf8": intake_request_raw.decode("utf-8"),
            "original_provider_files": provider_pins, "original_provider_complete_utf8": provider_raw,
            "source_artifact_record": item, "actual_successful_exporter_step": steps[0],
            "original_extraction_manifest": extracted_descriptor, "actual_checkpoint_prefix": prefix,
            "selected_original_checkpoint_files": inputs,
            "original_export_receipt_complete_utf8": selected_raw["export_receipt"].decode("utf-8"),
            "outer_zip_custody": {
                "path": str(folder / "original-artifact.zip"), **outer_zip,
                "verification": "Exact completed authenticated intake digest/safe extraction reused; no new download or outer-ZIP rehash."},
            "whole_original_source_run_and_job_success_required": True,
            "other_artifact_scope": "This intake contains only the source-workspace artifact; no native artifact or acceptance is included.",
            "workspace_restoration_executed": False, "native_verification_executed": False,
            "original_receipts_recreated": False}
        # Recheck every actual read's strong filesystem identity before emitting the derived request.
        for row in source_states:
            M.real_ancestry(row["path"])
            need(M.stat_key(row["path"].lstat()) == row["state"], "Original input changed: " + row["label"])
        need(M.read_file(args.request, len(request_raw), True)[1] == request_raw, "Root binding request changed")
        M.absent(ROOT); M.absent(RESTORATION); own_output()
        custody_descriptor = write("derived-provider-custody.json", M.json_bytes(derived))
        result = {
            "schema": "p196.new-source-preparation-workspace-restoration.request.v1",
            "repository": "taco-jpg/p196-algorithm", "restorer_source": q["restorer_source"],
            "helper_sources": q["helper_sources"],
            "files": {**inputs, "provider_custody": custody_descriptor},
            "provider_fields": {name: {"pointer": ["bindings", name], "expected": value}
                                for name, value in bound.items()}}
        result_descriptor = write("restorer-request.json", M.json_bytes(result))
        receipt.update(
            status="BOUND_RESTORER_REQUEST_NOT_EXECUTED",
            original_intake_receipt=q["intake_receipt"], original_intake_request=q["intake_request"],
            original_provider_files=provider_pins, original_extraction_manifest=extracted_descriptor,
            actual_checkpoint_prefix=prefix, selected_original_checkpoint_files=inputs,
            original_export_receipt_status=exported["status"],
            original_run_status=run["status"], original_run_conclusion=run["conclusion"],
            original_job_conclusion=job["conclusion"], original_exporter_step=steps[0],
            derived_provider_custody=custody_descriptor, restorer_request=result_descriptor,
            restoration_output=str(RESTORATION),
            restoration_receipt=str(RESTORATION / "restoration-receipt.json"),
            invocation=[sys.executable, "-I", "-B", q["restorer_source"]["path"],
                        "--request", result_descriptor["path"],
                        "--request-sha256", result_descriptor["sha256"], "--output", str(RESTORATION)],
            checked_inputs=[{"label": row["label"], "path": str(row["path"]),
                             **row["identity"], "stat": list(row["state"])} for row in source_states],
            exact_original_files_preserved=True, original_workspace_index_regenerated=False,
            native_acceptance=None, main_publication=None)
        receipt_descriptor = write("binding-receipt.json", M.json_bytes(receipt))
        print(json.dumps({"status": receipt["status"], "request": result_descriptor,
                          "receipt": receipt_descriptor, "restoration_output": str(RESTORATION),
                          "restorer_main_executed": False, "native_acceptance": None}, sort_keys=True))
        return 0
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, hard_stop)
        signal.setitimer(signal.ITIMER_REAL, CLEANUP_SECONDS)
        receipt.update(status="FAILED_BINDING_PRESERVED_FOR_OWNER_REVIEW",
                       error={"type": type(error).__name__,
                              "message": M.safe_error(error, ()) if M is not None else str(error)[:2048]},
                       partial_binding_outputs_retained=output_inode is not None,
                       automatic_cleanup=False, restorer_main_executed=False)
        if output_inode is not None:
            descriptor = write("failure-receipt.json", M.json_bytes(receipt))
            print(json.dumps({"status": receipt["status"], "receipt": descriptor}), file=sys.stderr)
        else:
            print(json.dumps({"status": "FAILED_WITHOUT_OWNED_BINDING_RECEIPT", "error": receipt["error"],
                              "workspace_created": False}), file=sys.stderr)
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

if __name__ == "__main__":
    raise SystemExit(main())
