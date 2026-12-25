#!/usr/bin/env python3
"""Bind the exact failed91fb export from successful retained diagnostic custody to unchanged 4dead."""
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
INTAKE = EXTERNAL / "retained_export_diagnostic_intake"
OUTPUT = EXTERNAL / "retained_export_restoration_bindings"
RESTORATION = EXTERNAL / "restoration"
RESTORER = {"git_blob": "4dead009193c3f52f6e4dd1b7c9ef10ef17eeae3", "bytes": 52276,
            "sha256": "9a579971849a1c3caf58fe8e85ad86de7cdbff857bb90e53ffc1ff6b7d5ab490"}
INTAKE_SOURCE = {"bytes":22111,"sha256":"a62bc92f6689e9d639f7ae2099e41b2683e9bc79b88dfcf30dc7c7567683d588","git_blob":"9fe78f1cb215f2cd49a7f2212a253837fd0a3804"}
DIAGNOSTIC_SOURCE = {"git_blob": "89d3ef6a522dab635091c7b801dc473c819ea3b9", "bytes": 62237,
                     "sha256": "46d37bb96a9cbeb258989e797ebcf211685aec273e99ed5401106fd8dd1e3d89"}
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
    receipt = {"schema": "p196.retained-diagnostic-workspace-restoration-request-binding.v1",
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
            "intake_request", "intake_receipt", "source_export_controller",
            "diagnostic_source", "diagnostic_controller"}
            and q["schema"] == "p196.retained-diagnostic-workspace-restoration-binding.request.v1"
            and set(q["helper_sources"]) == {"materializer_safety", "exporter"}, "Root binding schema differs")
        R, restorer_raw = load_restorer(q["restorer_source"])
        M, helper_raw = R.bootstrap_source(q["helper_sources"]["materializer_safety"], R.HELPERS,
                                          "_p196_workspace_request_binding_safety")
        I, intake_source_raw = R.bootstrap_source(q["intake_source"], INTAKE_SOURCE,
                                                  "_p196_exact_composition_intake")
        D, diagnostic_source_raw = R.bootstrap_source(q["diagnostic_source"], DIAGNOSTIC_SOURCE,
                                                       "_p196_exact_retained_diagnostic_contract")
        need(R.ROOT == ROOT and I.ROOT == ROOT and I.OUTPUT == INTAKE
             and I.LABELS == {"source-export-diagnostic"}, "Accepted source boundaries differ")
        M.oid(q["source_export_controller"]); M.oid(q["diagnostic_controller"])
        M.sha256(args.request_sha256)
        M.absent(ROOT); M.absent(OUTPUT); M.absent(RESTORATION)
        need(EXTERNAL.resolve(strict=True) == EXTERNAL and EXTERNAL.is_dir(), "Real external parent required")
        for descriptor in (q["binder_source"], q["restorer_source"], q["intake_source"],
                           q["intake_request"], q["intake_receipt"], q["diagnostic_source"], *q["helper_sources"].values()):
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
        need(read("diagnostic-source", q["diagnostic_source"], MAX_METADATA) == diagnostic_source_raw,
             "Held diagnostic contract source differs")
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
        labels = {"source-export-diagnostic"}
        need(len(intake["artifacts"]) == 1 and {entry["label"] for entry in intake["artifacts"]} == labels,
             "Completed one-diagnostic-wrapper intake universe differs")
        item = intake["artifacts"][0]
        original = request["artifacts"][0]
        need(item["request"] == original
             and item["status"] == "AUTHENTICATED_BYTES_EXTRACTED_NOT_EXECUTED"
             and item["authenticated_acquisition"] is True and item["safe_extraction"] is True,
             "The genuine diagnostic wrapper intake did not complete")
        need(original["controller_commit"] == q["diagnostic_controller"]
             and q["source_export_controller"] == D.CONTROL
             and D.RUN == 51784340129 and D.ATTEMPT == 1 and D.JOB == 160090867284
             and D.ARTIFACT == 17847969359,
             "The diagnostic and original failed exporter identities differ")
        OUTPUT.mkdir(mode=0o700)
        info = OUTPUT.lstat(); output_inode = (info.st_dev, info.st_ino)
        receipt.update(request={"path": str(args.request), **identity(request_raw)},
                       binder_source=q["binder_source"], restorer_source=q["restorer_source"],
                       original_source_controller=q["source_export_controller"],
                       diagnostic_controller=q["diagnostic_controller"],
                       original_run_conclusion="failure", original_job_conclusion="failure")
        for name, raw in (
            ("root-request.json", request_raw), ("executed-binder.py", own_raw),
            ("verified-restorer.py", restorer_raw), ("verified-safety-helper.py", helper_raw),
            ("verified-intake.py", intake_source_raw), ("verified-exporter.py", exporter_raw),
            ("verified-diagnostic-contract.py", diagnostic_source_raw),
            ("actual-diagnostic-intake-request.json", intake_request_raw),
            ("actual-diagnostic-intake-receipt.json", intake_receipt_raw)):
            write(name, raw)
        folder = INTAKE / "source-export-diagnostic"
        roles = {"provider-run.json", "provider-job.json", "provider-jobs.json", "provider-artifact.json"}
        need(set(item["provider_metadata"]) == roles, "All four diagnostic provider records are required")
        provider, provider_raw, provider_pins = {}, {}, {}
        for name in sorted(roles):
            descriptor = {"path": str(folder / name), **pin(item["provider_metadata"][name], 8 * 1024**2)}
            raw = read(name, descriptor, 8 * 1024**2)
            provider[name], provider_raw[name], provider_pins[name] = M.decode_json(raw), raw.decode("utf-8"), descriptor
            write("diagnostic-" + name, raw)
        diagnostic_run, diagnostic_job, diagnostic_jobs, diagnostic_artifact = (provider[name] for name in (
            "provider-run.json", "provider-job.json", "provider-jobs.json", "provider-artifact.json"))
        need(diagnostic_run["repository"]["full_name"] == "taco-jpg/p196-algorithm"
             and positive(diagnostic_run["id"], "diagnostic run") == original["run_id"]
             and positive(diagnostic_run["run_attempt"], "diagnostic attempt") == original["attempt"]
             and diagnostic_run["head_sha"] == q["diagnostic_controller"]
             and diagnostic_run["event"] == "push" and diagnostic_run["status"] == "completed"
             and diagnostic_run["conclusion"] == "success"
             and diagnostic_run["head_branch"] == D.INSPECTION_BRANCH,
             "Actual successful diagnostic run differs")
        need(positive(diagnostic_job["id"], "diagnostic job") == original["job_id"]
             and diagnostic_job["name"] == "inspect_original"
             and diagnostic_job["run_id"] == diagnostic_run["id"]
             and diagnostic_job["run_attempt"] == diagnostic_run["run_attempt"]
             and diagnostic_job["head_sha"] == diagnostic_run["head_sha"]
             and diagnostic_job["status"] == "completed" and diagnostic_job["conclusion"] == "success",
             "Actual successful diagnostic job differs")
        need(type(diagnostic_jobs["total_count"]) is int and type(diagnostic_jobs["jobs"]) is list
             and diagnostic_jobs["total_count"] == len(diagnostic_jobs["jobs"]) <= 30,
             "Actual diagnostic attempt jobs response is incomplete")
        selected_jobs = [entry for entry in diagnostic_jobs["jobs"] if entry.get("id") == diagnostic_job["id"]]
        need(len(selected_jobs) == 1, "Diagnostic job is not unique in the actual attempt")
        for key in ("id", "name", "run_id", "run_attempt", "head_sha", "status", "conclusion"):
            M.same_type_equal(selected_jobs[0][key], diagnostic_job[key], "diagnostic attempt job." + key)
        need(type(diagnostic_job["steps"]) is list, "Actual diagnostic steps are absent")
        for name in ("Preserve and inspect the original artifact",
                     "Retain original inspection step outcomes",
                     "Upload all original bytes and inspection custody"):
            selected_steps = [step for step in diagnostic_job["steps"] if step.get("name") == name]
            need(len(selected_steps) == 1 and type(selected_steps[0].get("number")) is int
                 and selected_steps[0]["number"] > 0 and selected_steps[0]["status"] == "completed"
                 and selected_steps[0]["conclusion"] == "success",
                 "The diagnostic inspection, retention or upload step did not succeed")
        wrapper_zip = pin(item["original_zip"], I.MAX_ZIP)
        need(positive(diagnostic_artifact["id"], "diagnostic artifact") == original["artifact_id"]
             and diagnostic_artifact["name"] == original["artifact_name"] and diagnostic_artifact["expired"] is False
             and diagnostic_artifact["size_in_bytes"] == wrapper_zip["bytes"] == original["zip"]["bytes"]
             and diagnostic_artifact["digest"] == "sha256:" + wrapper_zip["sha256"]
             and wrapper_zip["sha256"] == original["zip"]["sha256"]
             and diagnostic_artifact["workflow_run"]["id"] == diagnostic_run["id"]
             and diagnostic_artifact["workflow_run"]["head_sha"] == diagnostic_run["head_sha"],
             "Actual retained diagnostic artifact identity or ownership differs")
        extracted_descriptor = {"path": str(folder / "extracted-members.json"),
                                **pin(item["extraction"]["manifest"], MAX_METADATA)}
        members_raw = read("diagnostic-extracted-members", extracted_descriptor, MAX_METADATA)
        members = M.decode_json(members_raw)
        need(members["schema"] == "p196.original-artifact-extracted-members.v1"
             and members["artifact_id"] == diagnostic_artifact["id"]
             and members["original_zip"] == original["zip"] and members["archived_code_executed"] is False
             and type(members["files"]) is list, "Actual diagnostic extraction provenance differs")
        rows, total = {}, 0
        for row in members["files"]:
            name = R.workspace_path(row["path"])
            need(name not in rows and set(row) == {
                "path", "bytes", "sha256", "git_blob", "source_zip_mode", "materialized_mode"}
                and type(row["source_zip_mode"]) is int and row["source_zip_mode"] >= 0
                and row["materialized_mode"] == "100600", "Diagnostic extraction member shape differs")
            rows[name] = pin(row, I.MAX_ALL_EXTRACTED)
            total += rows[name]["bytes"]
            need(len(rows) <= original["max_members"] and total <= original["max_uncompressed_bytes"],
                 "Diagnostic extraction exceeds the exact request bounds")
        need(type(members["file_count"]) is int and members["file_count"] == len(rows)
             == item["extraction"]["file_count"] and type(members["total_bytes"]) is int
             and members["total_bytes"] == total == item["extraction"]["total_bytes"],
             "Diagnostic extraction census differs")
        suffix = "inspection/inspection-receipt.json"
        required = (
            suffix, "inspection/original-files-manifest.json", "inspection/original-artifact.zip",
            "inspect_source_failure.py", "inspector-source-guard.json", "inspector-process.json",
            "job-outcomes.json", "inspection/provider/original-attempt.json",
            "inspection/provider/original-attempt-jobs.json", "inspection/provider/original-controller.json",
            "inspection/provider/original-artifact.json")
        prefixes = [name[:-len(suffix)] for name in rows
                    if (name == suffix or name.endswith("/" + suffix))
                    and all(name[:-len(suffix)] + relative in rows for relative in required)]
        need(len(prefixes) == 1, "Exactly one complete genuine diagnostic custody prefix is required")
        diagnostic_prefix = prefixes[0]
        diagnostic_root = folder / "members" / diagnostic_prefix
        M.real_ancestry(diagnostic_root)
        need(diagnostic_root.is_dir() and diagnostic_root.is_relative_to(folder / "members"),
             "Diagnostic custody escaped the actual extracted wrapper")
        diagnostic_pins, diagnostic_raw = {}, {}

        def retained(relative, maximum=MAX_METADATA, collect=True):
            name = diagnostic_prefix + R.workspace_path(relative)
            need(name in rows, "Required retained diagnostic member is absent: " + relative)
            descriptor = {"path": str(folder / "members" / name), **rows[name]}
            raw = read("retained-" + relative, descriptor, maximum, collect)
            need(stat.S_IMODE(Path(descriptor["path"]).lstat().st_mode) == 0o600,
                 "Retained diagnostic extraction mode differs")
            diagnostic_pins[relative] = descriptor
            if collect:
                diagnostic_raw[relative] = raw.decode("utf-8")
            return raw

        need(identity(retained("inspect_source_failure.py", DIAGNOSTIC_SOURCE["bytes"])) == DIAGNOSTIC_SOURCE,
             "The actual diagnostic executed source differs")
        guard = M.decode_json(retained("inspector-source-guard.json"))
        need(guard["expected"] == guard["observed"] == DIAGNOSTIC_SOURCE and guard["equal"] is True,
             "Actual diagnostic source guard did not pass")
        process = M.decode_json(retained("inspector-process.json"))
        need(process["schema"] == "p196.original-source-failure-artifact-inspector-process.v1"
             and type(process["exit_code"]) is int and process["exit_code"] == 0
             and process["original_run_conclusion"] == "failure" and process["native_acceptance"] == "NOT_CLAIMED",
             "The actual diagnostic process did not complete successfully")
        terminal_raw = retained("inspection/inspection-receipt.json")
        terminal = M.decode_json(terminal_raw)
        for key, expected in {
            "schema": "p196.original-source-restoration-failure-artifact-inspection.v1",
            "status": "INSPECTED_ORIGINAL_FAILURE_ARTIFACT", "exit_code": 0,
            "original_run_id": D.RUN, "original_attempt": D.ATTEMPT, "original_job_id": D.JOB,
            "original_conclusion": "failure", "artifact_id": D.ARTIFACT,
            "complete_selected_original_file_frames": True,
            "complete_full_member_inventory_frame": True, "complete_original_zip_frames": False,
            "complete_original_zip_retained": True, "native_executed": False,
            "cache_modified": False, "main_updated": False, "source_mutated": False,
            "proof_acceptance": "NOT_CLAIMED"}.items():
            M.same_type_equal(terminal[key], expected, "actual diagnostic terminal." + key)
        expected_execution = {
            "GITHUB_REPOSITORY": "taco-jpg/p196-algorithm", "GITHUB_SHA": diagnostic_run["head_sha"],
            "GITHUB_RUN_ID": str(diagnostic_run["id"]),
            "GITHUB_RUN_ATTEMPT": str(diagnostic_run["run_attempt"]),
            "GITHUB_REF": "refs/heads/" + D.INSPECTION_BRANCH}
        need(terminal["inspection_execution"] == expected_execution,
             "The terminal receipt is not from this authenticated diagnostic execution")
        outcomes = M.decode_json(retained("job-outcomes.json"))
        need(outcomes["schema"] == "p196.original-source-failure-artifact-inspection-outcomes.v1"
             and outcomes["inspection_control_commit"] == diagnostic_run["head_sha"]
             and outcomes["inspection_run_id"] == str(diagnostic_run["id"])
             and outcomes["inspection_run_attempt"] == str(diagnostic_run["run_attempt"])
             and outcomes["original_run_id"] == D.RUN and outcomes["original_run_attempt"] == D.ATTEMPT
             and outcomes["original_job_id"] == D.JOB and outcomes["original_conclusion"] == "failure",
             "Original diagnostic workflow outcomes differ")
        need(outcomes["steps"]["inspect"]["outcome"] == "success"
             and outcomes["steps"]["inspect"]["conclusion"] == "success",
             "Original diagnostic workflow did not record a successful inspector")
        original_members_raw = retained("inspection/original-files-manifest.json")
        original_members = M.decode_json(original_members_raw)
        need(original_members["schema"] == "p196.original-restoration-failure-artifact-members.v1"
             and original_members["artifact_id"] == D.ARTIFACT
             and original_members["zip_bytes"] == D.ZIP_BYTES and original_members["zip_sha256"] == D.ZIP_SHA256
             and original_members["native_acceptance"] == "NOT_CLAIMED"
             and type(original_members["regular_files"]) is list,
             "The original primary full-member inventory differs")
        original_rows, original_total = {}, 0
        for row in original_members["regular_files"]:
            relative = R.workspace_path(row["path"])
            need(relative not in original_rows, "Duplicate original primary member")
            original_rows[relative] = pin(row, D.MAX_EXPANDED_BYTES)
            nested = diagnostic_prefix + "inspection/original-files/" + relative
            need(nested in rows and rows[nested] == original_rows[relative],
                 "Retained original member is absent or differs in the current verified wrapper")
            original_total += original_rows[relative]["bytes"]
        original_prefix = diagnostic_prefix + "inspection/original-files/"
        need({name[len(original_prefix):] for name in rows if name.startswith(original_prefix)} == set(original_rows)
             and type(original_members["regular_file_count"]) is int
             and original_members["regular_file_count"] == len(original_rows) <= D.MAX_FILES
             and original_members["expanded_bytes"] == original_total <= D.MAX_EXPANDED_BYTES
             and terminal["retained_original_files"] == original_members["regular_files"],
             "Complete original primary member accounting differs")
        original_zip_row = rows[diagnostic_prefix + "inspection/original-artifact.zip"]
        need(original_zip_row["bytes"] == D.ZIP_BYTES and original_zip_row["sha256"] == D.ZIP_SHA256,
             "The retained original primary ZIP identity differs")
        streamed = terminal["streamed_original_zip_custody"]
        need(streamed["path"] == "original-artifact.zip" and streamed["expected_bytes"] == D.ZIP_BYTES
             and streamed["expected_sha256"] == D.ZIP_SHA256 and streamed["network_bytes_observed"] == D.ZIP_BYTES
             and streamed["complete_readback_verified"] is True and streamed["published"] is True
             and pin(streamed["observed"], D.ZIP_BYTES) == original_zip_row,
             "Original once-only primary acquisition custody differs")
        original_provider, original_provider_raw, original_provider_pins = {}, {}, {}
        routes = {
            "original-attempt": "/actions/runs/%d/attempts/%d" % (D.RUN, D.ATTEMPT),
            "original-attempt-jobs": "/actions/runs/%d/attempts/%d/jobs?per_page=100" % (D.RUN, D.ATTEMPT),
            "original-controller": "/git/commits/" + D.CONTROL,
            "original-artifact": "/actions/artifacts/%d" % D.ARTIFACT}

        class RetainedProvider:
            # Exact reviewed metadata predicates only; no diagnostic API/download/inspect/main call.
            files = original_members["regular_files"]

            def api_json(self, label, route):
                need(label in routes and route == routes[label], "Unexpected original provider selector")
                relative = "inspection/provider/" + label + ".json"
                raw = retained(relative, D.MAX_API_BYTES)
                original_provider[label] = M.decode_json(raw)
                original_provider_raw[label] = raw.decode("utf-8")
                original_provider_pins[label] = diagnostic_pins[relative]
                return original_provider[label]

            def member(self, name):
                need(name in original_rows and name != D.LARGE_MEMBER, "Unexpected bounded original context member")
                return retained("inspection/original-files/" + name, D.MAX_FILE_BYTES)

            def remaining(self):
                return None  # The unchanged binder signal deadline remains active.

        held = RetainedProvider()
        observed_provider = D.Inspector.provider_bindings(held)
        need(observed_provider == terminal["provider_binding"], "Original failed-parent provider binding differs")
        observed_context = D.Inspector.original_context(held)
        need(observed_context == terminal["original_context"], "Original failed-parent context differs")
        run = original_provider["original-attempt"]
        job = original_provider["original-attempt-jobs"]["jobs"][0]
        artifact = original_provider["original-artifact"]
        steps = [step for step in job["steps"] if step.get("name") == EXPORT_STEP]
        need(len(steps) == 1 and steps[0]["status"] == "completed" and steps[0]["conclusion"] == "success",
             "The genuine original exporter step is not successful")
        need(run["conclusion"] == job["conclusion"] == "failure",
             "The original failed91fb status must remain unchanged")
        prefix = original_prefix + "checkpoint/"
        inputs, selected_raw = {}, {}
        for role, relative in CHECKPOINT_FILES.items():
            member = "checkpoint/" + relative
            need(member in original_rows, "The genuine original checkpoint member is absent")
            selected_raw[role] = retained("inspection/original-files/" + member,
                                          R.MAX_ARCHIVE if role == "archive" else MAX_METADATA,
                                          role != "archive")
            inputs[role] = diagnostic_pins["inspection/original-files/" + member]
        need(pin(inputs["archive"], R.MAX_ARCHIVE) == D.LARGE_MEMBER_PIN,
             "The exact original91fb workspace archive differs")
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
        workspace = terminal["original_workspace_receipts"]
        need(workspace["schema"] == "p196.original91fb-selected-workspace-receipts.v1"
             and workspace["status"] == "COMPLETE_ORIGINAL_RECEIPT_CUSTODY_NOT_ACCEPTANCE"
             and workspace["original_run_conclusion"] == "failure"
             and workspace["native_acceptance"] == "NOT_CLAIMED"
             and workspace["selected_original_count"] == 3
             and workspace["verified_original_metadata_records"] == manifest["member_count"]
             and workspace["archived_code_executed"] is False
             and workspace["unselected_file_body_hashes_recomputed"] is False,
             "Original diagnostic workspace inspection scope differs")
        for field, role in (("workspace_archive", "archive"), ("workspace_manifest", "manifest"),
                            ("workspace_export_receipt", "export_receipt")):
            need(pin(workspace[field], R.MAX_ARCHIVE) == pin(inputs[role], R.MAX_ARCHIVE),
                 "Original diagnostic selected workspace identity differs")
        write("diagnostic-extracted-members.json", members_raw)
        write("original-primary-members.json", original_members_raw)
        write("original-diagnostic-terminal.json", terminal_raw)
        write("original-workspace-members.json", selected_raw["manifest"])
        write("original-export-receipt.json", selected_raw["export_receipt"])
        bound = {
            "repository": run["repository"]["full_name"], "job": job["name"],
            "run_status": run["status"], "exporter_step_conclusion": steps[0]["conclusion"],
            "authenticated_acquisition": True, "safe_extraction": True,
            "workspace_archive_sha256": inputs["archive"]["sha256"],
            "workspace_manifest_sha256": inputs["manifest"]["sha256"],
            "export_receipt_sha256": inputs["export_receipt"]["sha256"],
            "run_id": run["id"], "run_attempt": run["run_attempt"],
            "controller_commit": run["head_sha"], "job_id": job["id"],
            "artifact_id": artifact["id"], "artifact_bytes": original_zip_row["bytes"],
            "artifact_sha256": original_zip_row["sha256"]}
        derived = {
            "schema": "p196.retained-diagnostic-source-workspace-derived-custody.v1",
            "derived_custody_not_original_receipt": True,
            "bindings": bound, "observed_intake_source": q["intake_source"],
            "diagnostic_source": q["diagnostic_source"],
            "root_approved_source_controller": q["source_export_controller"],
            "actual_diagnostic_controller": q["diagnostic_controller"],
            "actual_diagnostic_intake_receipt": q["intake_receipt"],
            "actual_diagnostic_intake_request": q["intake_request"],
            "actual_diagnostic_intake_receipt_complete_utf8": intake_receipt_raw.decode("utf-8"),
            "actual_diagnostic_intake_request_complete_utf8": intake_request_raw.decode("utf-8"),
            "diagnostic_provider_files": provider_pins, "diagnostic_provider_complete_utf8": provider_raw,
            "diagnostic_artifact_record": item,
            "diagnostic_extraction_manifest": extracted_descriptor,
            "actual_diagnostic_prefix": diagnostic_prefix,
            "original_diagnostic_terminal": diagnostic_pins["inspection/inspection-receipt.json"],
            "original_diagnostic_terminal_complete_utf8": terminal_raw.decode("utf-8"),
            "original_provider_files": original_provider_pins,
            "original_provider_complete_utf8": original_provider_raw,
            "original_run_conclusion": run["conclusion"], "original_job_conclusion": job["conclusion"],
            "actual_successful_exporter_step": steps[0],
            "original_primary_member_inventory": diagnostic_pins["inspection/original-files-manifest.json"],
            "original_primary_member_count": len(original_rows),
            "actual_checkpoint_prefix": prefix, "selected_original_checkpoint_files": inputs,
            "original_export_receipt_complete_utf8": selected_raw["export_receipt"].decode("utf-8"),
            "original_primary_zip_custody": {
                "path": str(diagnostic_root / "inspection/original-artifact.zip"), **original_zip_row,
                "verification": "Genuine once-only diagnostic acquisition and complete current wrapper extraction are cross-bound. This binder does not reacquire or rehash the entire original primary ZIP."},
            "retained_diagnostic_wrapper_custody": {
                "path": str(folder / "original-artifact.zip"), **wrapper_zip,
                "verification": "Exact authenticated completed wrapper intake digest and safe extraction reused."},
            "whole_original_source_run_and_job_success_required": False,
            "failed_original_parent_is_preserved_not_accepted": True,
            "whole_diagnostic_run_and_job_success_required": True,
            "diagnostic_is_not_the_source_exporter": True,
            "other_artifact_scope": "Only retained diagnostic custody of the exact failed91fb primary export; no native artifact or acceptance.",
            "metadata_predicates_reused": [
                "89d3 Inspector.provider_bindings with fixed retained provider records",
                "89d3 Inspector.original_context with fixed retained original members"],
            "diagnostic_entrypoint_executed": False, "diagnostic_api_or_download_executed": False,
            "workspace_restoration_executed": False, "native_verification_executed": False,
            "original_primary_reacquired": False, "original_receipts_recreated": False}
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
            actual_diagnostic_intake_receipt=q["intake_receipt"], actual_diagnostic_intake_request=q["intake_request"],
            diagnostic_provider_files=provider_pins, diagnostic_extraction_manifest=extracted_descriptor,
            original_provider_files=original_provider_pins,
            original_primary_member_inventory=diagnostic_pins["inspection/original-files-manifest.json"],
            original_diagnostic_terminal=diagnostic_pins["inspection/inspection-receipt.json"],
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
            original_primary_reacquired=False, original_run_success_claimed=False,
            diagnostic_is_not_the_source_exporter=True, native_acceptance=None, main_publication=None)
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
