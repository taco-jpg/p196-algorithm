#!/usr/bin/env python3
"""Inactive retained302 continuation. Local source only; no archive downloader."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import sys
import time

HERE = Path(__file__).resolve().parent
SPEC_GIT = "38e28ad03aec5b47642ab1ced6e25f57e46457bf"
EXPORTER_GIT = "690777b2d99c3ea6284581dbe5f4f1c423d58e91"
LIVE = object()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def git_identity(raw):
    return hashlib.sha1(("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest()


def load_exact(path, pin, name):
    require(path.is_file() and not path.is_symlink(), "Missing exact local source")
    raw = path.read_bytes()
    require(git_identity(raw) == pin, "Local source identity differs: " + name)
    info = importlib.util.spec_from_file_location(name, path)
    require(info is not None and info.loader is not None, "Cannot load exact source")
    module = importlib.util.module_from_spec(info)
    info.loader.exec_module(module)
    return module


def load_spec():
    path = HERE / "continuation-spec.json"
    require(path.is_file() and not path.is_symlink(), "Missing continuation specification")
    raw = path.read_bytes()
    require(len(raw) <= 1024 * 1024 and git_identity(raw) == SPEC_GIT,
            "Continuation specification identity differs")
    spec = json.loads(raw.decode("utf-8", errors="strict"))
    require(spec["schema"] == "p196-original18-retained302-continuation-spec-v1", "Wrong specification")
    return spec, raw


def byte_view(record):
    return {"bytes": record["bytes"], "sha256": record["sha256"],
            "git_blob": record.get("git_blob", record.get("computed_git_blob"))}


def checked_current_binding(g, spec, scope):
    require(spec["state"] == "ROOT_BOUND_FOR_VALIDATED302_CONTINUATION",
            "Inactive: original302 validation and the stage12 diagnostic decision remain unresolved")
    unresolved = spec["unresolved"]
    for field in ("root_original302_validation_record", "stage12_diagnostic_review",
                  "reviewed_source_decision", "current_host_contract", "host_collection_and_upload_binding"):
        require(unresolved[field] is not None, "Unresolved original or host authority: " + field)
    decision = unresolved["reviewed_source_decision"]
    require(decision["selected_source_git_blob"] == scope["targets"][1]["git_blob"]
            and decision["full_public_statements_and_audits_unchanged"] is True,
            "The failed source lacks its reviewed diagnostic-based selection")
    raw = (HERE / "run-binding.json").read_bytes()
    require(len(raw) <= 1024 * 1024, "Unbounded current binding")
    b = g.load_json(raw, "actual continuation binding")
    require(b["schema"] == "p196-original18-standalone-root-binding-v1"
            and b["state"] == "ROOT_BOUND_FOR_STANDALONE_RUN"
            and b["supplier_mode"] == "RETAIN_VALIDATED_ORIGINAL302_PREFIX",
            "Wrong continuation binding or supplier mode")
    for field in ("source_commit", "base_commit", "root_input_review"):
        require(isinstance(b[field], str) and re.fullmatch("[0-9a-f]{40}", b[field]),
                "Unbound current " + field)
    require(type(b["run_id"]) is int and b["run_id"] > 0
            and type(b["job_id"]) is int and b["job_id"] > 0 and b["attempt"] == 1,
            "Unbound current execution identity")
    require(os.environ.get("GITHUB_REPOSITORY") == spec["repository"]
            and os.environ.get("GITHUB_SHA") == b["source_commit"]
            and os.environ.get("GITHUB_RUN_ID") == str(b["run_id"])
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
            "Current hosted executor identity differs")
    origin = b["input_origin"]
    require(origin["kind"] == "ROOT_VERIFIED_CHILD_CARRIER"
            and origin["artifact_id"] == spec["original302"]["artifact"]["id"]
            and origin["record_git_blob"] == unresolved["root_original302_validation_record"],
            "Original302 local input authority differs")
    extra = b["continuation302"]
    job_path = Path(extra["current_jobs_metadata_path"])
    g.root_directory(str(job_path.parent))
    job_record, job_raw = g.file_record(job_path, spec["limits"]["small_input_bytes"], True)
    g.require_identity(job_record, extra["current_jobs_metadata_record"], "actual current jobs metadata")
    jobs = g.load_json(job_raw, "actual current jobs metadata")
    require(type(jobs) is dict and jobs.get("total_count") == 1
            and type(jobs.get("jobs")) is list and len(jobs["jobs"]) == 1,
            "Current attempt lacks its sole actual job")
    job = jobs["jobs"][0]
    host = unresolved["current_host_contract"]
    require(job["id"] == b["job_id"] and job["run_id"] == b["run_id"]
            and job["head_sha"] == b["source_commit"] and job["head_branch"] == spec["branch"]
            and job["workflow_name"] == host["workflow_name"] and job["name"] == host["job_name"]
            and job["status"] == "in_progress"
            and job["url"] == "https://api.github.com/repos/" + spec["repository"] +
                "/actions/jobs/" + str(b["job_id"]),
            "Current workflow, numeric job or source binding differs")
    return b, raw, (str(job_path), job_record)


def validate_materialized_original(g, spec, scope, binding, protected, tick):
    """Validate already held files; acquisition and extraction are upstream obligations."""
    p = spec["original302"]
    root = g.root_directory(binding["continuation302"]["original_root"])
    started = time.monotonic()

    def check_time():
        tick()
        require(time.monotonic() - started < spec["limits"]["parent_validation_wall_seconds"],
                "Original302 local validation deadline exhausted")

    def read(member, expected=None):
        check_time()
        path = g.regular_path(root, member)
        limit = expected["bytes"] if expected is not None else spec["limits"]["small_input_bytes"]
        rec, raw = g.file_record(path, limit, True)
        if expected is not None:
            g.require_identity(rec, expected, "original302 " + member)
        protected[str(path)] = rec
        return g.load_json(raw, member), raw, rec

    host, host_raw, host_record = read(p["host_binding"]["member"], p["host_binding"])
    require(host["schema"] == p["host_binding_schema"]
            and host["status"] == "COMPLETE_CUSTODY_INVENTORY"
            and host["repository"] == spec["repository"] and host["source_commit"] == p["source_commit"]
            and str(host["run_id"]) == str(p["run_id"]) and str(host["attempt"]) == "1"
            and host["host_spec_git_blob"] == p["host_spec_git_blob"],
            "Original302 host source or custody identity differs")
    require(host["copied_files"] == p["payload_files"] == len(host["files"])
            and host["inventory_complete"] is True and host["custody_errors"] == []
            and host["unverified_diagnostic_files"] == {}
            and host["child_directory_relocated_once"] is True
            and host["fallback_child_upload_required"] is False,
            "Original302 full custody is incomplete")
    require(host["runtime_original_identity_verified"] is True
            and host["child295_original_identity_verified"] is True
            and host["runtime_original_archive_member"] == p["retained_runtime_zip"]
            and host["child295_original_archive_member"] == p["retained_original295_zip"]
            and host["whole_nested_original291_and_older_remain_inside295"] is True
            and host["original291_provider_requests"] == 0
            and host["native_acceptance_claimed_by_collector"] is False
            and host["observed_child_acceptance_present"] is False,
            "Original302 historical custody or failed-attempt boundary differs")
    expected_members = set(host["files"]) | {p["host_binding"]["member"]}
    actual_members = set()
    for directory, dirs, names in os.walk(root, followlinks=False):
        for name in [*dirs, *names]:
            check_time()
            path = Path(directory) / name
            require(not path.is_symlink(), "Original302 materialization contains a symlink")
            if path.is_file():
                actual_members.add(path.relative_to(root).as_posix())
            else:
                require(path.is_dir(), "Original302 materialization contains a special file")
    require(actual_members == expected_members and len(actual_members) == p["regular_files_including_binding"],
            "Original302 complete materialized member set differs")
    total = 0
    nonarchive = 0
    for member, expected in sorted(host["files"].items()):
        check_time()
        path = g.regular_path(root, member)
        maximum = expected["bytes"]
        require(type(maximum) is int and 0 <= maximum <= spec["limits"]["parent_total_file_bytes"],
                "Unbounded original302 member")
        rec = g.file_record(path, maximum)
        g.require_identity(rec, expected, member)
        protected[str(path)] = rec
        total += rec["bytes"]
        if member not in (p["retained_runtime_zip"], p["retained_original295_zip"]):
            nonarchive += rec["bytes"]
        require(total <= spec["limits"]["parent_total_file_bytes"]
                and nonarchive <= spec["limits"]["parent_nonarchive_bytes"], "Original302 byte bound exceeded")
    require(host["files"][p["retained_runtime_zip"]]["sha256"] == p["original_runtime_zip_sha256"],
            "Retained exact R95 archive differs")
    g.require_identity(protected[str(g.regular_path(root, p["retained_original295_zip"]))],
                       p["original295_zip"], "retained whole original295")
    ledger = p["current295_ledger"]
    g.require_identity(protected[str(g.regular_path(root, ledger["member"]))],
                       ledger["record"], "whole genuine16516-byte current295 ledger")
    attempt, _, _ = read(p["attempt_record"]["member"], p["attempt_record"])
    require(attempt["schema"] == "p196-original18-standalone-attempt-result-v1"
            and attempt["status"] == "FAILED_NO_FULL_ACCEPTANCE"
            and attempt["last_started_stage"] == "12-compile"
            and attempt["canonical_ledger_written"] is False
            and attempt["partial_objects_are_not_acceptance"] is True
            and attempt["accepted_new_modules"] == [p["accepted_row_identification_module"]]
            and attempt["validated_infrastructure_modules"] == p["validated_infrastructure_modules"],
            "Original302 attempt scope differs")
    require(len(attempt["completed_stage_records"]) == 12, "Original302 stage count differs")
    original_scope, _, _ = read(p["original_scope_member"], p["frozen_standalone_scope"])
    old_binding, _, _ = read(p["original_binding_member"])
    for key in ("source_commit", "run_id", "job_id", "attempt"):
        require(old_binding[key] == p[key], "Original standalone binding differs: " + key)
    require(old_binding["supplier_mode"] == "REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES",
            "Original infrastructure execution mode differs")
    frozen_path = g.regular_path(root, p["original_standalone_controller_member"])
    g.require_identity(protected[str(frozen_path)], p["frozen_standalone_controller"],
                       "original frozen standalone source")
    rows = {r["module"]: r for r in [*original_scope["infrastructure"], *original_scope["targets"]]}
    old_context = str(Path(old_binding["runtime_root"]).parent / "p196-original18-standalone" / "context")
    require(original_scope["runtime"] == scope["runtime"] and original_scope["limits"] == scope["limits"],
            "Original/current runtime or native limits differ")
    records, observed = {}, {}
    previous_after = None

    for index, expected in enumerate(p["successful_stages"]):
        check_time()
        descriptor = attempt["completed_stage_records"][index]
        require(all(descriptor[k] == expected[k] for k in ("name", "kind", "module", "classification", "status")),
                "Original successful stage descriptor differs")
        require(byte_view(descriptor["record"]) == expected["record"], "Original successful receipt pin differs")
        name, module, kind = expected["name"], expected["module"], expected["kind"]
        row = rows[module]
        prefix = p["child_evidence_prefix"]
        native, _, _ = read(prefix + "stage-results/" + name + ".json", expected["record"])
        process, _, _ = read(prefix + "stages/" + name + "/process-result.json")
        started_record, _, _ = read(prefix + "stages/" + name + "/started.json")
        inputs, _, _ = read(prefix + "stage-inputs/" + name + ".json")
        require(native["schema"] == "p196-original18-native-stage-v1" and native["status"] == "PASS"
                and native["module"] == module and native["kind"] == kind
                and native["classification"] == expected["classification"]
                and native["process"] == process and native["error"] is None
                and native["canonical_replay_key"] is None and native["ledger_written"] is False
                and native["trace_synthesized"] is False, "Original native receipt semantics differ")
        require(process["schema"] == "p196-original18-owned-stage-result-v1"
                and process["status"] == "PASS" and process["returncode"] == 0
                and process["timed_out"] is False and process["interrupted_signal"] is None
                and process["stream_limit_exceeded"] is False and process["raw_streams_complete"] is True
                and process["residual_group_after_leader_exit"] is False
                and process["cleanup_error"] is None and process["failure"] is None
                and process["warning_seen"] is False and process["source_commit"] == p["source_commit"]
                and process["virtual_memory_bytes"] == scope["limits"]["virtual_memory_bytes"]
                and process["default_stack_unchanged"] is True and len(process["cpu_affinity"]) == 1,
                "Original stage process or resource outcome differs")
        require(process["cwd"] == old_context and process["environment"]["LEAN_PATH"] == old_context
                and process["environment"]["LEAN_NUM_THREADS"] == "1"
                and process["environment"]["KERNEL_REPLAY_JOBS"] == "1"
                and process["environment"]["KERNEL_REPLAY_BATCH_SIZE"] == "1",
                "Original context or single-thread environment differs")
        require(all(process[k] == v for k, v in started_record.items() if k not in ("schema", "status"))
                and started_record["schema"] == "p196-original18-owned-stage-start-v1"
                and started_record["status"] == "STARTED", "Original started/process join differs")
        old_lean = str(Path(old_binding["runtime_root"]) / original_scope["runtime"]["lean_relative_path"])
        old_checker = str(Path(old_binding["runtime_root"]) / original_scope["runtime"]["checker_relative_path"])
        if kind == "compile":
            command = [old_lean, *g.FLAGS, "--root=" + old_context, "-o",
                       row["context_object"], row["context_source"]]
        elif kind == "replay":
            command = [old_checker, "-v", module]
        else:
            command = [old_lean, *g.FLAGS, "--root=" + old_context, row["context_audit"]]
        require(native["command"] == process["command"] == command,
                "Original exact stage command differs")
        before, after = native["context_before"], native["context_after"]
        require(type(before) is dict and type(after) is dict
                and all(after[k] == v for k, v in before.items()),
                "Original existing context changed")
        if previous_after is not None:
            require(before == previous_after, "Original same-object stage continuity differs")
        if kind == "compile":
            require(set(after) == set(before) | {row["context_object"]}
                    and row["context_object"] not in before, "Original compile object boundary differs")
        else:
            require(after == before, "Original replay/audit context changed")
        require(inputs["context_before"] == before
                and inputs["source"] == before[row["context_source"]]
                and inputs["module"] == module and inputs["classification"] == expected["classification"]
                and inputs["direct_dependency_objects"] == native["direct_dependency_objects"],
                "Original full stage-input join differs")
        imports = row["imports"] if "imports" in row else row["source"]["imports"]
        require(set(native["direct_dependency_objects"]) == set(imports),
                "Original direct dependency list differs")
        for dep, rec in native["direct_dependency_objects"].items():
            if dep != "Std":
                require(rec == before[dep.replace(".", "/") + ".olean"],
                        "Original imported object identity differs")
        raw_streams = []
        for stream in ("stdout", "stderr"):
            member = prefix + "stages/" + name + "/" + stream + ".bin"
            path = g.regular_path(root, member)
            rec, raw = g.file_record(path, scope["limits"]["per_stream_bytes"], True)
            g.require_identity(rec, process[stream], "original raw " + member)
            require(byte_view(rec) == byte_view(host["files"][member]), "Original raw stream custody differs")
            raw_streams.append(raw)
        if kind in ("compile", "audit"):
            endpoints = row["source_axiom_endpoints"] if kind == "compile" else [
                x["endpoint"] for x in row["full_statements"]]
            axioms = g.observed_axioms(raw_streams[0] + b"\n" + raw_streams[1],
                                      endpoints, scope["allowed_axioms"])
            require(axioms == native["observed_axioms"], "Original actual axiom observations differ")
            observed[(module, kind)] = axioms
        else:
            require(native["observed_axioms"] is None, "Replay receipt invented axiom observations")
        records[name] = native
        previous_after = after
    failed_descriptor = attempt["completed_stage_records"][11]
    require(failed_descriptor["name"] == "12-compile" and failed_descriptor["status"] == "FAILED"
            and failed_descriptor["module"] == p["failed_stage"]["module"]
            and byte_view(failed_descriptor["record"]) == p["failed_stage"]["record"],
            "Original failed stage has been substituted or admitted")
    failed, _, _ = read(p["child_evidence_prefix"] + "stage-results/12-compile.json",
                        p["failed_stage"]["record"])
    require(failed["status"] == "FAILED" and failed["error"] is not None,
            "Original failure was not retained literally")
    compiler, _, _ = read(p["child_evidence_prefix"] + "compiler-before-native.json")
    require(compiler["schema"] == "p196-original18-exact-compiler-observation-v1"
            and compiler["status"] == "EXACT_VERSION_PASSED"
            and compiler["version"] == scope["runtime"]["expected_version"]
            and compiler["stderr_used_for_version"] is False
            and compiler["process"]["status"] == "PASS"
            and compiler["process"]["returncode"] == 0, "Original compiler observation differs")
    stdout_path = g.regular_path(root, p["child_evidence_prefix"] + "stages/compiler-before-native/stdout.bin")
    stdout_rec, stdout_raw = g.file_record(stdout_path, scope["limits"]["per_stream_bytes"], True)
    g.require_identity(stdout_rec, compiler["process"]["stdout"], "original strict compiler stdout")
    require(stdout_raw.decode("utf-8", errors="strict").strip() == scope["runtime"]["expected_version"],
            "Original compiler stdout version differs")
    require(set(attempt["present_output_objects"]) == set(p["retained_output_objects"]),
            "Original partial object set differs")
    for module, pin in p["retained_output_objects"].items():
        require(byte_view(attempt["present_output_objects"][module]) == pin
                and byte_view(previous_after[module.replace(".", "/") + ".olean"]) == pin,
                "Original completed output byte identity differs")
    for row in original_scope["infrastructure"]:
        source_observed = observed[(row["module"], "compile")]
        audit_observed = observed[(row["module"], "audit")]
        require(all(audit_observed[k] == v for k, v in source_observed.items()),
                "Original infrastructure source/full-audit axioms differ")
    rowid = p["accepted_row_identification_module"]
    require(observed[(rowid, "compile")] == observed[(rowid, "audit")],
            "Original RowID source/full-audit axioms differ")
    require(len([x for x in previous_after if x.endswith(".olean")]) == 20,
            "Original retained context does not contain exactly twenty objects")
    check_time()
    return {"token": LIVE, "root": root, "host_binding": host_record,
            "stage_records": records, "observed_axioms": observed,
            "final_prefix_context": previous_after, "attempt": attempt,
            "original_compiler": compiler,
            "current295_ledger": byte_view(host["files"][p["current295_ledger"]["member"]])}

def make_continuation_class(g, exporter_module, spec):
    class Retained302Continuation(g.StandaloneGate):
        def __init__(self, scope, scope_raw, binding, binding_raw, job_observation):
            super().__init__(scope, scope_raw, binding, binding_raw)
            self.protected_inputs[job_observation[0]] = job_observation[1]
            self.raw_exporter = exporter_module.RawStageExporter(g, self.evidence, spec["limits"])
            self.export_errors = []
            self.parent_authority = None
            self.fresh_accepted = {}

        def _export(self, action, primary_error):
            try:
                action()
            except BaseException as error:
                self.export_errors.append({"type": type(error).__name__, "message": str(error)})
                if primary_error is None:
                    raise

        def process(self, name, command, stage_limit):
            failure = None
            try:
                return super().process(name, command, stage_limit)
            except BaseException as error:
                failure = error
                raise
            finally:
                self._export(lambda: self.raw_exporter.process(name), failure)

        def stage(self, number, kind, row, classification):
            require(classification == "NEW_SOURCE" and row["module"] in {
                x["module"] for x in spec["continuation"]["remaining_modules"]},
                "Only the five unfinished targets may enter a new native stage")
            failure = None
            name = str(number).zfill(2) + "-" + kind
            try:
                return super().stage(number, kind, row, classification)
            except BaseException as error:
                failure = error
                raise
            finally:
                self._export(lambda: self.raw_exporter.stage(name), failure)

        def compiler_observation(self, phase):
            failure = None
            try:
                return super().compiler_observation(phase)
            except BaseException as error:
                failure = error
                raise
            finally:
                self._export(lambda: self.raw_exporter.emit("compiler-" + phase + ".json"), failure)

        def prepare(self):
            # The unchanged preparation installs only the fifteen admitted dependency objects.
            # The new mode never takes its historical-object substitution branch.
            super().prepare()
            require(self.mode == "RETAIN_VALIDATED_ORIGINAL302_PREFIX" and len(self.objects) == 15,
                    "Wrong continuation preparation or initial object set")
            authority = validate_materialized_original(g, spec, self.scope, self.binding,
                                                       self.protected_inputs, self.remaining)
            require(authority["token"] is LIVE, "Missing live original302 validation")
            self.parent_authority = authority
            original = spec["original302"]
            old_context = authority["final_prefix_context"]
            retained_names = set(original["retained_output_objects"])
            source_rows = {r["module"]: r for r in self.scope["source_nodes"]}
            for row in self.scope["accepted_dependencies"]:
                relative = row["context_object"]
                require(byte_view(self.objects[row["module"]]) == byte_view(old_context[relative]),
                        "The existing admitted dependency differs from the retained302 context")
            for module in retained_names:
                relative = module.replace(".", "/") + ".olean"
                source_relative = source_rows[module]["context_path"]
                require(byte_view(self.context_fixed[source_relative]) ==
                        byte_view(old_context[source_relative]), "A retained module's source changed")
                old_member = original["child_context_prefix"] + relative
                body = g.read_pinned(authority["root"], old_member,
                                     original["retained_output_objects"][module],
                                     original["retained_output_objects"][module]["bytes"],
                                     self.protected_inputs)
                self.objects[module] = self.install(relative, body)
            require(len(self.objects) == 20, "Retained prefix must give exactly twenty context objects")
            for row in self.scope["infrastructure"]:
                module = row["module"]
                require(byte_view(self.context_fixed[row["context_audit"]]) ==
                        byte_view(old_context[row["context_audit"]]), "Retained infrastructure audit changed")
                self.infra_ready[module] = {
                    "status": "RETAINED_ORIGINAL302_INFRASTRUCTURE_AND_FULL_INTERFACE_PASSED",
                    "source": g.source_pin(row["source"]), "object": self.objects[module],
                    "observed_axioms": authority["observed_axioms"][(module, "audit")],
                    "new_mathematical_endpoint_credit": 0, "current_compile_stages": 0,
                    "current_replay_stages": 0, "current_audit_stages": 0,
                    "canonical_replay_key": None, "ledger_written": False}
            row = self.scope["targets"][0]
            require(row["module"] == original["accepted_row_identification_module"],
                    "The retained RowIdentification selection differs")
            require(byte_view(self.context_fixed[row["context_audit"]]) ==
                    byte_view(old_context[row["context_audit"]]), "Retained RowIdentification audit changed")
            self.accepted[row["module"]] = {
                "status": "RETAINED_ORIGINAL302_SAME_OBJECT_REPLAY_AND_FULL_INTERFACE_PASSED",
                "source": g.source_pin(row), "object": self.objects[row["module"]],
                "endpoints": row["endpoints"], "full_statements": row["full_statements"],
                "observed_axioms": authority["observed_axioms"][(row["module"], "audit")],
                "current_compile_stages": 0, "current_replay_stages": 0, "current_audit_stages": 0,
                "canonical_replay_key": None, "ledger_written": False, "trace": None}
            self.retained_context = self.context_snapshot()
            self.retained_objects = dict(self.objects)
            g.write_json(self.evidence / "retained302-validation.json", {
                "schema": "p196-original18-retained302-live-prefix-validation-v1",
                "status": "FOUR_INFRASTRUCTURE_AND_ROWID_RETAINED_WITHOUT_REEXECUTION",
                "original_source_commit": original["source_commit"],
                "original_run_id": original["run_id"], "original_job_id": original["job_id"],
                "original_host_binding": authority["host_binding"],
                "original_attempt_record": original["attempt_record"],
                "original_successful_stages": original["successful_stages"],
                "original_failed_stage_preserved": original["failed_stage"],
                "retained_current_object_epoch": self.retained_objects,
                "retained_original295_whole_ledger": authority["current295_ledger"],
                "partial_failed_object_admitted": False,
                "current_compilations": 0, "current_replays": 0,
                "provider_requests_by_component": 0, "canonical_ledger_entries_added": 0})
            self.raw_exporter.emit("retained302-validation.json")
            self.status = "PREPARED_RETAINED302_PREFIX"

        def run(self):
            self.prepare()
            self.compiler_observation("before-native")
            expected = spec["continuation"]["remaining_modules"]
            rows = self.scope["targets"][1:]
            require([r["module"] for r in rows] == [r["module"] for r in expected],
                    "Remaining target order differs")
            for row, chosen in zip(rows, expected):
                require(g.source_pin(row) == chosen["source"]
                        and row["audit"] == chosen["audit"]
                        and row["full_statements"] == chosen["full_statements"],
                        "Remaining source or complete public interface changed")
            number = 11
            for row in rows:
                number += 1
                source_axioms = self.stage(number, "compile", row, "NEW_SOURCE")
                number += 1
                self.stage(number, "replay", row, "NEW_SOURCE")
                number += 1
                imported_axioms = self.stage(number, "audit", row, "NEW_SOURCE")
                require(imported_axioms == source_axioms, "Current source/full-audit axioms differ")
                accepted = {
                    "status": "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED",
                    "source": g.source_pin(row), "object": self.objects[row["module"]],
                    "endpoints": row["endpoints"], "full_statements": row["full_statements"],
                    "observed_axioms": imported_axioms, "canonical_replay_key": None,
                    "ledger_written": False, "trace": None}
                self.accepted[row["module"]] = accepted
                self.fresh_accepted[row["module"]] = accepted
            self.compiler_observation("after-native")
            self.protected_unchanged(full=True)
            final_context = self.context_snapshot()
            require(len(self.fresh_accepted) == 5 and len(self.accepted) == 6
                    and len(self.infra_ready) == 4 and len(self.objects) == 25,
                    "Incomplete retained-prefix plus remaining-target scope")
            require(number == 26 and len(self.stage_records) == 15
                    and all(r["status"] == "PASS" for r in self.stage_records),
                    "Wrong current stage count or failed stage")
            require(all(self.objects[m] == rec for m, rec in self.retained_objects.items()),
                    "A retained object changed in the fresh epoch")
            require(sum(len(r["full_statements"]) for r in rows) == 6
                    and sum(x["explicit_arguments"] for r in rows for x in r["full_statements"]) == 86,
                    "Remaining full caller scope differs")
            require(self.export_errors == [] and not self.raw_exporter.missing_members,
                    "A mandatory native raw export failed or an attempted-stage file is absent")
            self.remaining()
            self.status = "FIVE_REMAINING_MODULES_SIX_FULL_ENDPOINTS_ACCEPTED_WITH_RETAINED302_PREFIX"
            acceptance = {
                "schema": "p196-original18-retained302-continuation-acceptance-v1",
                "status": self.status,
                "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
                "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
                "fresh_modules": self.fresh_accepted,
                "fresh_module_count": 5, "fresh_full_endpoint_count": 6,
                "fresh_explicit_arguments": 86, "fresh_same_object_replays": 5,
                "retained_original302_row_identification": self.accepted[
                    spec["original302"]["accepted_row_identification_module"]],
                "retained_infrastructure": self.infra_ready,
                "retained_prefix_recompilations": 0, "retained_prefix_replays": 0,
                "retained_prefix_imported_audit_reruns": 0,
                "original_successful_stage_records": spec["original302"]["successful_stages"],
                "current_stage_records": self.stage_records,
                "compiler_observations": self.compiler_records,
                "current_object_epoch_before": self.retained_objects,
                "current_object_epoch_after": self.objects, "final_context_records": final_context,
                "whole_original302_archive": self.carrier_record,
                "whole_original295_and_R95_archives_retained_inside302": True,
                "whole_genuine_current295_ledger": self.parent_authority["current295_ledger"],
                "whole_genuine_ledger_unchanged": True, "canonical_ledger_entries_added": 0,
                "provider_requests_by_component": 0, "trace_synthesized": False,
                "infrastructure_new_mathematical_credit": 0,
                "raw_native_file_exports": dict(self.raw_exporter.completed),
                "aggregate_wall_seconds": time.monotonic() - self.started}
            g.write_json(self.evidence / "continuation-acceptance.json", acceptance)
            self.raw_exporter.emit("continuation-acceptance.json")
            self.remaining()
            return acceptance

        def close_receipt(self, failure):
            partial = {}
            for row in [*self.scope["infrastructure"], *self.scope["targets"]]:
                path = self.context / g.safe_relative(row["context_object"])
                if path.exists() and path.is_file() and not path.is_symlink():
                    partial[row["module"]] = g.file_record(path)
            result = {
                "schema": "p196-original18-retained302-attempt-result-v1",
                "status": self.status if failure is None else "FAILED_NO_NEW_FULL_ACCEPTANCE",
                "failure": failure, "last_started_stage": self.current_stage,
                "current_stage_records": self.stage_records,
                "fresh_accepted_modules": sorted(self.fresh_accepted),
                "retained_original302_row_identification": spec["original302"]["accepted_row_identification_module"]
                    if self.parent_authority is not None else None,
                "retained_original302_infrastructure": sorted(self.infra_ready),
                "present_output_objects": partial, "partial_objects_are_not_acceptance": True,
                "raw_export_errors": self.export_errors,
                "provider_requests_by_component": 0, "canonical_ledger_written": False,
                "aggregate_wall_seconds": time.monotonic() - self.started}
            g.write_json(self.evidence / "attempt-result.json", result)
            print("ORIGINAL18_CONTINUATION_ATTEMPT " + json.dumps(result), flush=True)
    return Retained302Continuation


def main():
    spec, spec_raw = load_spec()
    command = sys.argv[1] if len(sys.argv) > 1 else "plan"
    if command == "plan":
        print(json.dumps({"state": spec["state"], "fresh_scope": spec["continuation"]["fresh_counts"],
                          "unresolved": spec["unresolved"], "native_ready": False}, sort_keys=True))
        return
    require(command in ("run", "collect-raw"), "Unknown continuation command")
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    frozen = workspace / spec["frozen_standalone"]["publication_directory"]
    g = load_exact(frozen / "standalone_gate.py", spec["frozen_standalone"]["controller"]["git_blob"],
                   "original18_frozen_standalone")
    exporter = load_exact(HERE / "export_stage_bytes.py", EXPORTER_GIT, "original18_raw_stage_export")
    if command == "collect-raw":
        root = g.root_directory(os.environ["RUNNER_TEMP"])
        evidence = root / g.WORK_NAME / "evidence"
        if evidence.exists():
            g.root_directory(str(evidence))
            report = exporter.RawStageExporter(g, evidence, spec["limits"]).collect_existing()
            print("ORIGINAL18_NATIVE_RAW_SUMMARY " + json.dumps(report, sort_keys=True), flush=True)
        return
    scope, scope_raw = g.load_scope()
    g.require_identity(g.byte_identity(scope_raw), spec["frozen_standalone"]["scope"], "selected whole scope")
    binding, binding_raw, job = checked_current_binding(g, spec, scope)
    custody = binding["whole_current_carrier_custody"]
    parent = spec["original302"]["artifact"]
    require(custody["artifact_id"] == parent["id"] and custody["bytes"] == parent["bytes"]
            and custody["sha256"] == parent["sha256"], "Whole original302 archive binding differs")
    Gate = make_continuation_class(g, exporter, spec)
    gate = Gate(scope, scope_raw, binding, binding_raw, job)
    g.write_new(gate.evidence / "continuation-spec.original.json", spec_raw)
    failure = None
    try:
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        try:
            gate.close_receipt(failure)
        finally:
            try:
                report = gate.raw_exporter.collect_existing()
                print("ORIGINAL18_NATIVE_RAW_SUMMARY " + json.dumps(report, sort_keys=True), flush=True)
            except BaseException as error:
                print("ORIGINAL18_NATIVE_RAW_EXPORT_FAILURE " + json.dumps({
                    "type": type(error).__name__, "message": str(error),
                    "full_originals_remain_in_artifact": True}), flush=True)
                if failure is None:
                    failure = {"type": type(error).__name__, "message": str(error)}
    if failure is not None:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
