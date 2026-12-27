#!/usr/bin/env python3
"""Retain the actual311 completed triple; execute only stages15--26."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import sys
import time

HERE = Path(__file__).resolve().parent
SPEC_GIT = "7f01cf019dc49d6c3ab4dc49012be5e862d91fd2"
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
    require(spec["schema"] == "p196-original18-retained311-continuation-spec-v1", "Wrong specification")
    return spec, raw


def byte_view(record):
    return {"bytes": record["bytes"], "sha256": record["sha256"],
            "git_blob": record.get("git_blob", record.get("computed_git_blob"))}


def checked_current_binding(g, spec, scope, binding_raw, host_spec):
    require(spec["state"] == "ROOT_BOUND_FOR_VALIDATED311_CONTINUATION",
            "Inactive: genuine stage12 decision and carrier review are not bound")
    choice = host_spec["source_decision"]
    parent = host_spec["parent"]
    require(choice is not None and parent["root_diagnostic_review"] is not None
            and parent["root_partial_admission"] is not None,
            "Missing source or actual diagnostic authority")
    require(choice["selected_source"] == g.source_pin(scope["targets"][2])
            and choice["full_public_statements_and_audits_unchanged"] is True,
            "Wrong reviewed failed-source selection")
    b = g.load_json(binding_raw, "actual continuation binding")
    require(b["schema"] == "p196-original18-standalone-root-binding-v1"
            and b["state"] == "ROOT_BOUND_FOR_STANDALONE_RUN"
            and b["supplier_mode"] == "RETAIN_VALIDATED_ORIGINAL302_PREFIX",
            "Wrong continuation binding")
    for key in ("source_commit", "base_commit", "root_input_review"):
        require(type(b[key]) is str and re.fullmatch("[0-9a-f]{40}", b[key]),
                "Unbound current " + key)
    require(type(b["run_id"]) is int and b["run_id"] > 0
            and type(b["job_id"]) is int and b["job_id"] > 0 and b["attempt"] == 1,
            "Unbound actual execution identity")
    require(os.environ.get("GITHUB_REPOSITORY") == host_spec["repository"]
            and os.environ.get("GITHUB_SHA") == b["source_commit"]
            and os.environ.get("GITHUB_RUN_ID") == str(b["run_id"])
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
            "Wrong current executor")
    require(b["input_origin"] == {
        "kind": "ROOT_VERIFIED_CHILD_CARRIER",
        "artifact_id": parent["artifact"]["id"],
        "record_git_blob": parent["root_partial_admission"]},
        "Wrong new diagnostic carrier authority")
    custody = b["whole_current_carrier_custody"]
    require(custody["artifact_id"] == parent["artifact"]["id"]
            and custody["bytes"] == parent["artifact"]["bytes"]
            and custody["sha256"] == parent["artifact"]["sha256"],
            "Current whole carrier does not match the bound diagnostic artifact")
    require(b["continuation302"]["historical_original302_artifact_id"] ==
            spec["original302"]["artifact"]["id"],
            "Original302 authority was confused with the new carrier")
    require(b["continuation311"]["source_commit"] == spec["original311"]["source_commit"]
            and b["continuation311"]["root_partial_admission"] == parent["root_partial_admission"]
            and b["continuation311"]["historical295_record_is_not_a_new_payload_read"] is True
            and g.root_directory(b["continuation311"]["parent_root"]) ==
                g.root_directory(str(Path(custody["root"]) / host_spec["paths"]["diagnostic_directory"])),
            "Wrong owned retained311 view or partial-admission authority")
    job_path = Path(b["continuation302"]["current_jobs_metadata_path"])
    g.root_directory(str(job_path.parent))
    rec, raw = g.file_record(job_path, spec["limits"]["small_input_bytes"], True)
    g.require_identity(rec, b["continuation302"]["current_jobs_metadata_record"],
                       "actual current jobs metadata")
    data = g.load_json(raw, "actual current jobs metadata")
    require(type(data.get("total_count")) is int and data["total_count"] == 1
            and type(data.get("jobs")) is list and len(data["jobs"]) == 1,
            "Wrong current jobs response")
    job, w = data["jobs"][0], host_spec["workflow"]
    require(job["id"] == b["job_id"] and job["run_id"] == b["run_id"]
            and job["head_sha"] == b["source_commit"] and job["head_branch"] == host_spec["branch"]
            and job["workflow_name"] == w["name"] and job["name"] == w["job_name"]
            and job["status"] == "in_progress"
            and job["url"] == "https://api.github.com/repos/" + host_spec["repository"] +
                "/actions/jobs/" + str(b["job_id"]),
            "Current job/source/workflow differs")
    return b, (str(job_path), rec)


def validate_retained311(g, spec, scope, binding, protected, tick, parent_files):
    """Admit only completed stages12--14 from the authenticated failed311."""
    p = spec["original311"]
    root = g.root_directory(binding["continuation311"]["parent_root"])
    started = time.monotonic()

    def check_time():
        tick()
        require(time.monotonic() - started < spec["limits"]["parent_validation_wall_seconds"],
                "Retained311 validation deadline exhausted")

    def read(member, expected=None):
        check_time()
        require(member in parent_files, "Unbound retained311 member: " + member)
        pin = parent_files[member]
        if expected is not None:
            require(byte_view(pin) == byte_view(expected), "Retained311 selected record differs")
        path = g.regular_path(root, member)
        rec, raw = g.file_record(path, pin["bytes"], True)
        g.require_identity(rec, pin, "retained311 " + member)
        protected[str(path)] = rec
        return g.load_json(raw, member), raw, rec

    host, _, host_record = read(p["binding"]["member"], p["binding"])
    require(host["schema"] == "p196-original18-remaining5-diagnostic-child-custody-v1"
            and host["status"] == "COMPLETE_OUTPUT_INVENTORY"
            and host["source_commit"] == p["source_commit"]
            and str(host["run_id"]) == str(p["run_id"]) and str(host["attempt"]) == "1"
            and host["copied_files"] == p["payload_files"] == len(host["files"])
            and host["custody_errors"] == [] and host["unverified_diagnostic_files"] == {}
            and host["request_counts_known"] is True
            and host["request_counts"] == {"current_job_metadata_requests": 1,
                "parent_archive_endpoint_requests": 1, "parent_storage_transfers": 1}
            and host["whole_current_carrier_verified"] is True
            and host["whole_current_carrier_member"] == p["retained_original306_member"]
            and host["whole_parent_artifact"] == p["historical306_artifact"]
            and host["historical_original302_retained_inside_parent"] is True
            and host["original302_R95_295_291_nested_bytes_preserved"] is True
            and host["child_directory_relocated_once"] is True
            and host["fallback_child_upload_required"] is False
            and host["old302_R95_295_291_endpoint_requests"] == 0
            and host["collector_original_requests"] == 0 and host["collector_native_processes"] == 0
            and host["observed_continuation_acceptance_record"] is None
            and host["native_acceptance_claimed_by_collector"] is False,
            "Retained311 custody or failed-attempt boundary differs")
    require(set(parent_files) == set(host["files"]) | {p["binding"]["member"]}
            and all(byte_view(parent_files[n]) == byte_view(r) for n, r in host["files"].items()),
            "Retained311 member map differs from its authenticated binding")
    prior_scope, _, _ = read(p["scope_member"], p["scope_record"])
    prior_binding, _, _ = read(p["native_binding_member"], p["native_binding_record"])
    require(prior_scope["runtime"] == scope["runtime"] and prior_scope["limits"] == scope["limits"],
            "Retained311 runtime or native limits changed")
    require(prior_binding["supplier_mode"] == "RETAIN_VALIDATED_ORIGINAL302_PREFIX"
            and prior_binding["state"] == "ROOT_BOUND_FOR_STANDALONE_RUN"
            and prior_binding["schema"] == "p196-original18-standalone-root-binding-v1",
            "Wrong historical311 native binding")
    for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
        require(prior_binding[key] == p[key], "Retained311 identity differs: " + key)
    old_whole = prior_binding["whole_current_carrier_custody"]
    require(old_whole["artifact_id"] == p["historical306_artifact"]["id"]
            and old_whole["bytes"] == p["historical306_artifact"]["bytes"]
            and old_whole["sha256"] == p["historical306_artifact"]["sha256"],
            "Retained311 used a different historical306 carrier")
    retained, _, _ = read(p["retained302_validation_member"], p["retained302_validation_record"])
    require(retained["schema"] == "p196-original18-retained302-live-prefix-validation-v1"
            and retained["status"] == "FOUR_INFRASTRUCTURE_AND_ROWID_RETAINED_WITHOUT_REEXECUTION"
            and retained["original_source_commit"] == spec["original302"]["source_commit"]
            and retained["original_run_id"] == spec["original302"]["run_id"]
            and retained["original_job_id"] == spec["original302"]["job_id"]
            and retained["original_successful_stages"] == spec["original302"]["successful_stages"]
            and retained["original_failed_stage_preserved"] == spec["original302"]["failed_stage"]
            and retained["current_compilations"] == retained["current_replays"] ==
                retained["provider_requests_by_component"] == retained["canonical_ledger_entries_added"] == 0
            and retained["partial_failed_object_admitted"] is False,
            "Retained311 original302 prefix authority differs")
    attempt, _, _ = read(p["attempt_member"], p["attempt_record"])
    module = p["accepted_donor_module"]
    require(module == prior_scope["targets"][1]["module"]
            and g.source_pin(prior_scope["targets"][1]) == p["accepted_donor_source"]
            and g.source_pin(scope["targets"][1]) == p["accepted_donor_source"],
            "Accepted donor source changed")
    require(attempt["schema"] == "p196-original18-retained302-attempt-result-v1"
            and attempt["status"] == "FAILED_NO_NEW_FULL_ACCEPTANCE"
            and attempt["last_started_stage"] == "15-compile" and attempt["failure"] is not None
            and attempt["fresh_accepted_modules"] == [module]
            and attempt["retained_original302_row_identification"] ==
                spec["original302"]["accepted_row_identification_module"]
            and attempt["retained_original302_infrastructure"] ==
                sorted(spec["original302"]["validated_infrastructure_modules"])
            and attempt["partial_objects_are_not_acceptance"] is True
            and attempt["canonical_ledger_written"] is False
            and attempt["provider_requests_by_component"] == 0,
            "Retained311 partial acceptance scope differs")
    descriptors = attempt["current_stage_records"]
    require(len(descriptors) == 4 and len(p["successful_stages"]) == 3,
            "Retained311 must have exactly three completed stages and one failure")
    rows = {r["module"]: r for r in prior_scope["targets"]}
    old_context = str(Path(prior_binding["runtime_root"]).parent / g.WORK_NAME / "context")
    records, observed = {}, {}
    previous_after = None
    require([(r["name"], r["kind"], r["module"], r["classification"], r["status"])
             for r in p["successful_stages"]] ==
            [(str(n).zfill(2) + "-" + k, k, module, "NEW_SOURCE", "PASS")
             for n, k in ((12, "compile"), (13, "replay"), (14, "audit"))],
            "Retained311 completed triple selection differs")
    for index, expected in enumerate(p["successful_stages"]):
        check_time()
        descriptor = attempt["current_stage_records"][index]
        require(all(descriptor[k] == expected[k] for k in ("name", "kind", "module", "classification", "status")),
                "Retained311 successful stage descriptor differs")
        require(byte_view(descriptor["record"]) == expected["record"], "Retained311 successful receipt pin differs")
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
                and native["trace_synthesized"] is False, "Retained311 native receipt semantics differ")
        require(process["schema"] == "p196-original18-owned-stage-result-v1"
                and process["status"] == "PASS" and process["returncode"] == 0
                and process["timed_out"] is False and process["interrupted_signal"] is None
                and process["stream_limit_exceeded"] is False and process["raw_streams_complete"] is True
                and process["residual_group_after_leader_exit"] is False
                and process["cleanup_error"] is None and process["failure"] is None
                and process["warning_seen"] is False and process["source_commit"] == p["source_commit"]
                and process["virtual_memory_bytes"] == scope["limits"]["virtual_memory_bytes"]
                and process["default_stack_unchanged"] is True and len(process["cpu_affinity"]) == 1,
                "Retained311 stage process or resource outcome differs")
        require(process["cwd"] == old_context and process["environment"]["LEAN_PATH"] == old_context
                and process["environment"]["LEAN_NUM_THREADS"] == "1"
                and process["environment"]["KERNEL_REPLAY_JOBS"] == "1"
                and process["environment"]["KERNEL_REPLAY_BATCH_SIZE"] == "1",
                "Retained311 context or single-thread environment differs")
        require(all(process[k] == v for k, v in started_record.items() if k not in ("schema", "status"))
                and started_record["schema"] == "p196-original18-owned-stage-start-v1"
                and started_record["status"] == "STARTED", "Retained311 started/process join differs")
        old_lean = str(Path(prior_binding["runtime_root"]) / prior_scope["runtime"]["lean_relative_path"])
        old_checker = str(Path(prior_binding["runtime_root"]) / prior_scope["runtime"]["checker_relative_path"])
        if kind == "compile":
            command = [old_lean, *g.FLAGS, "--root=" + old_context, "-o",
                       row["context_object"], row["context_source"]]
        elif kind == "replay":
            command = [old_checker, "-v", module]
        else:
            command = [old_lean, *g.FLAGS, "--root=" + old_context, row["context_audit"]]
        require(native["command"] == process["command"] == command,
                "Retained311 exact stage command differs")
        before, after = native["context_before"], native["context_after"]
        require(type(before) is dict and type(after) is dict
                and all(after[k] == v for k, v in before.items()),
                "Retained311 existing context changed")
        if previous_after is not None:
            require(before == previous_after, "Retained311 same-object stage continuity differs")
        if kind == "compile":
            require(set(after) == set(before) | {row["context_object"]}
                    and row["context_object"] not in before, "Retained311 compile object boundary differs")
        else:
            require(after == before, "Retained311 replay/audit context changed")
        require(inputs["context_before"] == before
                and inputs["source"] == before[row["context_source"]]
                and inputs["module"] == module and inputs["classification"] == expected["classification"]
                and inputs["direct_dependency_objects"] == native["direct_dependency_objects"],
                "Retained311 full stage-input join differs")
        imports = row["imports"] if "imports" in row else row["source"]["imports"]
        require(set(native["direct_dependency_objects"]) == set(imports),
                "Retained311 direct dependency list differs")
        for dep, rec in native["direct_dependency_objects"].items():
            if dep != "Std":
                require(rec == before[dep.replace(".", "/") + ".olean"],
                        "Retained311 imported object identity differs")
        raw_streams = []
        for stream in ("stdout", "stderr"):
            member = prefix + "stages/" + name + "/" + stream + ".bin"
            path = g.regular_path(root, member)
            rec, raw = g.file_record(path, scope["limits"]["per_stream_bytes"], True)
            g.require_identity(rec, process[stream], "retained311 raw " + member)
            require(byte_view(rec) == byte_view(host["files"][member]), "Retained311 raw stream custody differs")
            protected[str(path)] = rec
            raw_streams.append(raw)
        if kind in ("compile", "audit"):
            endpoints = row["source_axiom_endpoints"] if kind == "compile" else [
                x["endpoint"] for x in row["full_statements"]]
            axioms = g.observed_axioms(raw_streams[0] + b"\n" + raw_streams[1],
                                      endpoints, scope["allowed_axioms"])
            require(axioms == native["observed_axioms"], "Retained311 actual axiom observations differ")
            observed[(module, kind)] = axioms
        else:
            require(native["observed_axioms"] is None, "Replay receipt invented axiom observations")
        records[name] = native
        previous_after = after
    before = records["12-compile"]["context_before"]
    old_objects = retained["retained_current_object_epoch"]
    require(len(old_objects) == 20 and
            {m.replace(".", "/") + ".olean": rec for m, rec in old_objects.items()} ==
            {n: rec for n, rec in before.items() if n.endswith(".olean")},
            "Retained311 did not begin at the genuine20-object epoch")
    require(observed[(module, "compile")] == observed[(module, "audit")],
            "Retained311 source/full-audit axiom mismatch")
    failed = descriptors[3]
    require(all(failed[k] == p["failed_stage"][k] for k in
                ("name", "module", "kind", "classification", "status"))
            and byte_view(failed["record"]) == byte_view(p["failed_stage"]["record"])
            and failed["name"] == "15-compile" and failed["status"] == "FAILED",
            "Retained311 failed stage was substituted or admitted")
    prefix = p["child_evidence_prefix"]
    failure, _, _ = read(prefix + "stage-results/15-compile.json", p["failed_stage"]["record"])
    require(failure["status"] == "FAILED" and failure["error"] is not None,
            "Retained311 failure must remain unsuccessful")
    compiler, _, _ = read(prefix + "compiler-before-native.json", p["compiler_record"])
    require(compiler["schema"] == "p196-original18-exact-compiler-observation-v1"
            and compiler["status"] == "EXACT_VERSION_PASSED"
            and compiler["version"] == scope["runtime"]["expected_version"]
            and compiler["stderr_used_for_version"] is False
            and compiler["process"]["status"] == "PASS"
            and compiler["process"]["source_commit"] == p["source_commit"]
            and compiler["process"]["returncode"] == 0,
            "Retained311 compiler observation differs")
    for stream in ("stdout", "stderr"):
        member = prefix + "stages/compiler-before-native/" + stream + ".bin"
        path = g.regular_path(root, member)
        rec, raw = g.file_record(path, scope["limits"]["per_stream_bytes"], True)
        g.require_identity(rec, parent_files[member], "retained311 compiler stream custody")
        g.require_identity(rec, compiler["process"][stream], "retained311 compiler stream")
        protected[str(path)] = rec
        if stream == "stdout":
            require(raw.decode("utf-8", errors="strict").strip() == scope["runtime"]["expected_version"],
                    "Retained311 strict compiler stdout differs")
    expected_names = {x["context_path"] for x in prior_scope["source_nodes"]}
    expected_names |= {r["context_audit"] for r in
                       [*prior_scope["infrastructure"], *prior_scope["targets"]]}
    retained_modules = {r["module"] for r in prior_scope["accepted_dependencies"]}
    retained_modules |= set(spec["original302"]["retained_output_objects"]) | {module}
    expected_names |= {m.replace(".", "/") + ".olean" for m in retained_modules}
    require(len(retained_modules) == 21 and len(expected_names) == 56
            and set(previous_after) == expected_names,
            "Retained311 final21 context scope differs")
    for node in prior_scope["source_nodes"]:
        require(byte_view(previous_after[node["context_path"]]) == byte_view(g.source_pin(node)),
                "Retained311 source context differs from its exact scope")
    for row in [*prior_scope["infrastructure"], *prior_scope["targets"]]:
        require(byte_view(previous_after[row["context_audit"]]) ==
                byte_view(row.get("audit_execution", row["audit"])),
                "Retained311 audit context differs from its full imported interface")
    for name, original_record in previous_after.items():
        member = p["child_context_prefix"] + name
        require(member in parent_files and byte_view(parent_files[member]) == byte_view(original_record),
                "Retained311 historical context does not join the actual carried bytes")
        path = g.regular_path(root, member)
        rec = g.file_record(path, original_record["bytes"])
        g.require_identity(rec, original_record, "retained311 final context " + name)
        protected[str(path)] = rec
    row = prior_scope["targets"][1]
    require(byte_view(previous_after[row["context_object"]]) == byte_view(p["accepted_donor_object"])
            and byte_view(attempt["present_output_objects"][module]) == byte_view(p["accepted_donor_object"]),
            "Retained311 accepted donor object differs")
    check_time()
    return {"token": LIVE, "root": root, "host_binding": host_record,
            "stage_records": records, "observed_axioms": observed[(module, "audit")],
            "final_prefix_context": previous_after, "attempt": attempt,
            "scope": prior_scope, "retained302_validation": retained,
            "accepted_donor_object": p["accepted_donor_object"]}


def make_continuation_class(g, exporter_module, spec, archive_records, prefix_module, parent_files):
    class Retained311Continuation(g.StandaloneGate):
        def __init__(self, scope, scope_raw, binding, binding_raw, job_observation):
            super().__init__(scope, scope_raw, binding, binding_raw)
            self.protected_inputs[job_observation[0]] = job_observation[1]
            self.raw_exporter = exporter_module.RawStageExporter(g, self.evidence, spec["limits"])
            self.export_errors = []
            self.parent_authority = None
            self.fresh_accepted = {}
            self.parent311_authority = None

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
                "Only the four unfinished targets may enter a new native stage")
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
            authority = prefix_module.validate_materialized_original(g, spec, self.scope, self.binding,
                                                       self.protected_inputs, self.remaining, archive_records)
            require(authority["token"] is prefix_module.LIVE, "Missing live original302 validation")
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
            parent311 = validate_retained311(g, spec, self.scope, self.binding,
                                               self.protected_inputs, self.remaining, parent_files)
            require(parent311["token"] is LIVE, "Missing live retained311 stage authority")
            self.parent311_authority = parent311
            old_context311 = parent311["final_prefix_context"]
            require(parent311["retained302_validation"]["retained_original295_whole_ledger"] ==
                    authority["current295_ledger"], "Retained311 whole genuine ledger authority differs")
            for module, rec in self.objects.items():
                require(byte_view(rec) == byte_view(old_context311[module.replace(".", "/") + ".olean"]),
                        "Retained311 existing object differs from the verified302 prefix")
            donor = self.scope["targets"][1]
            require(donor["module"] == spec["original311"]["accepted_donor_module"]
                    and byte_view(self.context_fixed[donor["context_source"]]) ==
                        byte_view(old_context311[donor["context_source"]])
                    and byte_view(self.context_fixed[donor["context_audit"]]) ==
                        byte_view(old_context311[donor["context_audit"]]),
                    "The retained311 donor source or complete audit changed")
            member = spec["original311"]["child_context_prefix"] + donor["context_object"]
            pin = spec["original311"]["accepted_donor_object"]
            body = g.read_pinned(parent311["root"], member, pin, pin["bytes"], self.protected_inputs)
            self.objects[donor["module"]] = self.install(donor["context_object"], body)
            self.accepted[donor["module"]] = {
                "status": "RETAINED_ORIGINAL311_SAME_OBJECT_REPLAY_AND_FULL_INTERFACE_PASSED",
                "source": g.source_pin(donor), "object": self.objects[donor["module"]],
                "endpoints": donor["endpoints"], "full_statements": donor["full_statements"],
                "observed_axioms": parent311["observed_axioms"],
                "current_compile_stages": 0, "current_replay_stages": 0, "current_audit_stages": 0,
                "canonical_replay_key": None, "ledger_written": False, "trace": None}
            require(len(self.objects) == 21 and len(self.accepted) == 2,
                    "Retained311 preparation must provide exactly21 context objects")
            self.retained_context = self.context_snapshot()
            self.retained_objects = dict(self.objects)
            g.write_json(self.evidence / "retained311-validation.json", {
                "schema": "p196-original18-retained311-live-prefix-validation-v1",
                "status": "ORIGINAL302_PREFIX_AND_ORIGINAL311_DONOR_RETAINED_WITHOUT_REEXECUTION",
                "original_source_commit": spec["original311"]["source_commit"],
                "original_run_id": spec["original311"]["run_id"],
                "original_job_id": spec["original311"]["job_id"],
                "root_partial_admission": spec["original311"]["root_partial_admission"],
                "original_host_binding": parent311["host_binding"],
                "original_successful_stages": spec["original311"]["successful_stages"],
                "original_failed_stage_preserved": spec["original311"]["failed_stage"],
                "retained_current_object_epoch": self.retained_objects,
                "whole_genuine_current295_ledger": authority["current295_ledger"],
                "historical_nested295_record_is_not_a_new_payload_read": True,
                "current_compilations": 0, "current_replays": 0, "current_full_audit_runs": 0,
                "provider_requests_by_component": 0, "canonical_ledger_entries_added": 0,
                "partial_failed_object_admitted": False})
            self.raw_exporter.emit("retained311-validation.json")
            self.status = "PREPARED_RETAINED311_PREFIX"

        def run(self):
            self.prepare()
            self.compiler_observation("before-native")
            expected = spec["continuation"]["remaining_modules"]
            rows = self.scope["targets"][2:]
            require([r["module"] for r in rows] == [r["module"] for r in expected],
                    "Remaining target order differs")
            for row, chosen in zip(rows, expected):
                require(g.source_pin(row) == chosen["source"]
                        and row["audit"] == chosen["audit"]
                        and row["full_statements"] == chosen["full_statements"],
                        "Remaining source or complete public interface changed")
            number = 14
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
            require(len(self.fresh_accepted) == 4 and len(self.accepted) == 6
                    and len(self.infra_ready) == 4 and len(self.objects) == 25,
                    "Incomplete retained-prefix plus remaining-target scope")
            require(number == 26 and len(self.stage_records) == 12
                    and all(r["status"] == "PASS" for r in self.stage_records),
                    "Wrong current stage count or failed stage")
            require(all(self.objects[m] == rec for m, rec in self.retained_objects.items()),
                    "A retained object changed in the fresh epoch")
            require(sum(len(r["full_statements"]) for r in rows) == 5
                    and sum(x["explicit_arguments"] for r in rows for x in r["full_statements"]) == 69,
                    "Remaining full caller scope differs")
            require(self.export_errors == [] and not self.raw_exporter.missing_members,
                    "A mandatory native raw export failed or an attempted-stage file is absent")
            self.remaining()
            self.status = "FOUR_REMAINING_MODULES_FIVE_FULL_ENDPOINTS_ACCEPTED_WITH_RETAINED311_PREFIX"
            acceptance = {
                "schema": "p196-original18-retained311-continuation-acceptance-v1",
                "status": self.status,
                "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
                "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
                "fresh_modules": self.fresh_accepted,
                "fresh_module_count": 4, "fresh_full_endpoint_count": 5,
                "fresh_explicit_arguments": 69, "fresh_same_object_replays": 4,
                "retained_original302_row_identification": self.accepted[
                    spec["original302"]["accepted_row_identification_module"]],
                "retained_infrastructure": self.infra_ready,
                "retained_original311_donor_fifth": self.accepted[spec["original311"]["accepted_donor_module"]],
                "original311_successful_stage_records": spec["original311"]["successful_stages"],
                "retained_prefix_recompilations": 0, "retained_prefix_replays": 0,
                "retained_prefix_imported_audit_reruns": 0,
                "original_successful_stage_records": spec["original302"]["successful_stages"],
                "current_stage_records": self.stage_records,
                "compiler_observations": self.compiler_records,
                "current_object_epoch_before": self.retained_objects,
                "current_object_epoch_after": self.objects, "final_context_records": final_context,
                "whole_current_diagnostic_carrier": self.carrier_record,
                "historical_original302_archive": spec["original302"]["artifact"],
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
                "schema": "p196-original18-retained311-attempt-result-v1",
                "status": self.status if failure is None else "FAILED_NO_NEW_FULL_ACCEPTANCE",
                "failure": failure, "last_started_stage": self.current_stage,
                "current_stage_records": self.stage_records,
                "fresh_accepted_modules": sorted(self.fresh_accepted),
                "retained_original302_row_identification": spec["original302"]["accepted_row_identification_module"]
                    if self.parent_authority is not None else None,
                "retained_original302_infrastructure": sorted(self.infra_ready),
                "retained_original311_donor_fifth": spec["original311"]["accepted_donor_module"]
                    if self.parent311_authority is not None else None,
                "present_output_objects": partial, "partial_objects_are_not_acceptance": True,
                "raw_export_errors": self.export_errors,
                "provider_requests_by_component": 0, "canonical_ledger_written": False,
                "aggregate_wall_seconds": time.monotonic() - self.started}
            g.write_json(self.evidence / "attempt-result.json", result)
            print("ORIGINAL18_CONTINUATION_ATTEMPT " + json.dumps(result), flush=True)
    return Retained311Continuation


def main():
    spec, _ = load_spec()
    require(len(sys.argv) == 1 or sys.argv[1] == "plan",
            "Use the separately reviewed remaining4_host.py; direct native entry is disabled")
    print(json.dumps({"state": spec["state"],
                      "fresh_scope": spec["continuation"]["fresh_counts"],
                      "unresolved": spec["unresolved"], "native_ready": False}, sort_keys=True))


if __name__ == "__main__":
    main()
