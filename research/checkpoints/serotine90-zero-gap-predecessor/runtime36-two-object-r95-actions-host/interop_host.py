#!/usr/bin/env python3
"""One admitted317 carrier; compact25 custody; two existing-object R95 checks."""
from pathlib import Path
import ast
import importlib.util
import json
import os
import re
import stat
import sys
import time
import zipfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
SPEC_GIT = "56f6be40bd6080a18c5ee4ae81f84abf205a9d3c"
TRANSPORT = {"bytes":80530,"computed_git_blob":"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5","sha256":"1d0908a8bb77914fab811c0dc7954345f9b13844c4b0d734df4f7c4896b2f12f"}
RUNTIME_HELPER = {"bytes":63641,"computed_git_blob":"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c","sha256":"ecd676641210abc33ee21981c1dfbf8a614ca1e5c703d9b765788466def6a250"}


def verified_module(path, expected, name):
    import hashlib
    for parent in reversed([path.parent, *path.parent.parents]):
        before = parent.lstat()
        if not stat.S_ISDIR(before.st_mode) or parent.is_symlink():
            raise RuntimeError("Unsafe local source parent")
    before = path.lstat()
    if not stat.S_ISREG(before.st_mode) or path.is_symlink() or before.st_size != expected["bytes"]:
        raise RuntimeError("Wrong exact helper type or size")
    raw = path.read_bytes()
    actual = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
              "computed_git_blob": hashlib.sha1(("blob " + str(len(raw)) + "\0").encode() + raw).hexdigest()}
    fields = ("st_dev", "st_ino", "st_mode", "st_size", "st_mtime_ns", "st_ctime_ns", "st_nlink")
    after = path.lstat()
    if actual != {k: expected[k] for k in actual} or any(getattr(before, k) != getattr(after, k) for k in fields):
        raise RuntimeError("Local helper identity or epoch changed")
    ast.parse(raw.decode("utf-8", errors="strict"), filename=str(path))
    info = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(info)
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module


h = verified_module(HERE / "helpers/custody_transport.py", TRANSPORT, "retained317_transport")
r95 = verified_module(HERE / "helpers/exact_r95.py", RUNTIME_HELPER, "retained317_r95")
require, identity, projected = h.require, h.identity, h.projected
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json, read_json = h.file_record, h.new_bytes, h.new_json, h.read_json
expected_record, failure_record = h.expected_record, h.failure_record


def load_spec():
    spec, raw, rec = read_json(HERE / "host-spec.json", 1024 * 1024)
    require(rec["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-retained317-two-object-r95-actions-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm", "Wrong exact interoperability host spec")
    p = spec["parent"]
    require(p["artifact"]["id"] == 17949691791 and p["artifact"]["id"] not in spec["forbidden_artifact_ids"]
            and p["artifact"]["bytes"] == 4717784413
            and p["artifact"]["sha256"] == "c97b4bc39b15e922df9d847a141620c3e84dd252813e55c384ecc8c297d75d79"
            and p["regular_files"] == 813 and p["payload_files"] == 812
            and p["upload_prefix"] == "p196-original18-retained314-remaining4-host-evidence/",
            "Wrong sole accepted317 carrier or fixed upload layout")
    require(spec["counts"] == {
        "parent_objects": 25, "parent_context_files": 60, "parent_raw_files": 86, "parent_source_files": 13,
        "source_compiles": 0, "parent_replays": 0, "candidate_objects": 2, "candidate_payload_files": 4,
        "object_replays": 2, "full_audit_files": 2, "full_endpoints": 8, "explicit_arguments": 68,
        "native_stages": 4, "final_objects": 27, "final_context_files": 68, "new_mathematical_credit": 0,
        "parent_archive_endpoint_requests": 1, "parent_storage_transfers": 1, "current_job_metadata_requests": 1,
        "old_archive_endpoint_requests": 0, "canonical_ledger_entries_added": 0}, "Changed fixed component scope")
    require(len(spec["source_files"]) == 19 and len(p["source_records"]) == 13
            and len(p["raw86"]) == 86 and len(p["final60_context"]) == 60,
            "Incomplete exact source or admitted input inventory")
    return spec, raw


def source_preflight(spec, raw):
    workspace, tmp = root_directory(os.environ["GITHUB_WORKSPACE"]), root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace / safe_relative(w["packet_directory"]), "Wrong exact host directory")
    source = h.current_environment(spec)
    activation, _, arec = read_json(workspace / w["activation_path"], 65536)
    fields = {"schema", "state", "repository", "branch", "workflow_name", "job_key", "job_name",
              "workflow_path", "workflow_git_blob", "spec_git_blob", "controller_git_blob",
              "parent_artifact_id", "base_commit", "root_host_review", "fresh_carrier_clearance"}
    require(set(activation) == fields
            and activation["schema"] == "p196-retained317-r95-interop-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE317_AND_TWO_OBJECT_INTEROPERABILITY",
            "Inactive current host activation")
    for field in ("base_commit", "root_host_review", "fresh_carrier_clearance"):
        require(type(activation[field]) is str and re.fullmatch("[0-9a-f]{40}", activation[field]),
                "Current base, source review, or sole carrier clearance is not bound")
    expected = {"repository": spec["repository"], "branch": spec["branch"], "workflow_name": w["name"],
                "job_key": w["job_key"], "job_name": w["job_name"], "workflow_path": w["active_path"],
                "spec_git_blob": SPEC_GIT, "parent_artifact_id": spec["parent"]["artifact"]["id"]}
    require(all(activation[k] == value for k, value in expected.items()), "Wrong activation selection")
    own, own_raw = file_record(HERE / "interop_host.py", 256 * 1024, True)
    require(own["computed_git_blob"] == activation["controller_git_blob"], "Wrong host controller")
    ast.parse(own_raw.decode("utf-8"), filename="interop_host.py")
    inactive_record, inactive = file_record(workspace / w["inactive_path"], 256 * 1024, True)
    active_record, active = file_record(workspace / w["active_path"], 256 * 1024, True)
    require(active == inactive and active_record == inactive_record
            and active_record["computed_git_blob"] == activation["workflow_git_blob"],
            "Active workflow differs from its reviewed inactive body")
    require(h.git(workspace, ["rev-list", "--parents", "-n", "1", "HEAD"]).decode().strip().split()
            == [source["source_commit"], activation["base_commit"]], "Wrong sole clean base")
    delta = h.git(workspace, ["diff", "--name-status", "-z", activation["base_commit"],
                              source["source_commit"]]).decode("utf-8").split("\0")
    require(delta[-1] == "" and len(delta) == 5, "Activation must change exactly two paths")
    changed = {delta[j + 1]: delta[j] for j in (0, 2)}
    require(changed == {w["active_path"]: "A", w["activation_path"]: "M"}, "Unexpected activation path")
    require(h.git(workspace, ["status", "--porcelain=v1", "--untracked-files=all"]) == b"", "Dirty source checkout")
    template = dict(activation)
    template.update(state="INACTIVE_SOURCE_ONLY", base_commit=None,
                    root_host_review=None, fresh_carrier_clearance=None)
    require(json.loads(h.git(workspace, ["show", activation["base_commit"] + ":" + w["activation_path"]])) == template,
            "Clean base lacks the exact inactive activation")
    records = {w["controller_path"]: own, w["spec_path"]: identity(raw), w["inactive_path"]: inactive_record}
    for row in spec["source_files"]:
        path = workspace / safe_relative(row["path"])
        actual, body = file_record(path, 16 * 1024 * 1024, True)
        expected_record(actual, projected(row), row["path"])
        if path.suffix == ".py":
            ast.parse(body.decode("utf-8"), filename=str(path))
        records[row["path"]] = actual
    for path, rec in records.items():
        require(identity(h.git(workspace, ["show", activation["base_commit"] + ":" + path])) == rec,
                "Reviewed source changed after the clean base")
    directory = workspace / safe_relative(spec["component"]["directory"])
    component = verified_module(directory / "interoperability.py", spec["component"]["controller"],
                                "retained317_interoperability")
    component_spec, component_raw = component.load_spec()
    expected_record(identity(component_raw), spec["component"]["spec"], "unchanged component spec")
    require(component_spec["admitted_parent"] == {k: spec["parent"][k]
                for k in component_spec["admitted_parent"]}, "Parent source authority changed")
    source.update(base_commit=activation["base_commit"], root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"])
    source.update(schema="p196-retained317-r95-interop-source-gate-v1", status="EXACT_SOURCE_GATE_PASSED",
                  source_records=records, changed_paths=changed, activation_record=arec,
                  provider_requests_before_source_gate=0)
    return workspace, tmp, source, component, component_spec, component_raw


class InteroperabilityHost(h.RemainingFourHost):
    """Only the unchanged current-job/download/safe-ZIP methods are inherited."""
    def __init__(self, spec, raw, workspace, tmp, source, component, component_spec, component_raw):
        self.spec, self.raw, self.workspace, self.tmp, self.source = spec, raw, workspace, tmp, source
        self.component, self.scope, self.scope_raw, self.g = component, component_spec, component_raw, component.g
        self.started, self.event_number, self.job_id = time.monotonic(), 0, None
        self.counts = {"current_job_metadata_requests": 0, "parent_archive_endpoint_requests": 0,
                       "parent_storage_transfers": 0}
        self.archive_record, self.parent_binding = None, None
        self.parent_validated = False
        self.status, self.native_failure, self.native_started = "STARTED_NO_COMPATIBILITY_CLAIM", None, False
        self.out = tmp / spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(), "Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original", "metadata", "receipts", "source", "runtime-cache",
                     "parent-context", "parent-inputs", "parent-native", "parent-source", "parent-metadata"):
            (self.out / name).mkdir(mode=0o700)
        self.runtime = tmp / spec["paths"]["runtime_directory"]
        self.parent_context = self.out / spec["paths"]["parent_context"]
        self.inputs = self.out / spec["paths"]["parent_inputs"]
        self.runtime_zip = self.out / spec["paths"]["runtime_zip"]
        new_json(self.out / "receipts/source-preflight.json", source, self.out)
        for relative, rec in source["source_records"].items():
            actual, body = file_record(workspace / safe_relative(relative), rec["bytes"], True)
            expected_record(actual, rec, relative)
            new_bytes(self.out / "source" / safe_relative(relative), body, self.out, readonly=True)

    def event(self, state, **extra):
        self.event_number += 1
        return new_json(self.out / ("receipts/request-event-" + str(self.event_number).zfill(3) + ".json"), {
            **self.source, "schema": "p196-retained317-r95-interop-request-event-v1", "event": self.event_number,
            "state": state, **self.counts, "all_old_artifact_requests": 0, **extra}, self.out)

    def import_parent_views(self, archive):
        p = self.spec["parent"]
        members = self.normalized_upload_members(archive, p["upload_prefix"], p["regular_files"], "current317")
        b, raw = self.read_member(archive, members[p["binding"]["member"]], p["binding"])
        require(b["schema"] == p["custody_schema"] and b["status"] == "COMPLETE_OUTPUT_INVENTORY"
                and b["source_commit"] == p["source_commit"] and b["run_id"] == str(p["run_id"])
                and b["attempt"] == "1" and b["request_counts_known"] is True
                and b["request_counts"] == {"current_job_metadata_requests": 1,
                    "parent_archive_endpoint_requests": 1, "parent_storage_transfers": 1}
                and b["old302_R95_295_291_endpoint_requests"] == b["old311_endpoint_requests"] == 0
                and b["collector_original_requests"] == b["collector_native_processes"] == 0
                and b["native_acceptance_claimed_by_collector"] is False,
                "Actual317 collection identity or request accounting differs")
        require(b["copied_files"] == 812 and len(b["files"]) == 812
                and b["custody_errors"] == [] and b["unverified_diagnostic_files"] == {}
                and b["child_directory_relocated_once"] is True
                and b["fallback_child_upload_required"] is False
                and b["whole_current_carrier_verified"] is True
                and b["whole_current_carrier_member"] == p["whole_prior_archive_member"]
                and b["whole_parent_artifact"] == p["prior314_artifact"],
                "Incomplete original317 custody or historical314 join")
        require(set(members) == set(b["files"]) | {p["binding"]["member"]},
                "Complete original317 physical inventory differs")
        for name, rec in b["files"].items():
            safe_relative(name)
            h.pin_shape(rec)
            require(set(rec) == {"bytes", "sha256", "computed_git_blob"}, "Original317 file record schema differs")
        expected_record(projected(b["observed_continuation_acceptance_record"]),
                        projected(p["acceptance_record"]), "original317 observed acceptance")
        prior = b["files"][p["whole_prior_archive_member"]]
        require(prior["bytes"] == p["prior314_artifact"]["bytes"]
                and prior["sha256"] == p["prior314_artifact"]["sha256"],
                "Original317 does not retain its exact314 history")
        destination, known = {}, {}
        def select(member, output, expected=None):
            require(member in b["files"] and member not in destination, "Missing or duplicate selected parent member")
            destination[member] = self.out / safe_relative(output)
            if expected is not None:
                expected_record(projected(b["files"][member]), projected(expected), member)
                known[member] = projected(expected)
        for name, rec in p["final60_context"].items():
            select(p["context_prefix"] + name, "parent-context/" + name, rec)
        for name, rec in p["raw86"].items():
            select(p["evidence_prefix"] + name, "parent-native/" + name, rec)
        for name, rec in p["source_records"].items():
            select("source/" + name.replace("/", "__"), "parent-source/" + name, rec)
        select(p["runtime_zip_member"], self.spec["paths"]["runtime_zip"])
        require(b["files"][p["runtime_zip_member"]]["sha256"] == self.spec["runtime"]["zip_sha256"]
                and 0 < b["files"][p["runtime_zip_member"]]["bytes"] <= self.spec["runtime"]["zip_max_bytes"],
                "Carried runtime is not the exact R95 archive")
        metadata = {"source-preflight.json": p["source_gate_member"],
                    "native-run-binding.original.json": p["native_binding_member"],
                    "host-result.json": p["host_result_member"], "current-job-binding.json": p["current_job_member"],
                    "current-jobs.original.json": p["current_jobs_metadata_member"],
                    "selected-scope.original.json": p["selected_scope_member"],
                    "current295-ledger.original.json": p["ledger_member"]}
        for name, member in metadata.items():
            rec = p["selected_scope_record"] if name == "selected-scope.original.json" else (
                  p["ledger_record"] if name == "current295-ledger.original.json" else None)
            select(member, "parent-metadata/" + name, rec)
        new_bytes(self.inputs / "parent/carrier-binding.json", raw, self.out, readonly=True)
        authenticated = {}
        for name, info in sorted(members.items()):
            if name == p["binding"]["member"]:
                authenticated[name] = identity(raw)
                continue
            # Every payload, including the multi-GB nested314 ZIP, is streamed exactly once.
            # Only the fixed current25/runtime/evidence view is materialized.
            authenticated[name] = self.stream_member(archive, info, b["files"][name], destination.get(name))
        require(len(authenticated) == 813 and set(authenticated) == set(members), "Incomplete whole317 authentication")
        self.parent_binding, self.parent_files = b, authenticated
        self.runtime_archive_record = authenticated[p["runtime_zip_member"]]
        self.parent_selected = {str(path.relative_to(self.out)): authenticated[name]
                                for name, path in destination.items()}
        self.event("WHOLE317_ALL813_MEMBERS_AUTHENTICATED_WITHOUT_NESTED_ARCHIVE_COPY")
        return metadata

    def validate_parent_views(self):
        p = self.spec["parent"]
        metadata = self.out / self.spec["paths"]["parent_metadata"]
        source, _, _ = read_json(metadata / "source-preflight.json", 8 * 1024 * 1024)
        fields = {"source_commit": p["source_commit"], "base_commit": p["base_commit"],
                  "run_id": p["run_id"], "attempt": 1}
        require(source["schema"] == "p196-original18-retained314-remaining4-source-gate-v1"
                and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and all(source[k] == v for k, v in fields.items())
                and source["source_records"] == p["source_records"]
                and source["new_parent_requests_before_gate"] == source["old_original_requests"] == 0,
                "Actual317 exact source gate differs")
        w = p["successful_workflow"]
        require(source["workflow_name"] == w["name"] and source["job_key"] == w["job_key"]
                and source["job_name"] == w["job_name"] and source["workflow_path"] == w["active_path"]
                and source["changed_paths"] == {w["active_path"]: "A", w["activation_path"]: "M"},
                "Actual317 workflow or source delta differs")
        job_binding, _, _ = read_json(metadata / "current-job-binding.json", 8 * 1024 * 1024)
        jobs, _, jobs_record = read_json(metadata / "current-jobs.original.json", 8 * 1024 * 1024)
        require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1
                and job_binding["job_id"] == p["job_id"]
                and all(job_binding[k] == v for k, v in fields.items())
                and job_binding["raw_metadata_record"] == jobs_record, "Actual317 numeric job receipt differs")
        job = jobs["jobs"][0]
        require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"]
                and job["head_sha"] == p["source_commit"] and job["head_branch"] == self.spec["branch"]
                and job["name"] == w["job_name"] and job["workflow_name"] == w["name"]
                and job["status"] == "in_progress", "Wrong original317 job/source/workflow metadata")
        native_binding, _, _ = read_json(metadata / "native-run-binding.original.json", 8 * 1024 * 1024)
        require(all(native_binding[k] == v for k, v in {**fields, "job_id": p["job_id"]}.items())
                and native_binding["state"] == "ROOT_BOUND_FOR_STANDALONE_RUN"
                and native_binding["supplier_mode"] == "RETAIN_VALIDATED_ORIGINAL302_PREFIX",
                "Actual317 native source binding differs")
        held = native_binding["whole_current_carrier_custody"]
        require(held["artifact_id"] == p["prior314_artifact"]["id"]
                and held["bytes"] == p["prior314_artifact"]["bytes"]
                and held["sha256"] == p["prior314_artifact"]["sha256"],
                "Original317 historical314 authority was relabelled")
        result, _, _ = read_json(metadata / "host-result.json", 8 * 1024 * 1024)
        require(result["schema"] == "p196-original18-retained314-remaining4-host-result-v1"
                and result["status"] == self.scope["parent_contract"]["acceptance_status"]
                and all(result[k] == v for k, v in {**fields, "job_id": p["job_id"]}.items())
                and result["failure"] is None and result["native_failure"] is None
                and result["native_started"] is True and result["canonical_ledger_written"] is False,
                "Original317 host was not a complete successful attempt")
        receipt_path = self.out / "parent-native/continuation-acceptance.json"
        receipt, acceptance_raw, acceptance_record = read_json(receipt_path, p["acceptance_record"]["bytes"])
        expected_record(acceptance_record, projected(p["acceptance_record"]), "original317 full acceptance")
        validator = object.__new__(self.component.Interoperability)
        validator.scope, validator.binding = self.scope, {"parent": self.scope["admitted_parent"]}
        historical = validator.validate_parent_receipt(receipt)
        require({k: projected(v) for k, v in historical.items()} ==
                {k: projected(v) for k, v in p["final60_context"].items()}, "Full25/60 admitted context differs")
        require(self.component.exact_paths(self.parent_context) == set(historical), "Selected physical60 context differs")
        for relative, expected in historical.items():
            rec = file_record(self.parent_context / safe_relative(relative), expected["bytes"], tick=self.remaining)
            expected_record(rec, projected(expected), relative)
        for name, field in (("continuation-acceptance.json", "acceptance_record"),
                            ("root-admission.json", "root_admission_record"),
                            ("independent-review.json", "independent_review_record")):
            path = self.workspace / safe_relative(self.spec["component"]["directory"]) / "parent" / name
            rec, body = file_record(path, p[field]["bytes"], True, self.remaining)
            expected_record(rec, projected(p[field]), name)
            if name == "continuation-acceptance.json":
                require(body == acceptance_raw, "Published acceptance and live original bytes differ")
            new_bytes(self.inputs / "parent" / name, body, self.out, readonly=True)
        require(self.component.exact_paths(self.inputs) == {
            "parent/continuation-acceptance.json", "parent/root-admission.json",
            "parent/independent-review.json", "parent/carrier-binding.json"}, "Wrong four exact authority inputs")
        ledger = file_record(metadata / "current295-ledger.original.json", p["ledger_record"]["bytes"])
        expected_record(ledger, projected(p["ledger_record"]), "whole genuine unchanged current295 ledger")
        new_json(self.out / "receipts/parent25-admission.json", {
            "schema": "p196-retained317-authenticated-compact25-origin-v1",
            "status": "AUTHENTICATED_WHOLE317_AND_EXACT_PARENT25", "parent": self.scope["admitted_parent"],
            "current_source": self.source["source_commit"], "current_run_id": self.source["run_id"],
            "current_job_id": self.job_id, "whole317_record": self.archive_record,
            "original_binding_record": projected(p["binding"]), "all_payloads": 812, "all_regular_files": 813,
            "selected_files": self.parent_selected, "parent25_objects": 25, "parent60_context_files": 60,
            "parent86_raw_native_files": 86, "parent13_source_files": 13, "genuine_current295_ledger": ledger,
            "parent_source_compiles": 0, "parent_replays": 0, "new_mathematical_credit": 0,
            "canonical_ledger_written": False, "trace_synthesized": False,
            "nested314_or311_or302_archives_materialized": 0,
            "root_admission": p["root_admission_record"], "independent_review": p["independent_review_record"],
            "historical_stat_epochs_are_not_current_restoration_epochs": True}, self.out)
        self.parent_validated = True
        self.event("ACTUAL317_FULL25_60_AUTHORITY_AND_GENUINE_LEDGER_VALIDATED")

    def materialize_runtime(self):
        adapter = object.__new__(r95.RuntimeBootstrap)
        adapter.spec = {"runtime": self.spec["runtime"], "limits": self.spec["limits"]}
        adapter.runtime, adapter.scope, adapter.g = self.runtime, self.scope, self.g
        adapter.archive_record, adapter.out = self.runtime_archive_record, self.out
        adapter.counts = {"runtime_archive_endpoint_request_attempts": 0}
        adapter.remaining, adapter.event = self.remaining, self.event
        adapter.extract_runtime(self.runtime_zip)
        self.runtime_receipt = adapter.runtime_receipt
        self.event("CARRIED_EXACT_R954672_RESTORED_WITH_ZERO_RUNTIME_REQUESTS")

    def actual_component_binding(self):
        directory = self.workspace / safe_relative(self.spec["component"]["directory"])
        rec, body = file_record(directory / "run-binding.inactive.json",
                                self.spec["component"]["binding_template"]["bytes"], True)
        expected_record(rec, self.spec["component"]["binding_template"], "frozen component binding template")
        binding = json.loads(body)
        require(binding["state"] == "INACTIVE_ADMITTED317_PARENT_CURRENT_JOB_AND_LOCAL_INPUTS_UNBOUND"
                and binding["parent"] == self.scope["admitted_parent"], "Wrong preserved inactive component")
        for name in ("source_commit", "base_commit", "run_id", "job_id", "attempt", "workflow_name",
                     "job_name", "root_input_review", "input_root", "runtime_root", "parent_context_root",
                     "whole_current_carrier_custody"):
            require(binding[name] is None, "Inactive component contains a guessed current value")
        binding.update(state="ROOT_BOUND_SUCCESSFUL25_PARENT_FOR_INTEROPERABILITY",
                       source_commit=self.source["source_commit"], base_commit=self.source["base_commit"],
                       run_id=self.source["run_id"], job_id=self.job_id, attempt=1,
                       workflow_name=self.spec["workflow"]["name"], job_name=self.spec["workflow"]["job_key"],
                       root_input_review=self.source["root_host_review"], input_root=str(self.inputs),
                       runtime_root=str(self.runtime), parent_context_root=str(self.parent_context),
                       whole_current_carrier_custody=str(self.out / self.spec["paths"]["archive"]))
        self.component.check_binding(binding, self.scope)
        raw = h.json_bytes(binding)
        path = self.out / "receipts/current-component-binding.json"
        new_bytes(path, raw, self.out, readonly=True)
        return binding, raw, path

    def execute_component(self):
        binding, raw, binding_path = self.actual_component_binding()
        self.remaining()
        for relative, expected in self.source["source_records"].items():
            current = file_record(self.workspace / safe_relative(relative), expected["bytes"], tick=self.remaining)
            expected_record(current, expected, "pre-native source " + relative)
        component_dir = self.workspace / safe_relative(self.spec["component"]["directory"])
        gate = self.component.Interoperability(self.scope, self.scope_raw, binding, raw)
        for path in (binding_path, component_dir / "interoperability.py", component_dir / "interop-spec.json"):
            gate.protected_inputs[str(path)] = self.g.file_record(path, self.scope["limits"]["small_input_bytes"])
        self.native_started = True
        self.status = "RUNNING_ONLY_TWO_EXISTING_OBJECT_REPLAYS_AND_TWO_FULL_AUDITS"
        failure = None
        try:
            gate.run()
        except BaseException as error:
            failure = failure_record(error)
        finally:
            try:
                gate.close_receipt(failure)
            except BaseException as error:
                if failure is None:
                    failure = failure_record(error)
        self.native_failure = failure
        require(failure is None and not gate.export_errors, "Exact R95 interoperability failed; raw evidence is retained")
        self.status = gate.status

    def run(self):
        token = os.environ.get("GH_TOKEN", "")
        require(token, "The current metadata and single317 carrier need the authorized read token")
        self.current_job(token)
        archive_path = self.acquire(token)
        with zipfile.ZipFile(archive_path, "r") as archive:
            self.import_parent_views(archive)
        self.validate_parent_views()
        self.materialize_runtime()
        self.execute_component()

    def close(self, failure):
        new_json(self.out / "receipts/host-result.json", {
            "schema": "p196-retained317-r95-interop-host-result-v1",
            "status": self.status if failure is None else "FAILED_NO_COMPLETE_INTEROPERABILITY_ACCEPTANCE",
            **{k: self.source[k] for k in ("source_commit", "base_commit", "run_id", "attempt")},
            "job_id": self.job_id, "failure": failure, "native_failure": self.native_failure,
            "native_started": self.native_started, "request_counts": self.counts,
            "whole317_record": self.archive_record, "parent25_authority_preserved": self.parent_validated,
            "new_mathematical_credit": 0, "source_compiles": 0, "parent_replays": 0,
            "canonical_ledger_written": False, "provider_requests_by_component": 0,
            "old_artifact_requests": 0, "elapsed_seconds": time.monotonic() - self.started}, self.out)


def collect(spec):
    """Inventory once; never replace raw custody with an acceptance claim."""
    started = time.monotonic()
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = tmp / spec["paths"]["output_directory"]
    if not out.exists():
        require(not out.is_symlink(), "Redirected evidence root")
        out.mkdir(mode=0o700)
    root_directory(str(out))
    binding_path = out / spec["paths"]["binding"]
    require(not binding_path.exists() and not binding_path.is_symlink(), "Collection is single-use")
    files, unverified, errors, counts = {}, {}, [], None
    relocated, fallback = False, False
    def remaining():
        require(time.monotonic() - started < spec["limits"]["collection_wall_seconds"],
                "Finite collection deadline exhausted")
    try:
        events = sorted((out / "receipts").glob("request-event-*.json"))
        require(len(events) <= 64, "Unbounded current request events")
        if events:
            observed, _, _ = read_json(events[-1], 128 * 1024)
            keys = ("current_job_metadata_requests", "parent_archive_endpoint_requests", "parent_storage_transfers")
            require(observed["schema"] == "p196-retained317-r95-interop-request-event-v1"
                    and observed["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(observed["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and observed["attempt"] == 1
                    and all(type(observed[k]) is int and observed[k] in (0, 1) for k in keys)
                    and observed["parent_storage_transfers"] <= observed["parent_archive_endpoint_requests"],
                    "Wrong measured request counter")
            counts = {k: observed[k] for k in keys}
    except BaseException as error:
        errors.append({"phase": "small-request-counter", **failure_record(error)})
    # Count observation precedes every large archive hash.
    child = tmp / spec["paths"]["child_work_directory"]
    target = out / spec["paths"]["child_directory"]
    if child.exists() or child.is_symlink():
        try:
            root_directory(str(child))
            require(not target.exists() and not target.is_symlink(), "Existing child custody")
            require(child.stat().st_dev == out.stat().st_dev, "Cross-device custody relocation")
            os.rename(child, target)
            relocated = True
        except BaseException as error:
            fallback = True
            errors.append({"phase": "child-relocation", **failure_record(error)})
    total = 0
    try:
        for directory, dirs, names in os.walk(out, followlinks=False):
            remaining()
            for name in dirs:
                path = Path(directory) / name
                require(path.is_dir() and not path.is_symlink(), "Redirected evidence directory")
            for name in sorted(names):
                remaining()
                path = Path(directory) / name
                member = path.relative_to(out).as_posix()
                safe_relative(member)
                require(member != spec["paths"]["binding"]
                        and len(files) + len(unverified) < spec["limits"]["collection_file_limit"],
                        "Wrong binding presence or collection file count")
                maximum = spec["limits"]["parent_max_archive_bytes"] if member in (
                    spec["paths"]["archive"], spec["paths"]["partial"]) else spec["limits"]["nonarchive_bytes"]
                try:
                    rec = file_record(path, maximum, tick=remaining)
                    total += rec["bytes"]
                    require(total <= spec["limits"]["collection_total_bytes"], "Total current custody exceeds bound")
                    files[member] = rec
                except BaseException as error:
                    unverified[member] = {"classification": "UNVERIFIED_DIAGNOSTIC_BYTES",
                        "observed_bytes": path.lstat().st_size, "retained_in_output": True, "error": failure_record(error)}
    except BaseException as error:
        errors.append({"phase": "whole-output-inventory", **failure_record(error)})
    verified = False
    art = spec["parent"]["artifact"]
    if spec["paths"]["archive"] in files:
        rec = files[spec["paths"]["archive"]]
        verified = rec["bytes"] == art["bytes"] and rec["sha256"] == art["sha256"]
        if not verified or spec["paths"]["partial"] in files:
            errors.append({"phase": "whole317-identity", "message": "Wrong complete versus partial custody"})
    result = {
        "schema": "p196-retained317-r95-interop-complete-custody-v1",
        "status": "COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "request_counts": counts,
        "request_counts_known": counts is not None, "parent_artifact": art,
        "whole317_member": spec["paths"]["archive"] if verified else None, "whole317_verified": verified,
        "nested_history_zip_copies": 0, "old_artifact_requests": 0,
        "child_directory_relocated_once": relocated, "fallback_child_upload_required": fallback,
        "files": files, "copied_files": len(files), "unverified_diagnostic_files": unverified, "custody_errors": errors,
        "collector_provider_requests": 0, "collector_native_processes": 0,
        "parent_admission_record": files.get("receipts/parent25-admission.json"),
        "observed_interoperability_acceptance": files.get("child/evidence/interoperability-acceptance.json"),
        "new_mathematical_credit": 0, "native_acceptance_claimed_by_collector": False}
    rec = new_json(binding_path, result, out)
    print("RETAINED317_R95_CUSTODY " + json.dumps({
        "status": result["status"], "binding_record": rec, "files": len(files),
        "unverified_files": len(unverified), "custody_errors": len(errors),
        "whole317_verified": verified, "request_counts": counts,
        "fallback_child_upload_required": fallback, "native_acceptance": False},
        sort_keys=True, separators=(",", ":")), flush=True)
    require(not errors and not unverified, "Partial current custody; all available bytes remain uploaded")


def compact_selection(spec):
    """Optional path-only companion, after complete custody and successful primary upload."""
    started = time.monotonic()
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = root_directory(str(tmp / spec["paths"]["output_directory"]))
    selection = tmp / spec["paths"]["compact_selection"]
    require(not selection.exists() and not selection.is_symlink(), "Companion selection is single-use")
    def remaining():
        require(time.monotonic() - started < spec["limits"]["compact_wall_seconds"], "Finite compact selection deadline")
    selected, total, failure = {}, 0, None
    try:
        binding, binding_raw, binding_record = read_json(out / spec["paths"]["binding"], 8 * 1024 * 1024)
        require(os.environ.get("P196_PRIMARY_UPLOAD_OK") == "true"
                and binding["schema"] == "p196-retained317-r95-interop-complete-custody-v1"
                and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                and binding["source_commit"] == os.environ.get("GITHUB_SHA")
                and binding["run_id"] == os.environ.get("GITHUB_RUN_ID") and binding["attempt"] == "1"
                and binding["whole317_verified"] is True and not binding["custody_errors"]
                and not binding["unverified_diagnostic_files"] and binding["request_counts_known"] is True,
                "Complete primary custody/upload is not established")
        admission, _, admission_record = read_json(out / "receipts/parent25-admission.json", 1024 * 1024)
        expected_record(admission_record, binding["files"]["receipts/parent25-admission.json"], "parent25 validation")
        require(admission["schema"] == "p196-retained317-authenticated-compact25-origin-v1"
                and admission["status"] == spec["compact"]["status_requires"]
                and admission["parent"]["source_commit"] == spec["parent"]["source_commit"]
                and admission["parent"]["artifact_id"] == spec["parent"]["artifact_id"]
                and admission["parent25_objects"] == 25 and admission["parent60_context_files"] == 60
                and admission["parent86_raw_native_files"] == 86 and admission["all_regular_files"] == 813,
                "Compact25 has no complete actual317 admission")
        roots = tuple(name + "/" for name in spec["compact"]["selected_roots"])
        names = sorted(name for name in binding["files"] if name.startswith(roots))
        require(len(names) < spec["limits"]["compact_file_limit"]
                and len([n for n in names if n.startswith("parent-context/")]) == 60
                and len([n for n in names if n.startswith("parent-native/")]) == 86
                and len([n for n in names if n.startswith("parent-source/")]) == 13
                and len([n for n in names if n.startswith("parent-inputs/")]) == 4
                and "runtime-cache/exact-r95.zip" in names
                and "parent-metadata/current295-ledger.original.json" in names
                and not any(n.startswith("original/") or n.startswith("child/") for n in names),
                "Wrong compact25 file selection")
        for name in names:
            remaining()
            expected = binding["files"][name]
            total += expected["bytes"]
            require(total <= spec["compact"]["cap_bytes"], "Compact25 exceeds its fixed 1.5 GiB cap")
            rec = file_record(out / safe_relative(name), expected["bytes"], tick=remaining)
            expected_record(rec, expected, name)
            selected[out.name + "/" + name] = rec
        total += binding_record["bytes"]
        require(total <= spec["compact"]["cap_bytes"], "Binding exceeds compact25 cap")
        selected[out.name + "/" + spec["paths"]["binding"]] = binding_record
        remaining()
    except BaseException as error:
        failure = failure_record(error)
    result = {
        "schema": "p196-retained317-compact25-path-selection-v1",
        "status": "EXACT_COMPACT25_SELECTION_READY" if failure is None else "OMITTED_WITH_COMPLETE_PRIMARY_CUSTODY_UNCHANGED",
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "parent_artifact": spec["parent"]["artifact"],
        "parent_binding_record": spec["parent"]["binding"], "root_admission": spec["parent"]["root_admission_record"],
        "parent_context_objects": 25, "parent_context_files": 60, "new_mathematical_credit": 0,
        "file_count": len(selected) if failure is None else 0,
        "selected_original_files": selected if failure is None else {},
        "selected_byte_total": total if failure is None else None, "cap_bytes": spec["compact"]["cap_bytes"],
        "primary_contains_whole317": True, "compact_contains_nested_history": False,
        "copies": 0, "hardlinks": 0, "interoperability_success_claimed": False,
        "provider_requests": 0, "native_processes": 0, "failure": failure}
    raw = h.json_bytes(result)
    if failure is None and total + len(raw) > spec["compact"]["cap_bytes"]:
        result.update(status="OMITTED_WITH_COMPLETE_PRIMARY_CUSTODY_UNCHANGED", selected_original_files={},
                      file_count=0, selected_byte_total=None,
                      failure={"type": "SizeBound", "message": "Selection metadata exceeds fixed compact cap"})
        failure = result["failure"]
        raw = h.json_bytes(result)
    new_bytes(selection, raw, tmp)
    output = Path(os.environ["GITHUB_OUTPUT"])
    require(output.is_absolute() and output.is_file() and not output.is_symlink(), "Unsafe workflow output file")
    paths = [str(tmp / safe_relative(name)) for name in sorted(selected)] + [str(selection)] if failure is None else []
    marker = "P196_COMPACT25_PATHS_END"
    with output.open("a", encoding="utf-8") as stream:
        stream.write("ready=" + ("true" if failure is None else "false") + "\n")
        stream.write("paths<<" + marker + "\n" + "\n".join(paths) + "\n" + marker + "\n")
    print("RETAINED317_COMPACT25 " + json.dumps({
        "status": result["status"], "files": result["file_count"], "bytes": result["selected_byte_total"],
        "cap_bytes": result["cap_bytes"], "new_mathematical_credit": 0}, sort_keys=True), flush=True)


def main():
    spec, raw = load_spec()
    args = sys.argv[1:]
    require(args in (["preflight"], ["run"], ["collect"], ["compact"]), "Use preflight, run, collect, or compact")
    if args == ["collect"]:
        collect(spec)
        return 0
    if args == ["compact"]:
        compact_selection(spec)
        return 0
    workspace, tmp, source, component, scope, scope_raw = source_preflight(spec, raw)
    if args == ["preflight"]:
        print("RETAINED317_INTEROP_SOURCE " + json.dumps({
            "status": source["status"], "source_commit": source["source_commit"],
            "selected_files": len(source["source_records"]), "provider_requests": 0,
            "source_compiles": 0, "new_mathematical_credit": 0}, sort_keys=True), flush=True)
        return 0
    host = InteroperabilityHost(spec, raw, workspace, tmp, source, component, scope, scope_raw)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("RETAINED317_INTEROP_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
    require(failure is None, "Current host failed; original bytes and native evidence remain retained")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
