#!/usr/bin/env python3
"""One current329 carrier; exact retained compact320; unchanged N4/spatial two-leaf component."""
from pathlib import Path
import ast
import importlib.util
import json
import os
import re
import stat
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
SPEC_GIT = "b7de3050e3af59d0a1e0d006a964f9cd7b006274"
TRANSPORT = {"bytes":80530,"computed_git_blob":"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5","sha256":"1d0908a8bb77914fab811c0dc7954345f9b13844c4b0d734df4f7c4896b2f12f"}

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


h = verified_module(HERE / "helpers/custody_transport.py", TRANSPORT, "n4_spatial_retained329_transport")
require, identity, projected = h.require, h.identity, h.projected
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json, read_json = h.file_record, h.new_bytes, h.new_json, h.read_json
expected_record, failure_record = h.expected_record, h.failure_record


def require_bound_parent(spec):
    """Bind the failed329 transport only; retain its failedSix and older failedN4 evidence."""
    p, lim = spec["parent"], spec["limits"]
    require(p["status"] == "ROOT_SELECTED_FAILED329_COMPLETE_CUSTODY_NO_NATIVE_ACCEPTANCE",
            "Wrong selected failed329 transport authority")
    for name in ("source_commit", "base_commit", "root_host_review", "fresh_carrier_clearance",
                 "custody329_record", "terminal_observation"):
        require(type(p[name]) is str and re.fullmatch("[0-9a-f]{40}", p[name]),
                "Unbound observed329 authority: " + name)
    require(p["source_commit"] == "114d08b66637d5d0f42ee8353f6833661685bcc0"
            and p["base_commit"] == "6339f47241600689cc70199f301f1a877559ec0f"
            and p["run_id"] == 52058608667 and p["job_id"] == 160966143604 and p["attempt"] == 1,
            "Wrong original329 source/run/job")
    require(p["artifact"] == {
                "id": 17955152834, "bytes": 3921399371,
                "sha256": "a6bc4ff08d3c17282455e2765c16a0de7812cfc4a760a285183efe764e60a23b"}
            and p["artifact"]["id"] not in spec["forbidden_artifact_ids"]
            and p["artifact"]["bytes"] <= lim["parent_max_archive_bytes"],
            "Wrong sole current329 artifact")
    require(p["binding"] == {
                "member": "artifact-bindings.json", "bytes": 122232,
                "computed_git_blob": "69ce45aa4390f9832d44e27278c48beb4ca2c788",
                "sha256": "517df95a39787a2f3b04a35d74d0bb59a6634ef47bb6ddfbb947c9fc887c5ca0"}
            and p["binding"]["bytes"] <= lim["small_json_bytes"]
            and p["payload_files"] == 439 and p["regular_files"] == 440
            and p["regular_files"] <= lim["parent_zip_entries"]
            and p["upload_prefix"] == p["expected_upload_prefix"] ==
                "p196-original18-six-retained326-evidence/"
            and p["upload_root_observation"]["logical_root"] == "/home/runner/work/_temp",
            "Wrong original329 full binding/member count/upload root")
    require(p["retained_current326_member"] == "original/current326.zip"
            and p["retained_compact_member"] == "retained/compact320.zip"
            and p["retained_current326"]["artifact"] == {
                "id": 17954721593, "bytes": 2603836719,
                "sha256": "2299eb5d58b944937509af1e870567b107d47060ffc9b716d0d0e0a709fc2dc7"}
            and p["retained_current326"]["artifact"]["id"] in spec["forbidden_artifact_ids"],
            "Wrong nested326 fixed path or byte authority")
    require(p["native329_admission"] is None and p["independent329_native_review"] is None
            and p["native329_outputs_installed"] == 0
            and len(p["reviewed_source_records"]) == 43
            and len(p["observed_raw_records"]) == 14
            and p["failed_native"]["accepted_fresh_modules"] == 0
            and p["failed_native"]["present_fresh_objects"] == 0
            and p["failed_native"]["context_after"] is None
            and p["failed_native"]["embedded_stage_process"] is None
            and p["failed_native"]["failed_data_installed"] == 0,
            "Failed329 diagnostics cannot confer native acceptance or installed objects")


def load_spec():
    spec, raw, rec = read_json(HERE / "host-spec.json", 1024 * 1024)
    require(rec["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-n4-spatial-retained329-actions-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm",
            "Wrong exact N4/spatial host specification")
    parent, compact = spec["parent"], spec["compact_parent"]
    require_bound_parent(spec)
    require(compact["artifact"] == {
                "id": 17951617177, "bytes": 622486777,
                "sha256": "5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3"}
            and compact["artifact"]["id"] in spec["forbidden_artifact_ids"]
            and compact["selected_files"] == 211 and compact["regular_files"] == 212
            and compact["selection_record"] is None
            and compact["selection_identity_mode"] == "FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP"
            and compact["primary_artifact"]["id"] == 17951910982,
            "Historical compact authority or no-reacquisition guard differs")
    require(spec["counts"] == {
        "parent_objects": 25,
        "parent_context_files": 60,
        "new_source_compiles": 2,
        "new_object_replays": 2,
        "new_full_audits": 2,
        "new_full_endpoints": 2,
        "explicit_arguments": 16,
        "native_stages": 6,
        "final_objects": 27,
        "final_context_files": 66,
        "accepted_dependency_compiles": 0,
        "accepted_dependency_replays": 0,
        "accepted_dependency_audits": 0,
        "infrastructure_compiles": 0,
        "canonical_ledger_entries_added": 0,
        "current_job_metadata_requests": 1,
        "current329_archive_endpoint_requests": 1,
        "current329_storage_transfers": 1,
        "historical_compact320_archive_requests": 0,
        "historical_current326_archive_requests": 0,
        "historical_archive_requests": 0
},
            "Changed exact N4/spatial six-stage scope")
    require(len(spec["source_files"]) == 11 and spec["native_component_unchanged"] is True
            and spec["recursive_history_copies"] == 0
            and spec["explicit_local_historical_archive_materializations"] == 1,
            "Wrong source or custody scope")
    return spec, raw


def source_preflight(spec, raw):
    require_bound_parent(spec)
    workspace, tmp = root_directory(os.environ["GITHUB_WORKSPACE"]), root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace / safe_relative(w["packet_directory"]), "Wrong exact host directory")
    source = h.current_environment(spec)
    activation, _, arec = read_json(workspace / w["activation_path"], 65536)
    fields = {"schema", "state", "repository", "branch", "workflow_name", "job_key", "job_name",
              "workflow_path", "workflow_git_blob", "spec_git_blob", "controller_git_blob",
              "parent_artifact_id", "base_commit", "root_host_review", "fresh_carrier_clearance",
              "owner_review_82", "owner_review_295", "owner_review_356"}
    require(set(activation) == fields
            and activation["schema"] == "p196-n4-spatial-retained329-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE_CURRENT329_FOR_N4_SPATIAL",
            "Inactive current host activation")
    for field in ("base_commit", "root_host_review", "fresh_carrier_clearance",
                  "owner_review_82", "owner_review_295", "owner_review_356"):
        require(type(activation[field]) is str and re.fullmatch("[0-9a-f]{40}", activation[field]),
                "Current base, source review, or sole carrier clearance is not bound")
    expected = {"repository": spec["repository"], "branch": spec["branch"], "workflow_name": w["name"],
                "job_key": w["job_key"], "job_name": w["job_name"], "workflow_path": w["active_path"],
                "spec_git_blob": SPEC_GIT, "parent_artifact_id": spec["parent"]["artifact"]["id"]}
    require(all(activation[k] == value for k, value in expected.items()), "Wrong activation selection")
    own, own_raw = file_record(HERE / "n4_spatial_host.py", 256 * 1024, True)
    require(own["computed_git_blob"] == activation["controller_git_blob"], "Wrong host controller")
    ast.parse(own_raw.decode("utf-8"), filename="n4_spatial_host.py")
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
                    root_host_review=None, fresh_carrier_clearance=None,
                    owner_review_82=None, owner_review_295=None, owner_review_356=None)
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
    component = verified_module(directory / "fresh2.py", spec["component"]["controller"],
                                "compact25_fresh2_component")
    component_spec, component_raw = component.load_spec()
    expected_record(identity(component_raw), spec["component"]["spec"], "unchanged component spec")
    require(component_spec["limits"] == spec["native_limits"]
            and component_spec["preparation_limits"] == spec["preparation_limits"]
            and component_spec["counts"]["native_stages"] == 6
            and component_spec["counts"]["explicit_arguments"] == 16
            and component_spec["retry_budget"] == spec["component"]["retry_budget"],
            "Frozen fresh2 scope or finite limits changed")
    source.update(base_commit=activation["base_commit"], root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  owner_reviews={name: activation["owner_review_" + name] for name in ("82", "295", "356")})
    source.update(schema="p196-n4-spatial-retained329-source-gate-v1", status="EXACT_SOURCE_GATE_PASSED",
                  source_records=records, changed_paths=changed, activation_record=arec,
                  provider_requests_before_source_gate=0)
    return workspace, tmp, source, component, component_spec, component_raw


class N4SpatialHost(h.RemainingFourHost):
    """Nine unchanged current-job/download/ZIP methods; one explicit current329 admission."""
    def __init__(self, spec, raw, workspace, tmp, source, component, scope, scope_raw):
        self.spec, self.raw, self.workspace, self.tmp, self.source = spec, raw, workspace, tmp, source
        self.component, self.scope, self.scope_raw, self.g = component, scope, scope_raw, component.g
        self.started, self.event_number, self.job_id = time.monotonic(), 0, None
        self.counts = {"current_job_metadata_requests": 0, "parent_archive_endpoint_requests": 0,
                       "parent_storage_transfers": 0}
        self.archive_record, self.prepared, self.gate = None, None, None
        self.compact_record, self.current329_records = None, {}
        self.current329_authenticated = False
        self.parent_validated, self.component_started = False, False
        self.status, self.native_failure = "STARTED_NO_NATIVE_ACCEPTANCE", None
        self.out = tmp / spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(), "Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original", "metadata", "receipts", "source"):
            (self.out / name).mkdir(mode=0o700)
        for relative in ("materialized_input_directory", "runtime_directory", "child_work_directory"):
            target = tmp / spec["paths"][relative]
            require(not target.exists() and not target.is_symlink(), "Existing owned component output")
        new_json(self.out / "receipts/source-preflight.json", source, self.out)
        for relative, rec in source["source_records"].items():
            actual, data = file_record(workspace / safe_relative(relative), rec["bytes"], True)
            expected_record(actual, rec, relative)
            new_bytes(self.out / "source" / safe_relative(relative), data, self.out, readonly=True)

    def event(self, state, **extra):
        self.event_number += 1
        return new_json(self.out / ("receipts/request-event-" + str(self.event_number).zfill(3) + ".json"), {
            **self.source, "schema": "p196-n4-spatial-retained329-request-event-v1", "event": self.event_number,
            "state": state, **self.counts, "historical_archive_endpoint_requests": 0, **extra}, self.out)

    def authenticate_current329(self, path):
        """Authenticate current custody before resolving one historical compact member."""
        require_bound_parent(self.spec)
        p, compact, lim = self.spec["parent"], self.spec["compact_parent"], self.spec["limits"]
        ancestor = p["retained_current326"]
        before = h.fingerprint(path.lstat())
        records = {}
        nested = self.out / self.spec["paths"]["compact_archive"]
        require(not nested.exists() and not nested.is_symlink(), "Retained compact path already exists")
        counts = {"current_job_metadata_requests": 1, "parent_archive_endpoint_requests": 1,
                  "parent_storage_transfers": 1}
        with h.zipfile.ZipFile(path, "r") as archive:
            members = self.normalized_upload_members(
                archive, p["upload_prefix"], p["regular_files"], "current329")
            require(p["binding"]["member"] in members, "Exact current329 binding is absent")
            binding, raw = self.read_member(archive, members[p["binding"]["member"]], p["binding"])
            require(binding["schema"] == p["collector_schema"]
                    and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and binding["source_commit"] == p["source_commit"]
                    and str(binding["run_id"]) == str(p["run_id"])
                    and str(binding["attempt"]) == "1"
                    and binding["copied_files"] == p["payload_files"] == len(binding["files"])
                    and set(members) == set(binding["files"]) | {p["binding"]["member"]}
                    and binding["custody_errors"] == []
                    and binding["unverified_diagnostic_files"] == {}
                    and binding["request_counts_known"] is True
                    and binding["request_counts"] == counts
                    and binding["parent_current326_artifact"] == ancestor["artifact"]
                    and binding["whole_current326_member"] == p["retained_current326_member"]
                    and binding["whole_current326_verified"] is True
                    and binding["retained_compact320_member"] == p["retained_compact_member"]
                    and binding["retained_compact320_verified"] is True
                    and binding["historical_compact320_artifact"] == compact["artifact"]
                    and binding["historical_archive_endpoint_requests"] == 0
                    and binding["recursive_history_copies"] == 0
                    and binding["relocated_once"] == {"input": True, "child": True}
                    and binding["fallback_upload_paths"] == []
                    and binding["collector_provider_requests"] == 0
                    and binding["collector_native_processes"] == 0
                    and binding["native_acceptance_claimed_by_collector"] is False
                    and binding["selected_scope"] == p["native_scope"]
                    and binding["expanded_runtime_upload_required"] is False,
                    "Current329 complete custody or historical compact join differs")
            for field, member in (
                    ("observed_parent_validation", "child/evidence/compact25-validation.json"),
                    ("observed_attempt", "child/evidence/attempt-result.json"),
                    ("exact_runtime_zip_retained", "input/runtime-cache/exact-r95.zip"),
                    ("observed_current326_validation", p["current326_validation_member"]),
                    ("observed_accepted_supplier_validation", "child/evidence/accepted28-validation.json")):
                require(member in binding["files"] and binding[field] == binding["files"][member],
                        "Current329 observed-member pointer differs: " + field)
            require(binding["observed_original18_six_acceptance"] is None
                    and "child/evidence/original18-six-acceptance.json" not in members,
                    "Failed329 must not claim a successful six-module acceptance")
            require(p["retained_compact_member"] in members
                    and p["retained_current326_member"] in members,
                    "A required complete historical carrier is absent")
            new_bytes(self.out / "receipts/current329-binding.original.json", raw, self.out, readonly=True)
            records[p["binding"]["member"]] = identity(raw)
            for member, info in sorted(members.items(), key=lambda item: item[1].header_offset):
                if member == p["binding"]["member"]:
                    continue
                expected = binding["files"][member]
                require(set(expected) == {"bytes", "sha256", "computed_git_blob"}
                        and type(expected["bytes"]) is int and expected["bytes"] >= 0
                        and type(expected["sha256"]) is str
                        and re.fullmatch("[0-9a-f]{64}", expected["sha256"])
                        and type(expected["computed_git_blob"]) is str
                        and re.fullmatch("[0-9a-f]{40}", expected["computed_git_blob"]),
                        "Wrong current329 byte-record schema")
                if member == p["retained_compact_member"]:
                    require(expected["bytes"] == compact["artifact"]["bytes"]
                            and expected["sha256"] == compact["artifact"]["sha256"],
                            "Retained compact320 differs from its exact admitted producer archive")
                    destination = nested
                elif member == p["retained_current326_member"]:
                    require(expected["bytes"] == ancestor["artifact"]["bytes"]
                            and expected["sha256"] == ancestor["artifact"]["sha256"],
                            "Carried original326 archive differs from its exact prior authority")
                    destination = None
                else:
                    require(expected["bytes"] <= lim["individual_nonarchive_bytes"],
                            "Current329 nonselected member exceeds its bound")
                    destination = None
                records[member] = self.stream_member(archive, info, expected, destination)
            require(len(records) == p["regular_files"],
                    "Incomplete current329 full-member authentication")
            expected_record(projected(binding["retained_compact320_record"]),
                            projected(records[p["retained_compact_member"]]),
                            "Original329 collector exact local compact record")
            require("receipts/current326-binding.original.json" in records,
                    "Retained exact original326 binding receipt is absent")
            expected_record(records["receipts/current326-binding.original.json"],
                            projected(ancestor["binding"]), "Historical original326 full binding")
            for member, expected in p["observed_raw_records"].items():
                require(member in records, "Missing authentic failed329 raw member: " + member)
                expected_record(records[member], projected(expected),
                                "Original329 saved raw byte identity " + member)
            for module in [p["failed_native"]["module"], *p["failed_native"]["unstarted_modules"]]:
                require("child/context/" + module.replace(".", "/") + ".olean" not in members,
                        "A failed329 fresh object cannot be treated as admitted custody")
            def original_json(member):
                require(member in records, "Missing pinned current329 raw record: " + member)
                value, body = self.read_member(archive, members[member], records[member])
                new_bytes(self.out / "parent329-records" / safe_relative(member),
                          body, self.out, readonly=True)
                return value
            source = original_json(p["source_gate_member"])
            require(source["schema"] == p["source_gate_schema"]
                    and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and all(source[k] == p[k] for k in ("source_commit", "base_commit", "run_id", "attempt"))
                    and source["repository"] == self.spec["repository"]
                    and source["branch"] == self.spec["branch"]
                    and source["workflow_name"] == p["workflow"]["name"]
                    and source["job_key"] == p["workflow"]["job_key"]
                    and source["job_name"] == p["workflow"]["job_name"]
                    and source["workflow_path"] == p["workflow"]["active_path"]
                    and source["source_records"] == p["reviewed_source_records"]
                    and source["root_host_review"] == p["root_host_review"]
                    and source["fresh_carrier_clearance"] == p["fresh_carrier_clearance"]
                    and source["changed_paths"] == {p["workflow"]["active_path"]: "A",
                                                   p["workflow"]["activation_path"]: "M"}
                    and source["provider_requests_before_source_gate"] == 0,
                    "Current329 exact source/base/workflow binding differs")
            job_binding = original_json(p["current_job_member"])
            jobs = original_json(p["current_jobs_metadata_member"])
            require(job_binding["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"
                    and all(job_binding[k] == p[k] for k in
                            ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
                    "Wrong current329 numeric job observation")
            expected_record(projected(job_binding["raw_metadata_record"]),
                            projected(records[p["current_jobs_metadata_member"]]),
                            "Current329 original current-job metadata")
            job = jobs["jobs"][0]
            require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"]
                    and job["head_sha"] == p["source_commit"]
                    and job["head_branch"] == self.spec["branch"]
                    and job["workflow_name"] == p["workflow"]["name"]
                    and job["name"] == p["workflow"]["job_name"]
                    and job["status"] == "in_progress"
                    and job["url"] == "https://api.github.com/repos/" + self.spec["repository"] +
                        "/actions/jobs/" + str(p["job_id"]),
                    "Current329 original job/source identity differs")
            result = original_json(p["host_result_member"])
            require(result["schema"] == p["original_host_result_schema"]
                    and result["status"] == p["original_host_result_status"]
                    and all(result[k] == p[k] for k in
                            ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and result["failure"] == p["observed_host_failure"]
                    and result["native_failure"] == p["observed_native_failure"]
                    and result["component_started"] is True
                    and result["compact_input_byte_authority_validated"] is True
                    and result["current326_complete_byte_authority_validated"] is True
                    and result["request_counts"] == counts
                    and result["native_scope"] == p["native_scope"]
                    and result["accepted_prefix_recompilations"] == 0
                    and result["accepted_prefix_replays"] == 0
                    and result["canonical_ledger_written"] is False
                    and result["provider_requests_by_component"] == 0
                    and result["historical_archive_endpoint_requests"] == 0,
                    "Current329 host completion/custody record differs")
            expected_record(projected(result["whole_current326_record"]),
                            projected(records[p["retained_current326_member"]]),
                            "Original329 exact carried whole326 observation")
            expected_record(projected(result["retained_compact320_record"]),
                            projected(records[p["retained_compact_member"]]),
                            "Original329 exact retained compact observation")
            prior = original_json(p["current326_validation_member"])
            require(prior["schema"] == "p196-original18-six-current326-transport-validation-v1"
                    and prior["status"] == "WHOLE326_ALL_BOUND_MEMBERS_AND_CARRIED323_COMPACT320_AUTHENTICATED"
                    and prior["source_commit"] == ancestor["source_commit"]
                    and prior["run_id"] == ancestor["run_id"] and prior["job_id"] == ancestor["job_id"]
                    and prior["authenticated_payload_files"] == ancestor["payload_files"]
                    and prior["authenticated_regular_files"] == ancestor["regular_files"]
                    and prior["retained_compact_member"] == "retained/compact320.zip"
                    and prior["historical_compact_artifact"] == compact["artifact"]
                    and prior["historical_compact_provider_requests"] == 0
                    and prior["current326_native_outputs_installed"] == 0
                    and prior["new_component_dependency_scope"] ==
                        "ORIGINAL317_BASE25_PLUS_THREE_SEPARATELY_ADMITTED_COMPONENT_SUPPLIERS"
                    and prior["retained_current323_member"] == "original/current323.zip"
                    and prior["retained_current323_local_copies"] == 0
                    and prior["original326_root_failure_review"] == ancestor["root_failure_review"]
                    and prior["original326_root_custody_record"] == ancestor["root_custody_record"]
                    and prior["original326_native_accepted_modules"] == 0
                    and prior["original326_post_failed_stage_context_claim"] is None
                    and prior["N4_partial_ilean_installed"] is False
                    and prior["new_component_native_parent"] == self.scope["admitted_parent"]
                    and prior["current326_native_acceptance_recomputed"] is False
                    and prior["whole326_retained_without_relabeling"] is True,
                    "Original329 carried326 validation correspondence differs")
            expected_record(projected(prior["whole_current326_record"]),
                            projected(records[p["retained_current326_member"]]),
                            "Historical326 validation to actual carried bytes")
            expected_record(projected(prior["original326_binding_record"]),
                            projected(ancestor["binding"]), "Historical326 original binding identity")
            expected_record(projected(prior["retained_compact_record"]),
                            projected(records[p["retained_compact_member"]]),
                            "Historical326 compact identity retained through329")
            require(prior["retained_current323_record"]["bytes"] ==
                        ancestor["retained_current323"]["artifact"]["bytes"]
                    and prior["retained_current323_record"]["sha256"] ==
                        ancestor["retained_current323"]["artifact"]["sha256"],
                    "Preserved historical323 record differs; no historical archive is copied")
            attempt = original_json("child/evidence/attempt-result.json")
            failed_stage = original_json("child/evidence/stage-results/01-compile.json")
            stage_input = original_json("child/evidence/stage-inputs/01-compile.json")
            process = original_json("child/evidence/stages/01-compile/process-result.json")
            merged = original_json("child/evidence/accepted28-validation.json")
            restored = original_json("child/evidence/compact25-validation.json")
            compiler = original_json("child/evidence/compiler-before-native.json")
            require(attempt["schema"] == "p196-original18-six-return-oldest-attempt-v1"
                    and attempt["status"] == p["original_host_result_status"]
                    and all(attempt[k] == p[k] for k in
                            ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and attempt["failure"] == p["observed_native_failure"]
                    and attempt["last_started_stage"] == "01-compile"
                    and attempt["accepted_fresh_modules"] == {}
                    and attempt["present_fresh_objects"] == {}
                    and attempt["partial_object_presence_is_not_acceptance"] is True
                    and attempt["retained_prefix_native_runs"] == 0
                    and attempt["provider_requests_by_component"] == 0
                    and attempt["canonical_ledger_written"] is False
                    and attempt["raw_export_errors"] == []
                    and len(attempt["completed_stage_records"]) == 1,
                    "Original329 failed attempt differs or claims new acceptance")
            completed = attempt["completed_stage_records"][0]
            require(completed["name"] == "01-compile" and completed["kind"] == "compile"
                    and completed["status"] == "FAILED"
                    and completed["module"] == p["failed_native"]["module"],
                    "Original329 executed more than the one failed compile")
            expected_record(projected(completed["record"]),
                            records["child/evidence/stage-results/01-compile.json"],
                            "Original329 exact failed stage receipt")
            require(failed_stage["schema"] == "p196-original18-native-stage-v1"
                    and failed_stage["status"] == "FAILED" and failed_stage["kind"] == "compile"
                    and failed_stage["module"] == p["failed_native"]["module"]
                    and failed_stage["process"] is None and failed_stage["context_after"] is None
                    and failed_stage["observed_axioms"] is None
                    and failed_stage["canonical_replay_key"] is None
                    and failed_stage["ledger_written"] is False
                    and failed_stage["trace_synthesized"] is False
                    and stage_input["module"] == p["failed_native"]["module"]
                    and stage_input["source"]["git_blob"] == p["failed_native"]["source"]
                    and stage_input["context_before"] == failed_stage["context_before"]
                    and len(failed_stage["context_before"]) == 83
                    and sum(k.endswith(".olean") for k in failed_stage["context_before"]) == 28,
                    "Original329 failed-stage boundary or exact pre-stage context differs")
            require(process["schema"] == "p196-original18-owned-stage-result-v1"
                    and process["name"] == "01-compile" and process["status"] == "FAILED"
                    and process["source_commit"] == p["source_commit"]
                    and process["returncode"] == 1 and process["timed_out"] is False
                    and process["warning_seen"] is False and process["stream_limit_exceeded"] is False
                    and process["raw_streams_complete"] is True and process["cleanup_error"] is None
                    and process["elapsed_seconds"] == float(p["failed_native"]["elapsed_seconds_literal"])
                    and process["command"] == failed_stage["command"],
                    "Original329 original process result differs")
            for stream in ("stdout", "stderr"):
                expected_record(projected(process[stream]),
                                records["child/evidence/stages/01-compile/" + stream + ".bin"],
                                "Original329 exact failed compiler " + stream)
            require(restored["schema"] == "p196-original18-six-base-parent-validation-v1"
                    and restored["status"] == "EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED"
                    and restored["native_parent"] == self.scope["admitted_parent"]
                    and restored["retained_objects"] == 25 and restored["retained_context_files"] == 60
                    and len(restored["parent_object_epoch"]) == 25
                    and len(restored["parent_context_epoch"]) == 60
                    and all(failed_stage["context_before"][k] == v
                            for k, v in restored["parent_context_epoch"].items())
                    and restored["accepted_object_recompilations"] == 0
                    and restored["accepted_object_replays"] == 0
                    and restored["provider_requests_by_component"] == 0
                    and restored["runtime_provider_requests"] == 0
                    and restored["canonical_ledger_written"] is False,
                    "Original329 exact historical25 restoration or pre-stage correspondence differs")
            expected_record(projected(restored["whole_compact_record"]),
                            records[p["retained_compact_member"]],
                            "Original329 restored25 compact bytes")
            require(merged["schema"] == "p196-original18-six-accepted-supplier-merge-v1"
                    and merged["status"] == "EXACT28_ACCEPTED_OBJECTS_AND71_CONTEXT_FILES_RESTORED"
                    and merged["base_native317"] == self.scope["admitted_parent"]
                    and merged["base_parent_context"] == restored["parent_context_epoch"]
                    and merged["base_parent_objects"] == restored["parent_object_epoch"]
                    and len(merged["merged_context"]) == 71 and len(merged["merged_objects"]) == 28
                    and all(failed_stage["context_before"][k] == v
                            for k, v in merged["merged_context"].items())
                    and all(failed_stage["context_before"][k.replace(".", "/") + ".olean"] == v
                            for k, v in merged["merged_objects"].items())
                    and merged["accepted_source_compiles"] == 0
                    and merged["accepted_object_replays"] == 0
                    and merged["accepted_audit_reruns"] == 0
                    and merged["canonical_entries_added"] == 0
                    and merged["new_mathematical_credit"] == 0
                    and merged["provider_requests"] == 0
                    and merged["trace_synthesized"] is False
                    and merged["historical_receipt_bytes_preserved"] is True,
                    "Historical329 supplier merge or exact pre-stage correspondence differs")
            require(compiler["schema"] == "p196-original18-exact-compiler-observation-v1"
                    and compiler["status"] == "EXACT_VERSION_PASSED"
                    and compiler["phase"] == "before-native"
                    and compiler["process"]["status"] == "PASS"
                    and compiler["process"]["returncode"] == 0
                    and compiler["process"]["source_commit"] == p["source_commit"],
                    "Original329 strict pre-native compiler observation differs")
        require(h.fingerprint(path.lstat()) == before,
                "Current329 archive changed during complete-member authentication")
        self.compact_record = file_record(nested, compact["artifact"]["bytes"], tick=self.remaining)
        expected_record(self.compact_record, records[p["retained_compact_member"]],
                        "Recovered unchanged compact320 archive")
        self.current329_authenticated = True
        self.current329_records = records
        new_json(self.out / "receipts/current329-complete-authentication.json", {
            "schema": "p196-n4-spatial-current329-transport-validation-v1",
            "status": "WHOLE329_ALL_BOUND_MEMBERS_AND_CARRIED326_COMPACT320_AUTHENTICATED",
            "source_commit": p["source_commit"], "run_id": p["run_id"], "job_id": p["job_id"],
            "whole_current329_record": self.archive_record,
            "original329_binding_record": records[p["binding"]["member"]],
            "authenticated_payload_files": p["payload_files"],
            "authenticated_regular_files": len(records),
            "retained_compact_member": p["retained_compact_member"],
            "retained_compact_record": self.compact_record,
            "historical_compact_artifact": compact["artifact"],
            "historical_compact_provider_requests": 0,
            "current329_native_outputs_installed": 0,
            "new_component_dependency_scope": "EXACT_ORIGINAL317_PARENT25",
            "retained_current326_member": p["retained_current326_member"],
            "retained_current326_record": records[p["retained_current326_member"]],
            "retained_current326_local_copies": 0,
            "original329_root_custody_record": p["custody329_record"],
            "original329_terminal_observation": p["terminal_observation"],
            "original329_raw_index": p["raw_index"],
            "original329_native_accepted_modules": 0,
            "original329_post_failed_stage_context_claim": None,
            "failed_six_objects_installed": False,
            "historical_N4_partial_ilean_installed": False,
            "new_component_native_parent": self.scope["admitted_parent"],
            "current329_native_acceptance_recomputed": False,
            "whole329_retained_without_relabeling": True}, self.out)
        self.remaining()
        self.event("WHOLE329_AND_EXACT_LOCAL_COMPACT320_AUTHENTICATED")
    def actual_component_binding(self):
        require(self.current329_authenticated and self.compact_record is not None,
                "Current329 and its exact local compact must authenticate before binding")
        directory = self.workspace / safe_relative(self.spec["component"]["directory"])
        rec, body = file_record(directory / "run-binding.inactive.json",
                                self.spec["component"]["binding_template"]["bytes"], True)
        expected_record(rec, projected(self.spec["component"]["binding_template"]), "frozen component template")
        binding = json.loads(body)
        require(binding["state"] == "INACTIVE_SOURCE_ONLY_OWNER_REVIEW_AND_EXECUTION_UNBOUND"
                and binding["parent"] == self.scope["admitted_parent"],
                "Wrong exact inactive component")
        for name in ("source_commit", "base_commit", "run_id", "job_id", "attempt", "workflow_name",
                     "job_name", "root_input_review", "input_root", "runtime_root",
                     "whole_current_carrier_custody", "whole_compact_carrier_custody"):
            require(binding[name] is None, "Inactive component contains guessed current authority")
        parent = self.spec["compact_parent"]
        compact = dict(binding["compact_parent"])
        require(compact["status"] == "UNBOUND_NO_COMPACT_ARCHIVE_OBSERVED"
                and all(compact[name] is None for name in (
                    "source_commit", "base_commit", "run_id", "job_id", "attempt", "artifact_id",
                    "archive_record", "selection_record", "primary_binding_record", "selected_files",
                    "archive_files", "primary_artifact_id", "primary_archive_record", "root_custody_review")),
                "Inactive compact input contains guessed measured fields")
        compact.update(
            status="ROOT_AUTHENTICATED_COMPACT25_CUSTODY",
            source_commit=parent["source_commit"], base_commit=parent["base_commit"],
            run_id=parent["run_id"], job_id=parent["job_id"], attempt=parent["attempt"],
            artifact_id=parent["artifact"]["id"],
            archive_record={k: parent["artifact"][k] for k in ("bytes", "sha256")},
            selection_record=parent["selection_record"],
            selection_identity_mode=parent["selection_identity_mode"],
            primary_binding_record=parent["primary_binding_record"],
            selected_files=parent["selected_files"], archive_files=parent["regular_files"],
            primary_artifact_id=parent["primary_artifact"]["id"],
            primary_archive_record={k: parent["primary_artifact"][k] for k in ("bytes", "sha256")},
            root_custody_review=parent["root_custody_review"])
        binding.update(
            state="ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_TWO_FRESH",
            source_commit=self.source["source_commit"], base_commit=self.source["base_commit"],
            run_id=self.source["run_id"], job_id=self.job_id, attempt=1,
            workflow_name=self.spec["workflow"]["name"], job_name=self.spec["workflow"]["job_key"],
            root_input_review=self.source["root_host_review"], compact_parent=compact,
            whole_compact_carrier_custody=str(self.out / self.spec["paths"]["compact_archive"]))
        self.component.check_binding(binding, self.scope)
        path = self.out / "receipts/current-component-binding.json"
        raw = h.json_bytes(binding)
        new_bytes(path, raw, self.out, readonly=True)
        return binding, raw, path

    def execute_component(self):
        binding, original_binding_raw, binding_path = self.actual_component_binding()
        self.remaining()
        try:
            prepared = self.component.CompactInput(self.scope, binding)
            self.prepared = prepared
            prepared.authenticate().materialize_runtime()
            self.remaining()
            require(prepared.root == self.tmp / self.spec["paths"]["materialized_input_directory"]
                    and prepared.runtime == self.tmp / self.spec["paths"]["runtime_directory"]
                    and prepared.archive == self.out / self.spec["paths"]["compact_archive"],
                    "Component uses another physical input/runtime/carrier path")
            for relative, expected in self.source["source_records"].items():
                current = file_record(self.workspace / safe_relative(relative), expected["bytes"], tick=self.remaining)
                expected_record(current, expected, "pre-native source " + relative)
            binding = dict(binding)
            binding.update(input_root=str(prepared.root), runtime_root=str(prepared.runtime),
                           whole_current_carrier_custody=str(prepared.archive))
            bound_raw = h.json_bytes(binding)
            new_bytes(self.out / "receipts/materialized-component-binding.json", bound_raw, self.out, readonly=True)
            gate = self.component.FreshTwo(self.scope, self.scope_raw, binding, bound_raw, prepared)
            self.gate = gate
            self.g.write_new(gate.evidence / "binding.root.original.json", original_binding_raw, True)
            for relative, expected in self.source["source_records"].items():
                path = self.workspace / safe_relative(relative)
                protected = self.g.file_record(path, expected["bytes"])
                self.g.require_identity(protected, self.component.pin(expected), "protected current source " + relative)
                gate.protected_inputs[str(path)] = protected
            gate.protected_inputs[str(binding_path)] = self.g.file_record(binding_path, len(original_binding_raw))
            self.remaining()
            self.parent_validated = True
            self.component_started = True
            self.status = "RUNNING_ONLY_TWO_NEW_COMPILES_REPLAYS_AND_FULL_AUDITS"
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
            require(failure is None and not gate.export_errors,
                    "Fresh two-module gate failed; exact original stage streams remain retained")
            self.status = gate.status
        except BaseException as error:
            if self.gate is None and self.prepared is not None:
                new_json(self.out / "receipts/component-preparation-failure.json", {
                    "schema": "p196-n4-spatial-retained329-host-preparation-failure-v1",
                    "status": "FAILED_BEFORE_NATIVE", "failure": failure_record(error),
                    "provider_requests_by_component": 0, "native_processes": 0,
                    "whole_compact_remains_at": str(self.prepared.archive)}, self.out)
            raise

    def run(self):
        require_bound_parent(self.spec)
        token = os.environ.get("GH_TOKEN", "")
        require(token, "Current metadata and the single current329 carrier need the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_current329(path)
        self.execute_component()

    def close(self, failure):
        new_json(self.out / "receipts/host-result.json", {
            "schema": "p196-n4-spatial-retained329-host-result-v1",
            "status": self.status if failure is None else "FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE",
            **{k: self.source[k] for k in ("source_commit", "base_commit", "run_id", "attempt")},
            "job_id": self.job_id, "failure": failure, "native_failure": self.native_failure,
            "component_started": self.component_started, "request_counts": self.counts,
            "whole_current329_record": self.archive_record,
            "retained_compact320_record": self.compact_record,
            "current329_complete_byte_authority_validated": self.current329_authenticated,
            "compact_input_byte_authority_validated": self.parent_validated,
            "native_scope": self.spec["component"]["unchanged_scope"],
            "accepted_prefix_recompilations": 0, "accepted_prefix_replays": 0,
            "canonical_ledger_written": False, "provider_requests_by_component": 0,
            "historical_archive_endpoint_requests": 0,
            "elapsed_seconds": time.monotonic() - self.started}, self.out)


def collect(spec):
    """Retain complete or partial current329, the resolved compact, and the whole child including N4 ilean."""
    started = time.monotonic()
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = tmp / spec["paths"]["output_directory"]
    if not out.exists():
        require(not out.is_symlink(), "Redirected output root")
        out.mkdir(mode=0o700)
    root_directory(str(out))
    binding_path = out / spec["paths"]["binding"]
    require(not binding_path.exists() and not binding_path.is_symlink(), "Collection is single-use")
    files, unverified, errors, counts = {}, {}, [], None
    relocation = {"input": False, "child": False}
    fallback = []
    def remaining():
        require(time.monotonic() - started < spec["limits"]["collection_wall_seconds"],
                "Finite collection deadline exhausted")
    # Observe the small original counter before any large file hash.
    try:
        events = sorted((out / "receipts").glob("request-event-*.json"))
        require(len(events) <= 64, "Unbounded current request events")
        if events:
            observed, _, _ = read_json(events[-1], 128 * 1024)
            names = ("current_job_metadata_requests", "parent_archive_endpoint_requests", "parent_storage_transfers")
            require(observed["schema"] == "p196-n4-spatial-retained329-request-event-v1"
                    and observed["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(observed["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and observed["attempt"] == 1
                    and all(type(observed[k]) is int and observed[k] in (0, 1) for k in names)
                    and observed["parent_storage_transfers"] <= observed["parent_archive_endpoint_requests"],
                    "Wrong measured single-request counter")
            counts = {k: observed[k] for k in names}
    except BaseException as error:
        errors.append({"phase": "small-request-counter", **failure_record(error)})
    # Rename each owned tree once; a failed rename leaves its original upload path intact.
    for kind, current, selected in (
            ("input", "materialized_input_directory", "materialized_input_output"),
            ("child", "child_work_directory", "child_directory")):
        path = tmp / spec["paths"][current]
        target = out / spec["paths"][selected]
        if path.exists() or path.is_symlink():
            try:
                root_directory(str(path))
                require(not target.exists() and not target.is_symlink(), "Existing selected output tree")
                require(path.stat().st_dev == out.stat().st_dev, "Cross-device custody relocation")
                os.rename(path, target)
                relocation[kind] = True
            except BaseException as error:
                fallback.append(str(path))
                errors.append({"phase": kind + "-relocation", **failure_record(error)})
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
                    require(total <= spec["limits"]["collection_total_bytes"],
                            "Total current custody exceeds its explicit byte bound")
                    files[member] = rec
                except BaseException as error:
                    unverified[member] = {"classification": "UNVERIFIED_DIAGNOSTIC_BYTES",
                        "observed_bytes": path.lstat().st_size, "retained_in_output": True,
                        "error": failure_record(error)}
        remaining()
    except BaseException as error:
        errors.append({"phase": "whole-output-inventory", **failure_record(error)})
    art = spec["parent"]["artifact"]
    verified = False
    if spec["paths"]["archive"] in files:
        rec = files[spec["paths"]["archive"]]
        verified = rec["bytes"] == art["bytes"] and rec["sha256"] == art["sha256"]
        if not verified or spec["paths"]["partial"] in files:
            errors.append({"phase": "whole-current329-identity", "message": "Wrong complete versus partial custody"})
    compact_verified = False
    compact_record = files.get(spec["paths"]["compact_archive"])
    if compact_record is not None:
        expected = spec["compact_parent"]["artifact"]
        compact_verified = compact_record["bytes"] == expected["bytes"] and compact_record["sha256"] == expected["sha256"]
        if not compact_verified:
            errors.append({"phase": "retained-compact320-identity", "message": "Wrong resolved historical compact"})
    result = {
        "schema": "p196-n4-spatial-retained329-complete-custody-v1",
        "status": "COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts": counts, "request_counts_known": counts is not None,
        "parent_current329_artifact": art,
        "whole_current329_member": spec["paths"]["archive"] if verified else None,
        "whole_current329_verified": verified,
        "retained_compact320_member": spec["paths"]["compact_archive"] if compact_verified else None,
        "retained_compact320_record": compact_record,
        "retained_compact320_verified": compact_verified,
        "historical_compact320_artifact": spec["compact_parent"]["artifact"],
        "historical_archive_endpoint_requests": 0,
        "recursive_history_copies": 0, "relocated_once": relocation,
        "fallback_upload_paths": fallback, "files": files, "copied_files": len(files),
        "unverified_diagnostic_files": unverified, "custody_errors": errors,
        "collector_provider_requests": 0, "collector_native_processes": 0,
        "native_acceptance_claimed_by_collector": False,
        "observed_parent_validation": files.get("child/evidence/compact25-validation.json"),
        "observed_fresh2_acceptance": files.get("child/evidence/fresh2-acceptance.json"),
        "observed_attempt": files.get("child/evidence/attempt-result.json"),
        "selected_scope": spec["component"]["unchanged_scope"],
        "observed_current329_validation": files.get("receipts/current329-complete-authentication.json"),
        "observed_N4_ilean": files.get(spec["component"]["N4_auxiliary_ilean"]["path"]),
        "observed_N4_ilean_receipt": files.get(spec["component"]["N4_auxiliary_ilean"]["receipt"]),
        "expanded_runtime_upload_required": False,
        "exact_runtime_zip_retained": files.get("input/runtime-cache/exact-r95.zip")}
    rec = new_json(binding_path, result, out)
    print("N4_SPATIAL329_CUSTODY " + json.dumps({
        "status": result["status"], "binding_record": rec, "files": len(files),
        "unverified_files": len(unverified), "custody_errors": len(errors),
        "whole_current329_verified": verified, "retained_compact320_verified": compact_verified,
        "request_counts": counts,
        "fallback_upload_paths": fallback, "native_acceptance": False},
        sort_keys=True, separators=(",", ":")), flush=True)
    require(not errors and not unverified, "Partial current custody; all available files remain uploaded")


def main():
    spec, raw = load_spec()
    args = sys.argv[1:]
    require(args in (["preflight"], ["run"], ["collect"]), "Use preflight, run, or collect")
    if args == ["collect"]:
        collect(spec)
        return 0
    workspace, tmp, source, component, scope, scope_raw = source_preflight(spec, raw)
    if args == ["preflight"]:
        print("N4_SPATIAL329_SOURCE " + json.dumps({
            "status": source["status"], "source_commit": source["source_commit"],
            "selected_files": len(source["source_records"]), "provider_requests": 0,
            "new_modules": 2, "full_endpoints": 2, "explicit_arguments": 16}, sort_keys=True), flush=True)
        return 0
    host = N4SpatialHost(spec, raw, workspace, tmp, source, component, scope, scope_raw)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("N4_SPATIAL329_HOST_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
    require(failure is None, "Current host failed; compact and raw evidence remain retained")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
