#!/usr/bin/env python3
"""One current323 carrier; exact retained compact320; unchanged N4/spatial two-leaf component."""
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
SPEC_GIT = "7ad6364b0d2eaea098adf7eaaa6342049f3269a1"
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


h = verified_module(HERE / "helpers/custody_transport.py", TRANSPORT, "n4_spatial_retained323_transport")
require, identity, projected = h.require, h.identity, h.projected
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json, read_json = h.file_record, h.new_bytes, h.new_json, h.read_json
expected_record, failure_record = h.expected_record, h.failure_record


def load_spec():
    spec, raw, rec = read_json(HERE / "host-spec.json", 1024 * 1024)
    require(rec["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-n4-spatial-retained323-actions-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm",
            "Wrong exact N4/spatial host specification")
    parent, compact = spec["parent"], spec["compact_parent"]
    require(parent["artifact"] == {
                "id": 17953300472, "bytes": 1305798291,
                "sha256": "f7485a1328bc9607183d47e614e1eab7ea94b0a7de0fd6d51ff271f972f1888c"}
            and parent["artifact"]["id"] not in spec["forbidden_artifact_ids"]
            and parent["binding"]["computed_git_blob"] == "4005d12e8fcbd6e480f04f4ceed8c62da5c5c714"
            and parent["payload_files"] == 461 and parent["regular_files"] == 462
            and parent["upload_prefix"] == "p196-compact25-fresh2-host-evidence/",
            "Wrong sole current323 transport authority")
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
        "current323_archive_endpoint_requests": 1,
        "current323_storage_transfers": 1,
        "historical_compact320_archive_requests": 0,
        "historical_archive_requests": 0
},
            "Changed exact N4/spatial six-stage scope")
    require(len(spec["source_files"]) == 11 and spec["native_component_unchanged"] is True
            and spec["recursive_history_copies"] == 0
            and spec["explicit_local_historical_archive_materializations"] == 1,
            "Wrong source or custody scope")
    return spec, raw


def source_preflight(spec, raw):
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
            and activation["schema"] == "p196-n4-spatial-retained323-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE_CURRENT323_FOR_N4_SPATIAL",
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
            and component_spec["counts"]["explicit_arguments"] == 16,
            "Frozen fresh2 scope or finite limits changed")
    source.update(base_commit=activation["base_commit"], root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  owner_reviews={name: activation["owner_review_" + name] for name in ("82", "295", "356")})
    source.update(schema="p196-n4-spatial-retained323-source-gate-v1", status="EXACT_SOURCE_GATE_PASSED",
                  source_records=records, changed_paths=changed, activation_record=arec,
                  provider_requests_before_source_gate=0)
    return workspace, tmp, source, component, component_spec, component_raw


class N4SpatialHost(h.RemainingFourHost):
    """Nine unchanged current-job/download/ZIP methods; one explicit current323 admission."""
    def __init__(self, spec, raw, workspace, tmp, source, component, scope, scope_raw):
        self.spec, self.raw, self.workspace, self.tmp, self.source = spec, raw, workspace, tmp, source
        self.component, self.scope, self.scope_raw, self.g = component, scope, scope_raw, component.g
        self.started, self.event_number, self.job_id = time.monotonic(), 0, None
        self.counts = {"current_job_metadata_requests": 0, "parent_archive_endpoint_requests": 0,
                       "parent_storage_transfers": 0}
        self.archive_record, self.prepared, self.gate = None, None, None
        self.compact_record, self.current323_records = None, {}
        self.current323_authenticated = False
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
            **self.source, "schema": "p196-n4-spatial-retained323-request-event-v1", "event": self.event_number,
            "state": state, **self.counts, "historical_archive_endpoint_requests": 0, **extra}, self.out)

    def authenticate_current323(self, path):
        """Authenticate current custody before resolving one historical compact member."""
        p, compact, lim = self.spec["parent"], self.spec["compact_parent"], self.spec["limits"]
        before = h.fingerprint(path.lstat())
        records = {}
        nested = self.out / self.spec["paths"]["compact_archive"]
        require(not nested.exists() and not nested.is_symlink(), "Retained compact path already exists")
        counts = {"current_job_metadata_requests": 1, "parent_archive_endpoint_requests": 1,
                  "parent_storage_transfers": 1}
        with h.zipfile.ZipFile(path, "r") as archive:
            members = self.normalized_upload_members(
                archive, p["upload_prefix"], p["regular_files"], "current323")
            require(p["binding"]["member"] in members, "Exact current323 binding is absent")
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
                    and binding["parent_compact_artifact"] == compact["artifact"]
                    and binding["whole_compact_member"] == p["retained_compact_member"]
                    and binding["whole_compact_verified"] is True
                    and binding["historical_archive_endpoint_requests"] == 0
                    and binding["recursive_history_copies"] == 0
                    and binding["relocated_once"] == {"input": True, "child": True}
                    and binding["fallback_upload_paths"] == []
                    and binding["collector_provider_requests"] == 0
                    and binding["collector_native_processes"] == 0
                    and binding["native_acceptance_claimed_by_collector"] is False
                    and binding["selected_scope"] == p["native_scope"]
                    and binding["expanded_runtime_upload_required"] is False,
                    "Current323 complete custody or historical compact join differs")
            for field, member in (
                    ("observed_parent_validation", "child/evidence/compact25-validation.json"),
                    ("observed_fresh2_acceptance", "child/evidence/fresh2-acceptance.json"),
                    ("observed_attempt", "child/evidence/attempt-result.json"),
                    ("exact_runtime_zip_retained", "input/runtime-cache/exact-r95.zip")):
                require(member in binding["files"] and binding[field] == binding["files"][member],
                        "Current323 observed-member pointer differs: " + field)
            require(p["retained_compact_member"] in members,
                    "The unchanged whole compact320 archive is absent")
            new_bytes(self.out / "receipts/current323-binding.original.json", raw, self.out, readonly=True)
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
                        "Wrong current323 byte-record schema")
                if member == p["retained_compact_member"]:
                    require(expected["bytes"] == compact["artifact"]["bytes"]
                            and expected["sha256"] == compact["artifact"]["sha256"],
                            "Retained compact320 differs from its exact admitted producer archive")
                    destination = nested
                else:
                    require(expected["bytes"] <= lim["individual_nonarchive_bytes"],
                            "Current323 nonselected member exceeds its bound")
                    destination = None
                records[member] = self.stream_member(archive, info, expected, destination)
            require(len(records) == p["regular_files"],
                    "Incomplete current323 full-member authentication")
            def original_json(member):
                require(member in records, "Missing pinned current323 raw record: " + member)
                value, body = self.read_member(archive, members[member], records[member])
                new_bytes(self.out / "parent323-records" / safe_relative(member),
                          body, self.out, readonly=True)
                return value
            source = original_json(p["source_gate_member"])
            require(source["schema"] == "p196-compact25-two-fresh-source-gate-v1"
                    and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and all(source[k] == p[k] for k in ("source_commit", "base_commit", "run_id", "attempt"))
                    and source["repository"] == self.spec["repository"]
                    and source["branch"] == self.spec["branch"]
                    and source["workflow_name"] == p["workflow"]["name"]
                    and source["job_key"] == p["workflow"]["job_key"]
                    and source["job_name"] == p["workflow"]["job_name"]
                    and source["workflow_path"] == p["workflow"]["active_path"]
                    and source["source_records"] == p["reviewed_source_records"]
                    and source["changed_paths"] == {p["workflow"]["active_path"]: "A",
                                                   p["workflow"]["activation_path"]: "M"}
                    and source["provider_requests_before_source_gate"] == 0,
                    "Current323 exact source/base/workflow binding differs")
            job_binding = original_json(p["current_job_member"])
            jobs = original_json(p["current_jobs_metadata_member"])
            require(job_binding["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"
                    and all(job_binding[k] == p[k] for k in
                            ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
                    "Wrong current323 numeric job observation")
            expected_record(projected(job_binding["raw_metadata_record"]),
                            projected(records[p["current_jobs_metadata_member"]]),
                            "Current323 original current-job metadata")
            job = jobs["jobs"][0]
            require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"]
                    and job["head_sha"] == p["source_commit"]
                    and job["head_branch"] == self.spec["branch"]
                    and job["workflow_name"] == p["workflow"]["name"]
                    and job["name"] == p["workflow"]["job_name"]
                    and job["status"] == "in_progress"
                    and job["url"] == "https://api.github.com/repos/" + self.spec["repository"] +
                        "/actions/jobs/" + str(p["job_id"]),
                    "Current323 original job/source identity differs")
            result = original_json(p["host_result_member"])
            require(result["schema"] == p["original_host_result_schema"]
                    and result["status"] == p["original_host_success_status"]
                    and all(result[k] == p[k] for k in
                            ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and result["failure"] is None and result["native_failure"] is None
                    and result["component_started"] is True
                    and result["compact_input_byte_authority_validated"] is True
                    and result["request_counts"] == counts
                    and result["native_scope"] == p["native_scope"]
                    and result["accepted_prefix_recompilations"] == 0
                    and result["accepted_prefix_replays"] == 0
                    and result["canonical_ledger_written"] is False
                    and result["provider_requests_by_component"] == 0
                    and result["historical_archive_endpoint_requests"] == 0,
                    "Current323 host completion/custody record differs")
            expected_record(projected(result["whole_compact_record"]),
                            projected(records[p["retained_compact_member"]]),
                            "Original323 exact whole compact observation")
        require(h.fingerprint(path.lstat()) == before,
                "Current323 archive changed during complete-member authentication")
        self.compact_record = file_record(nested, compact["artifact"]["bytes"], tick=self.remaining)
        expected_record(self.compact_record, records[p["retained_compact_member"]],
                        "Recovered unchanged compact320 archive")
        self.current323_authenticated = True
        self.current323_records = records
        new_json(self.out / "receipts/current323-complete-authentication.json", {
            "schema": "p196-n4-spatial-current323-transport-validation-v1",
            "status": "WHOLE323_ALL462_MEMBERS_AND_RETAINED_COMPACT320_AUTHENTICATED",
            "source_commit": p["source_commit"], "run_id": p["run_id"], "job_id": p["job_id"],
            "whole_current323_record": self.archive_record,
            "original323_binding_record": records[p["binding"]["member"]],
            "authenticated_payload_files": p["payload_files"],
            "authenticated_regular_files": len(records),
            "retained_compact_member": p["retained_compact_member"],
            "retained_compact_record": self.compact_record,
            "historical_compact_artifact": compact["artifact"],
            "historical_compact_provider_requests": 0,
            "current323_native_outputs_installed": 0,
            "new_component_dependency_scope": "EXACT_ORIGINAL317_PARENT25",
            "new_component_native_parent": self.scope["admitted_parent"],
            "current323_native_acceptance_recomputed": False,
            "whole323_retained_without_relabeling": True}, self.out)
        self.remaining()
        self.event("WHOLE323_AND_EXACT_LOCAL_COMPACT320_AUTHENTICATED")

    def actual_component_binding(self):
        require(self.current323_authenticated and self.compact_record is not None,
                "Current323 and its exact local compact must authenticate before binding")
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
                    "schema": "p196-n4-spatial-retained323-host-preparation-failure-v1",
                    "status": "FAILED_BEFORE_NATIVE", "failure": failure_record(error),
                    "provider_requests_by_component": 0, "native_processes": 0,
                    "whole_compact_remains_at": str(self.prepared.archive)}, self.out)
            raise

    def run(self):
        token = os.environ.get("GH_TOKEN", "")
        require(token, "Current metadata and the single current323 carrier need the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_current323(path)
        self.execute_component()

    def close(self, failure):
        new_json(self.out / "receipts/host-result.json", {
            "schema": "p196-n4-spatial-retained323-host-result-v1",
            "status": self.status if failure is None else "FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE",
            **{k: self.source[k] for k in ("source_commit", "base_commit", "run_id", "attempt")},
            "job_id": self.job_id, "failure": failure, "native_failure": self.native_failure,
            "component_started": self.component_started, "request_counts": self.counts,
            "whole_current323_record": self.archive_record,
            "retained_compact320_record": self.compact_record,
            "current323_complete_byte_authority_validated": self.current323_authenticated,
            "compact_input_byte_authority_validated": self.parent_validated,
            "native_scope": self.spec["component"]["unchanged_scope"],
            "accepted_prefix_recompilations": 0, "accepted_prefix_replays": 0,
            "canonical_ledger_written": False, "provider_requests_by_component": 0,
            "historical_archive_endpoint_requests": 0,
            "elapsed_seconds": time.monotonic() - self.started}, self.out)


def collect(spec):
    """Retain complete or partial current323, the resolved compact, and the whole child including N4 ilean."""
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
            require(observed["schema"] == "p196-n4-spatial-retained323-request-event-v1"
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
            errors.append({"phase": "whole-current323-identity", "message": "Wrong complete versus partial custody"})
    compact_verified = False
    compact_record = files.get(spec["paths"]["compact_archive"])
    if compact_record is not None:
        expected = spec["compact_parent"]["artifact"]
        compact_verified = compact_record["bytes"] == expected["bytes"] and compact_record["sha256"] == expected["sha256"]
        if not compact_verified:
            errors.append({"phase": "retained-compact320-identity", "message": "Wrong resolved historical compact"})
    result = {
        "schema": "p196-n4-spatial-retained323-complete-custody-v1",
        "status": "COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts": counts, "request_counts_known": counts is not None,
        "parent_current323_artifact": art,
        "whole_current323_member": spec["paths"]["archive"] if verified else None,
        "whole_current323_verified": verified,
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
        "observed_current323_validation": files.get("receipts/current323-complete-authentication.json"),
        "observed_N4_ilean": files.get(spec["component"]["N4_auxiliary_ilean"]["path"]),
        "observed_N4_ilean_receipt": files.get(spec["component"]["N4_auxiliary_ilean"]["receipt"]),
        "expanded_runtime_upload_required": False,
        "exact_runtime_zip_retained": files.get("input/runtime-cache/exact-r95.zip")}
    rec = new_json(binding_path, result, out)
    print("N4_SPATIAL323_CUSTODY " + json.dumps({
        "status": result["status"], "binding_record": rec, "files": len(files),
        "unverified_files": len(unverified), "custody_errors": len(errors),
        "whole_current323_verified": verified, "retained_compact320_verified": compact_verified,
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
        print("N4_SPATIAL323_SOURCE " + json.dumps({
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
        print("N4_SPATIAL323_HOST_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
    require(failure is None, "Current host failed; compact and raw evidence remain retained")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
