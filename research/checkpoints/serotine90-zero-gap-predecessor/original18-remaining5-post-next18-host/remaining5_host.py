#!/usr/bin/env python3
"""One actual next18 primary; complete carried A0 snapshot, admitted340 prefix and unchanged remaining5 component."""
from pathlib import Path
import ast
import base64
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
SPEC_GIT = "4393b1f8521ea128c2b233294171fafc2c838b0c"
POST_NEXT18_ADAPTER_IMPLEMENTED = True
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


h = verified_module(HERE / "helpers/custody_transport.py", TRANSPORT, "remaining5_post_next18_transport")
require, identity, projected = h.require, h.identity, h.projected
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json, read_json = h.file_record, h.new_bytes, h.new_json, h.read_json
expected_record, failure_record = h.expected_record, h.failure_record


def load_spec():
    spec, raw, rec = read_json(HERE / "host-spec.json", 1024 * 1024)
    require(rec["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-original18-remaining5-post-next18-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm", "Wrong exact remaining5 specification")
    require(spec["component"]["controller"]["computed_git_blob"] == "e0e2726211c0956b150783fb0be7c4f4be921af5"
            and spec["component"]["spec"]["computed_git_blob"] == "0443ff1f0d43c83211cfbd82ba036d055be08e51"
            and spec["component"]["binding_template"]["computed_git_blob"] == "3918ba89e917eeafbf0e5444144eea131fa3d4ff"
            and spec["component"]["prefix_helper"]["computed_git_blob"] == "b1c0a13401cd131a495f0d29c31db9508270fd57",
            "Reviewed remaining5 component changed")
    require(spec["counts"] == {"parent_objects":29,"parent_context_files":74,"base_objects":25,
            "base_context_files":60,"existing_supplier_objects":3,"accepted340_prefix_objects":1,
            "new_source_compiles":5,"new_object_replays":5,"new_full_audits":5,"new_full_endpoints":7,
            "explicit_arguments":96,"native_stages":15,"initial_context_files":84,"final_objects":34,
            "final_context_files":89,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,
            "accepted_dependency_audits":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,
            "current_job_metadata_requests":1,"current_primary_archive_endpoint_requests":1,
            "current_primary_storage_transfers":1,"historical_archive_requests":0}
            and len(spec["source_files"]) == 50 and spec["native_component_unchanged"] is True
            and spec["recursive_history_copies"] == 0, "Wrong remaining5 scope or source closure")
    require(spec["component"]["prior_budget"]["aggregate_debit"] == {"wall_seconds":221,"cpu_seconds":202}
            and spec["component"]["prior_budget"]["original329_doublecounted"] is False
            and spec["component"]["prior_budget"]["accepted_prefix_cost_refunded"] is False
            and spec["component"]["prior_budget"]["cumulative_native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and spec["native_limits"]["overall_wall_seconds"] == 1800
            and spec["native_limits"]["overall_cpu_seconds"] == 1800,
            "Whole prior cumulative costs or finite ceilings differ")
    require(spec["compact_parent"]["artifact"]["id"] == 17951617177
            and spec["compact_parent"]["selection_record"] is None
            and spec["compact_parent"]["selection_identity_mode"] == "FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP",
            "Historical compact320 is only an exact local carried input")
    return spec, raw


def complete_record(record, label):
    require(type(record) is dict and set(record) == {"bytes", "sha256", "computed_git_blob"}
            and type(record["bytes"]) is int and record["bytes"] >= 0
            and type(record["sha256"]) is str and re.fullmatch("[0-9a-f]{64}", record["sha256"])
            and type(record["computed_git_blob"]) is str
            and re.fullmatch("[0-9a-f]{40}", record["computed_git_blob"]),
            "Unbound or incomplete byte record: " + label)
    return record


def require_future_parent_ready(spec):
    """A complete genuine current primary and Root custody review are required before its sole request."""
    require(POST_NEXT18_ADAPTER_IMPLEMENTED is True
            and spec["skeleton"]["adapter_logic_complete"] is True
            and spec["skeleton"]["actual_parent_authority_bound"] is True,
            "The actual next18 primary custody has not been reviewed and bound by Root")
    p, ref = spec["parent"],spec["producer_reference"]
    for name in ("source_commit","base_commit","root_custody_review"):
        require(type(p[name]) is str and re.fullmatch("[0-9a-f]{40}",p[name]),"Unbound original next18 "+name)
    for name in ("run_id","job_id","regular_files","primary_payload_files"):
        require(type(p[name]) is int and p[name] > 0,"Unbound original next18 "+name)
    require(type(p["attempt"]) is int and p["attempt"] == 1
            and p["regular_files"] == p["primary_payload_files"]+1
            and p["regular_files"] == 952 and p["primary_payload_files"] == 951,
            "Wrong exact original349 primary inventory")
    art = p["artifact"]
    require(type(art) is dict and set(art) == {"id","bytes","sha256"}
            and art["id"] == 17964920078 and art["bytes"] == 2178043270
            and art["sha256"] == "dfcafa010b1ac0360c66a40672ee4ccd6bef080c98ec27c9e0ba0d232ca66b48"
            and art["id"] not in spec["forbidden_artifact_ids"]
            and art["bytes"] <= spec["limits"]["parent_max_archive_bytes"],
            "Only the genuine unused next18 primary may be consumed")
    require(p["archive_role"] == "ORIGINAL_NEXT18_PRIMARY_FROZEN_BEFORE_OPTIONAL_SELECTOR"
            and p["inventory_identity_mode"] == "EXACT_WHOLE_PRIMARY_AND_BOUND_COMPLETE951_PAYLOAD_TABLE"
            and p["expanded_bytes_mode"] == "DERIVE_EXACT_TOTAL_FROM_BOUND_COMPLETE_MEMBER_TABLE"
            and p["original_optional_companion"]["status"] == "SELECTOR_COMPLETED_UPLOAD_FAILED_NO_ARTIFACT"
            and p["original_optional_companion"]["artifact_id"] is None
            and p["original_optional_companion"]["manifest_body_in_current_primary"] is False,
            "Absent original companion or manifest cannot be substituted")
    for name in ("primary_binding_record","actual_selector_record","actual_producer_controller_record",
                 "actual_producer_spec_record","actual_producer_workflow_record"):
        complete_record(p[name],name)
        require(0 < p[name]["bytes"] <= spec["limits"]["small_json_bytes"],"Oversized fixed original record")
    for actual,known in (("actual_selector_record","selector"),("actual_producer_controller_record","host"),
                         ("actual_producer_spec_record","spec"),("actual_producer_workflow_record","inactive_workflow")):
        expected_record(p[actual],ref[known],"actual original next18 producer "+actual)
    success = p["observed_host_status"] == spec["parent_native_contract"]["success_status"]
    require(success or p["observed_host_status"] == spec["parent_native_contract"]["failure_status"],
            "Original next18 outcome is not observed")
    for present,record,status in (
            ("observed_attempt_present","observed_native_attempt_record","observed_attempt_status"),
            ("observed_acceptance_present","observed_acceptance_record","observed_acceptance_status")):
        require(type(p[present]) is bool,"Unknown original presence is not absence")
        if p[present]:
            complete_record(p[record],record)
            require(0 < p[record]["bytes"] <= spec["limits"]["small_json_bytes"]
                    and type(p[status]) is str and 0 < len(p[status]) <= 128,"Unbound original status")
        else:
            require(p[record] is None and p[status] is None,"Absent original has invented identity")
    require(not success or (p["observed_attempt_present"] and p["observed_acceptance_present"]
            and p["observed_attempt_status"] == p["observed_acceptance_status"] == p["observed_host_status"]),
            "Reported original success requires complete genuine attempt and acceptance records")


def validate_remaining5_input_contract(spec, scope):
    selected, accepted = spec["strict_input_selection"], scope["accepted340"]
    modules = sorted(name[:-6].replace("/", ".") for name in scope["parent_context"] if name.endswith(".olean"))
    require(modules == selected["base_modules"] and len(modules) == 25
            and sorted(scope["parent_context"]) == selected["base_context_paths"]
            and len(scope["parent_context"]) == 60
            and selected["base_objects"] == 25 and selected["base_files"] == 60
            and selected["existing_supplier_objects"] == 3 and selected["accepted340_objects"] == 1
            and selected["accepted340_context_files"] == 3
            and selected["A0_objects_installed"] == selected["failed_source_objects_installed"] == 0,
            "Wrong strict25/60 plus existing3 plus admitted340 restoration")
    require(scope["retry_budget"] == spec["component"]["prior_budget"]
            and scope["retry_budget"]["aggregate_debit"] == {"wall_seconds":221,"cpu_seconds":202}
            and scope["retry_budget"]["cumulative_native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and scope["counts"]["retained_parent_objects"] == 29
            and scope["counts"]["retained_parent_context_files"] == 74
            and scope["counts"]["initial_context_files"] == 84
            and scope["counts"]["final_context_objects"] == 34
            and scope["counts"]["final_context_files"] == 89,
            "The reviewed remaining5 count or prior charge changed")
    require(accepted == spec["component"]["accepted340"]
            and accepted["current_object_location"] is None and accepted["current_carrier"] is None
            and accepted["module"] not in {r["module"] for r in scope["targets"]},
            "Accepted340 must be restored outside the fresh native queue")


def source_preflight(spec, raw):
    require_future_parent_ready(spec)
    workspace, tmp = root_directory(os.environ["GITHUB_WORKSPACE"]), root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace / safe_relative(w["packet_directory"]), "Wrong exact host directory")
    source = h.current_environment(spec)
    activation, _, arec = read_json(workspace / w["activation_path"], 65536)
    fields = {"schema", "state", "repository", "branch", "workflow_name", "job_key", "job_name",
              "workflow_path", "workflow_git_blob", "spec_git_blob", "controller_git_blob",
              "parent_artifact_id", "base_commit", "root_host_review", "fresh_carrier_clearance",
              "selector_git_blob"}
    require(set(activation) == fields
            and activation["schema"] == "p196-original18-remaining5-post-next18-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE_NEXT18_PRIMARY_FOR_REMAINING5_AFTER340",
            "Inactive current host activation")
    for field in ("base_commit", "root_host_review", "fresh_carrier_clearance"):
        require(type(activation[field]) is str and re.fullmatch("[0-9a-f]{40}", activation[field]),
                "Current base, source review, or sole carrier clearance is not bound")
    expected = {"repository": spec["repository"], "branch": spec["branch"], "workflow_name": w["name"],
                "job_key": w["job_key"], "job_name": w["job_name"], "workflow_path": w["active_path"],
                "spec_git_blob": SPEC_GIT, "parent_artifact_id": spec["parent"]["artifact"]["id"]}
    require(all(activation[k] == value for k, value in expected.items()), "Wrong activation selection")
    own, own_raw = file_record(HERE / "remaining5_host.py", 256 * 1024, True)
    require(own["computed_git_blob"] == activation["controller_git_blob"], "Wrong host controller")
    ast.parse(own_raw.decode("utf-8"), filename="remaining5_host.py")
    selector_record, selector_raw = file_record(workspace / w["companion_path"], 256 * 1024, True)
    require(selector_record["computed_git_blob"] == activation["selector_git_blob"], "Wrong companion source")
    ast.parse(selector_raw.decode("utf-8"), filename="compact_companion.py")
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
    records = {w["controller_path"]: own, w["spec_path"]: identity(raw), w["inactive_path"]: inactive_record,
               w["companion_path"]: selector_record}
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
    component = verified_module(directory / "original18_remaining5_after340.py", spec["component"]["controller"],
                                "compact25_remaining5_component")
    component_spec, component_raw = component.load_spec()
    expected_record(identity(component_raw), spec["component"]["spec"], "unchanged component spec")
    require(component_spec["limits"] == spec["native_limits"]
            and component_spec["preparation_limits"] == spec["preparation_limits"]
            and component_spec["counts"]["native_stages"] == 15
            and component_spec["counts"]["explicit_arguments"] == 96,
            "Frozen remaining5 scope or finite limits changed")
    validate_remaining5_input_contract(spec, component_spec)
    source.update(base_commit=activation["base_commit"], root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"])
    source.update(schema="p196-original18-remaining5-post-next18-source-gate-v1", status="EXACT_SOURCE_GATE_PASSED",
                  source_records=records, changed_paths=changed, activation_record=arec,
                  provider_requests_before_source_gate=0)
    return workspace, tmp, source, component, component_spec, component_raw


class RemainingFiveHost(h.RemainingFourHost):
    """Five reviewed request methods and three bounded local ZIP methods are inherited."""
    def __init__(self, spec, raw, workspace, tmp, source, component, scope, scope_raw):
        self.spec, self.raw, self.workspace, self.tmp, self.source = spec, raw, workspace, tmp, source
        self.component, self.scope, self.scope_raw, self.g = component, scope, scope_raw, component.g
        self.started, self.event_number, self.job_id = time.monotonic(), 0, None
        self.counts = {"current_job_metadata_requests": 0, "parent_archive_endpoint_requests": 0,
                       "parent_storage_transfers": 0}
        self.archive_record, self.prepared, self.gate = None, None, None
        self.parent_validated, self.component_started = False, False
        self.post_next18_authenticated = False
        self.compact_record = self.parent_manifest_record = self.parent_binding_record = None
        self.parent_member_records = {}
        self.accepted340_record, self.accepted340_location = None, None
        self.status, self.native_failure = "STARTED_NO_NATIVE_ACCEPTANCE", None
        self.out = tmp / spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(), "Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original", "retained", "metadata", "receipts", "source"):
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
            **self.source, "schema": "p196-original18-remaining5-post-next18-request-event-v1", "event": self.event_number,
            "state": state, **self.counts, "historical_archive_endpoint_requests": 0, **extra}, self.out)

    def authenticate_post_next18(self, path):
        """Authenticate one exact next18 primary; preserve every payload through its whole original ZIP."""
        require_future_parent_ready(self.spec)
        p, ref, lim = self.spec["parent"], self.spec["producer_reference"], self.spec["limits"]
        a0 = self.spec["retained_a0"]
        expected_counts = {"current_job_metadata_requests":1, "parent_archive_endpoint_requests":1,
                           "parent_storage_transfers":1}
        require(self.counts == expected_counts and self.archive_record["bytes"] == p["artifact"]["bytes"]
                and self.archive_record["sha256"] == p["artifact"]["sha256"],
                "The sole current next18 primary must be wholly authenticated first")
        prefix, parent_prefix = p["output_prefix"], p["parent_snapshot_prefix"]
        snapshot = self.out/self.spec["paths"]["parent_snapshot"]
        require(not snapshot.exists() and not snapshot.is_symlink(),"Existing parent snapshot")
        snapshot.mkdir(mode=0o700)
        with zipfile.ZipFile(path,"r") as archive:
            members = self.zip_members(archive,4096,lim["parent_expanded_bytes"])
            binding_name = prefix+p["primary_binding_member"]
            require(len(members) == p["regular_files"] == p["primary_payload_files"]+1
                    and binding_name in members,"Wrong complete next18 primary inventory")
            binding, binding_raw = self.read_member(archive,members[binding_name],p["primary_binding_record"])
            require(binding["schema"] == p["expected_primary_schema"]
                    and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and binding["source_commit"] == p["source_commit"]
                    and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                    and binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
                    and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                    and binding["fallback_upload_paths"] == []
                    and binding["accepted_a0_parent_artifact"] == a0["artifact"]
                    and binding["whole_accepted_a0_verified"] is True
                    and binding["whole_accepted_a0_member"] == "original/current-a0-compact.zip"
                    and binding["retained_compact320_verified"] is True
                    and binding["retained_compact320_member"] == p["compact_member"]
                    and binding["historical_compact320_artifact"] == self.spec["compact_parent"]["artifact"]
                    and binding["six_objects_installed_into_next18"] == binding["accepted_A0_native_reruns"] == 0
                    and binding["historical_archive_endpoint_requests"] == binding["recursive_history_copies"] == 0
                    and binding["selected_scope"] == p["producer_scope"]
                    and binding["native_acceptance_claimed_by_collector"] is False
                    and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0,
                    "Incomplete or mismatched original next18 custody")
            original_files = binding["files"]
            require(type(original_files) is dict
                    and len(original_files) == binding["copied_files"] == p["primary_payload_files"], "Wrong complete next18 primary count")
            for name, record in original_files.items():
                safe_relative(name)
                complete_record(record,name)
            require(set(members) == {prefix+name for name in original_files} | {binding_name},
                    "Whole primary ZIP differs from its complete bound member table")
            require(p["excluded_post_upload_manifest"] not in members,
                    "Post-upload selection manifest cannot be an original primary member")
            for name,record in original_files.items():
                require(members[prefix+name].file_size == record["bytes"],"Wrong complete primary member size")
            expanded_bytes = sum(record["bytes"] for record in original_files.values())+len(binding_raw)
            require(expanded_bytes == sum(info.file_size for info in members.values())
                    and expanded_bytes <= lim["parent_expanded_bytes"],
                    "Whole primary expanded-byte total differs or exceeds cap")
            selected = sorted(name for name in original_files if name == p["compact_member"]
                              or name.startswith(tuple(p["selection_prefixes"])) or name.startswith(parent_prefix))
            rows = {prefix+name:original_files[name] for name in selected}
            rows[binding_name] = p["primary_binding_record"]
            require(sum(record["bytes"] for record in rows.values()) <= lim["materialized_parent_selected_bytes"],
                    "Complete selected primary snapshot exceeds its bound")
            excluded = "original/current-a0-compact.zip"
            require(excluded in original_files and prefix+excluded not in rows
                    and not any(name.startswith((prefix+"input/",prefix+"parent26-input/")) for name in rows),
                    "Recursive A0 ZIP or expanded input is not a companion member")
            require(original_files[excluded]["bytes"] == a0["artifact"]["bytes"]
                    and original_files[excluded]["sha256"] == a0["artifact"]["sha256"],
                    "Historical A0 archive metadata changed")
            compact_name = prefix+p["compact_member"]
            compact_record, compact_authority = rows[compact_name],self.spec["compact_parent"]["artifact"]
            require(compact_record["bytes"] == compact_authority["bytes"]
                    and compact_record["sha256"] == compact_authority["sha256"],
                    "Carried compact320 is not the unchanged admitted original")
            expected_record(projected(binding["retained_compact320_record"]),compact_record,"original compact binding")

            inner_manifest_member = parent_prefix+a0["manifest_member"]
            require(inner_manifest_member in original_files and prefix+inner_manifest_member in rows,
                    "Original A0 manifest is not carried")
            expected_record(original_files[inner_manifest_member],a0["manifest_record"],"original A0 manifest identity")
            inner_manifest, inner_manifest_raw = self.read_member(
                archive,members[prefix+inner_manifest_member],a0["manifest_record"])
            require(inner_manifest["schema"] == a0["expected_manifest_schema"]
                    and type(inner_manifest["files"]) is dict
                    and len(inner_manifest["files"]) == a0["selected_existing_files"],
                    "Wrong carried original A0 manifest")
            inner_compact = a0["output_prefix"]+a0["compact_member"]
            require(inner_compact in inner_manifest["files"],"Original A0 compact member missing")
            expected_parent = {parent_prefix+name:record for name,record in inner_manifest["files"].items()
                               if name != inner_compact}
            expected_parent[inner_manifest_member] = a0["manifest_record"]
            require({name for name in original_files if name.startswith(parent_prefix)} == set(expected_parent),
                    "The complete parentA0 snapshot was truncated, expanded or relabelled")
            for name, record in expected_parent.items():
                expected_record(original_files[name],record,"exact retained parentA0 "+name)
            expected_record(inner_manifest["files"][inner_compact],compact_record,"one separately carried compact320")

            # Rehash every one of the complete primary payloads. Only the needed snapshot is materialized.
            new_bytes(snapshot/safe_relative(binding_name),binding_raw,snapshot,readonly=True)
            for relative in sorted(original_files):
                name = prefix+relative
                destination = None
                if name in rows:
                    destination = (self.out/self.spec["paths"]["compact_archive"] if name == compact_name
                                   else snapshot/safe_relative(name))
                self.stream_member(archive,members[name],original_files[relative],destination)
            self.compact_record,self.parent_manifest_record = compact_record,None
            self.parent_binding_record,self.parent_member_records = identity(binding_raw),rows

            def original_json(relative):
                name = prefix+relative
                require(name in rows and name != compact_name,"Required next18 original is absent")
                value,_,record = read_json(snapshot/safe_relative(name),lim["small_json_bytes"])
                expected_record(record,rows[name],"original next18 "+relative)
                return value

            producer = original_json("source/"+ref["workflow"]["spec_path"])
            require(producer["schema"] == "p196-a0-next18-future-core14-host-spec-v1"
                    and producer["workflow"] == ref["workflow"]
                    and producer["repository"] == self.spec["repository"] and producer["branch"] == self.spec["branch"]
                    and producer["source_files"] == ref["source_files"]
                    and producer["parent_review_files"] == ref["parent_review_files"]
                    and producer["parent"] == ref["parent"]
                    and producer["accepted_a0"] == ref["accepted_a0"]
                    and producer["component"] == ref["component"],
                    "Frozen next18 producer/source authority changed")
            producer_rows = {r["path"]:projected(r) for r in producer["source_files"]}
            producer_rows.update({r["path"]:projected(r["record"]) for r in producer["parent_review_files"]})
            producer_rows.update({
                ref["workflow"]["controller_path"]:p["actual_producer_controller_record"],
                ref["workflow"]["spec_path"]:p["actual_producer_spec_record"],
                ref["workflow"]["inactive_path"]:p["actual_producer_workflow_record"],
                ref["workflow"]["companion_path"]:p["actual_selector_record"]})
            require(len(producer_rows) == ref["source_record_count"] == 18,"Wrong next18 complete source closure")
            source = original_json("receipts/source-preflight.json")
            result = original_json("receipts/host-result.json")
            job = original_json("receipts/current-job-binding.json")
            jobs = original_json("metadata/current-jobs.original.json")
            require(source["schema"] == p["expected_source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and all(source[k] == p[k] for k in ("source_commit","base_commit","run_id","attempt"))
                    and source["repository"] == self.spec["repository"] and source["branch"] == self.spec["branch"]
                    and source["workflow_name"] == ref["workflow"]["name"]
                    and source["job_key"] == ref["workflow"]["job_key"] and source["job_name"] == ref["workflow"]["job_name"]
                    and source["workflow_path"] == ref["workflow"]["active_path"]
                    and source["changed_paths"] == {ref["workflow"]["active_path"]:"A",ref["workflow"]["activation_path"]:"M"}
                    and source["provider_requests_before_source_gate"] == 0 and source["source_records"] == producer_rows,
                    "Literal eighteen source records and actual next18 source joins are required")
            for relative, record in producer_rows.items():
                name = prefix+"source/"+relative
                require(name in rows,"Missing frozen next18 source")
                expected_record(rows[name],record,"exact producer source "+relative)
            require({name for name in rows if name.startswith(prefix+"source/")}
                    == {prefix+"source/"+name for name in producer_rows},"Unexpected next18 source snapshot")
            require(job["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"
                    and all(job[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                    and job["source_records"] == producer_rows,"Wrong original next18 current-job binding")
            expected_record(job["raw_metadata_record"],rows[prefix+"metadata/current-jobs.original.json"],
                            "original current-job metadata")
            require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,"Wrong original next18 job count")
            meta = jobs["jobs"][0]
            require(meta["id"] == p["job_id"] and meta["run_id"] == p["run_id"]
                    and meta["head_sha"] == p["source_commit"] and meta["status"] == "in_progress"
                    and meta["name"] == ref["workflow"]["job_name"] and meta["workflow_name"] == ref["workflow"]["name"]
                    and meta["head_branch"] == self.spec["branch"]
                    and meta["url"] == "https://api.github.com/repos/"+self.spec["repository"]+"/actions/jobs/"+str(p["job_id"]),
                    "Original pre-intake metadata is not this next18 execution")
            require(result["schema"] == p["expected_result_schema"]
                    and all(result[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                    and result["status"] == p["observed_host_status"] and result["request_counts"] == expected_counts
                    and result["accepted_a0_complete_byte_authority_validated"] is True
                    and result["six_objects_installed_into_next18"] == result["accepted_A0_native_reruns"] == 0
                    and result["native_scope"] == p["producer_scope"] and result["canonical_ledger_written"] is False
                    and result["provider_requests_by_component"] == result["historical_archive_endpoint_requests"] == 0
                    and result["accepted_prefix_recompilations"] == result["accepted_prefix_replays"] == 0,
                    "Genuine next18 outcome or custody boundary differs")
            validation_name = "receipts/accepted-a0-parent-authentication.json"
            validation = original_json(validation_name)
            expected_record(binding["observed_accepted_a0_validation"],original_files[validation_name],"A0 validation pointer")
            require(validation["schema"] == "p196-next18-accepted-a0-companion-authentication-v1"
                    and validation["status"] == "WHOLE_ACCEPTED_A0_COMPANION_AND_ALL_SELECTED_ORIGINALS_AUTHENTICATED"
                    and all(validation[k] == a0[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                    and validation["current_compact_artifact"] == a0["artifact"]
                    and validation["primary_artifact"] == a0["primary_artifact"]
                    and validation["authenticated_regular_files"] == a0["regular_files"]
                    and validation["authenticated_uncompressed_bytes"] == a0["total_uncompressed_bytes"]
                    and validation["original_host_status"] == a0["observed_host_status"]
                    and validation["original_native_scope"] == a0["producer_scope"]
                    and validation["original_input_records"] == ref["parent_validation_input_records"]
                    and validation["original_A0_prior_history"] == ref["parent_validation_prior_history"]
                    and validation["original_A0_prior_budget"] == ref["parent_validation_prior_budget"]
                    and validation["base_objects_to_restore"] == 25 and validation["base_files_to_restore"] == 60
                    and validation["accepted_A0_objects_to_restore"] == 1
                    and validation["parent_objects"] == 26 and validation["parent_context_files"] == 63
                    and validation["accepted_A0_compiles"] == validation["accepted_A0_replays"] == validation["accepted_A0_full_audits"] == 0
                    and validation["six_objects_installed_into_next18"] == 0
                    and validation["complete_parent_snapshot_retained"] is True
                    and validation["historical_archive_endpoint_requests"] == 0
                    and validation["native_acceptance_claimed"] is False and validation["new_mathematical_credit"] == 0,
                    "The accepted A0 restoration authority or no-rerun boundary changed")
            for actual, expected in (
                    (validation["manifest_record"],a0["manifest_record"]),
                    (validation["primary_binding_record"],a0["primary_binding_record"]),
                    (validation["whole_current_compact_record"],original_files[excluded]),
                    (result["whole_accepted_a0_record"],original_files[excluded]),
                    (validation["retained_compact_record"],compact_record),
                    (result["retained_compact320_record"],compact_record),
                    (validation["root_admission_record"],ref["accepted_a0"]["root_admission_record"]),
                    (validation["independent_review_record"],ref["accepted_a0"]["independent_review_record"]),
                    (validation["accepted_A0_object_record"],ref["accepted_a0"]["object_record"])):
                expected_record(projected(actual),projected(expected),"original accepted A0/current byte correspondence")

            contract = self.spec["parent_native_contract"]
            def optional_original(name,pointer,present_key,record_key,status_key,schema):
                present, expected = p[present_key],binding[pointer]
                if not present:
                    require(expected is None and name not in original_files and prefix+name not in rows,
                            "Observed absent next18 original is present")
                    return None
                require(name in original_files and prefix+name in rows,"Observed next18 original is missing")
                expected_record(complete_record(expected,pointer),p[record_key],"Root-bound optional next18 original")
                expected_record(original_files[name],p[record_key],"full optional next18 pointer")
                value = original_json(name)
                require(value["schema"] == schema and value["status"] == p[status_key]
                        and all(value[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")),
                        "Optional next18 original has another schema/execution/outcome")
                return value
            attempt = optional_original(contract["attempt_member"],"observed_attempt",
                "observed_attempt_present","observed_native_attempt_record","observed_attempt_status",contract["attempt_schema"])
            acceptance = optional_original(contract["acceptance_member"],"observed_next18_acceptance",
                "observed_acceptance_present","observed_acceptance_record","observed_acceptance_status",contract["acceptance_schema"])
            success = result["status"] == contract["success_status"]
            if success:
                require(result["failure"] is None and result["native_failure"] is None and result["component_started"] is True
                        and result["compact_input_byte_authority_validated"] is True
                        and attempt is not None and acceptance is not None
                        and attempt["status"] == acceptance["status"] == result["status"],
                        "Reported next18 success lacks complete original receipts")
            else:
                require(result["status"] == contract["failure_status"] and result["failure"] is not None,
                        "Actual next18 failure cannot be relabelled as success")
            if attempt is not None:
                require(attempt["canonical_ledger_written"] is False and attempt["provider_requests_by_component"] == 0,
                        "Unexpected original next18 provider or ledger action")
            observation = {"host_status":result["status"],"failure":result["failure"],
                "native_failure":result["native_failure"],"component_started":result["component_started"],
                "attempt_status":None if attempt is None else attempt["status"],
                "scoped_acceptance_status":None if acceptance is None else acceptance["status"],
                "qualification":"HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NEXT18_REVIEW" if success
                                else "HOST_FAILED; retained original receipts do not override that outcome"}
            # This primary predates the optional selector; no absent selector manifest is fabricated.

            retained_records = {name[len(parent_prefix):]:record for name,record in expected_parent.items()}
            inner_snapshot = snapshot/safe_relative(prefix+parent_prefix.rstrip("/"))
            retained = self.validate_retained_a0_snapshot(inner_snapshot,retained_records,compact_record)
            self.post_next18_authenticated = True
            self.remaining()
            receipt = {
                "schema":"p196-remaining5-post-next18-compact-authentication-v1",
                "status":"WHOLE_NEXT18_PRIMARY_ALL_PAYLOADS_COMPLETE_PARENTA0_AND_ACCEPTED340_AUTHENTICATED",
                **{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
                "current_primary_artifact":p["artifact"],"whole_current_primary_record":self.archive_record,
                "primary_binding_record":self.parent_binding_record,
                "authenticated_regular_files":len(members),
                "authenticated_uncompressed_bytes":expanded_bytes,
                "authenticated_all_primary_payloads":len(original_files),
                "materialized_original_records":rows,
                "materialization_rule":{"single_member":p["compact_member"],
                    "whole_prefixes":p["selection_prefixes"],"whole_parent_snapshot":parent_prefix,
                    "plus_original_primary_binding":p["primary_binding_member"]},
                "unmaterialized_original_payloads_rehashed_without_copy":len(original_files)-len(selected),
                "post_upload_manifest_was_not_in_primary":True,"post_upload_manifest_synthesized":False,
                "retained_compact_record":compact_record,"original_observed_outcome":observation,
                "retained_A0_companion_artifact":a0["artifact"],"retained_A0_manifest_record":a0["manifest_record"],
                "retained_A0_primary_binding_record":a0["primary_binding_record"],
                "retained_A0_archive_live_hash_claimed":False,"retained_A0_archive_reconstructed":False,
                "retained_A0_snapshot_validation_record":file_record(
                    self.out/"receipts/retained-a0-snapshot-authentication.json",lim["small_json_bytes"],tick=self.remaining),
                "accepted340_execution":retained["accepted340_execution"],"accepted340_module":retained["accepted340_module"],
                "accepted340_object":self.accepted340_record,"accepted340_location":self.accepted340_location,
                "accepted340_root_admission":retained["accepted340_root_admission"],
                "accepted340_independent_review":retained["accepted340_independent_review"],
                "preserved_original340_current_records":retained["preserved_original340_current_records"],
                "preserved_complete_parentA0_records":expected_parent,
                "accepted_prefix_compile_replay_audit":0,"A0_objects_installed":0,"next18_objects_installed":0,
                "failed_source_objects_installed":0,"accepted_base_objects":25,"accepted_base_files":60,
                "component_restored_objects":29,"component_restored_files":74,
                "all_selected_parent_bytes_preserved":True,"whole_original340_reconstructed":False,
                "historical_archive_endpoint_requests":0,"native_acceptance_claimed":False}
            new_json(self.out/"receipts/post-next18-compact-authentication.json",receipt,self.out)
            return receipt

    def validate_retained_a0_snapshot(self, snapshot, retained_records, compact_record):
        """Validate genuine A0 selected bytes inside the next18 snapshot; no old ZIP or endpoint."""
        p, ref, lim = self.spec["retained_a0"], self.spec["retained_a0_producer_reference"], self.spec["limits"]
        history = self.spec["accepted340_carriage"]
        prior = history["historical340_parent"]
        expected_counts = {"current_job_metadata_requests":1, "parent_archive_endpoint_requests":1,
                           "parent_storage_transfers":1}
        prefix = p["output_prefix"]
        root_directory(str(snapshot))
        manifest, manifest_raw, manifest_record = read_json(
            snapshot / safe_relative(p["manifest_member"]), lim["small_json_bytes"])
        expected_record(manifest_record, p["manifest_record"], "genuine original A0 manifest")
        compact_name = prefix+p["compact_member"]
        require(compact_name not in retained_records and p["manifest_member"] in retained_records,
                "Old compact copy or missing original A0 manifest")
        member_records = dict(retained_records)
        member_records[compact_name] = compact_record
        require(len(member_records) == p["regular_files"]
                and sum(v["bytes"] for v in member_records.values()) == p["total_uncompressed_bytes"],
                "Original A0 selected-byte inventory differs")
        require(manifest["schema"] == p["expected_manifest_schema"]
                and manifest["status"] == "COMPLETE_BOUND_PRIMARY_SUBSET_NO_NEW_NATIVE_ADMISSION"
                and all(manifest[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                and manifest["source_output_prefix"] == prefix
                and manifest["manifest_member"] == p["manifest_member"]
                and manifest["selected_existing_files"] == p["selected_existing_files"]
                and manifest["complete_artifact_regular_files"] == p["regular_files"]
                and manifest["selected_existing_bytes"] + len(manifest_raw) == p["total_uncompressed_bytes"]
                and manifest["no_truncation"] is True
                and manifest["native_acceptance_claimed_by_selector"] is False,
                "Wrong bound future A0 manifest")
        for key in ("copies","hardlinks","provider_requests","native_processes","new_ledger_entries"):
            require(type(manifest[key]) is int and manifest[key] == 0, "Wrong selector zero count")
        require(manifest["whole_primary_artifact_retained"] is True
                and manifest["complete_primary_member_table_is_included"] is True
                and manifest["recursive_history_copies"] == 0
                and manifest["parentSix_recursive_history_in_companion"] is False
                and manifest["six_objects_installed_into_A0"] == 0
                and manifest["extra_supplier_objects_installed_into_A0"] == 0
                and manifest["selection_rule"] == {
                    "single_member":p["compact_member"], "whole_prefixes":p["selection_prefixes"],
                    "extra_exact_parent_provenance":p["extra_exact_parent_provenance"],
                    "whole_direct_parent_current_prefixes":p["preserved_parent_current_prefixes"],
                    "plus_original_primary_binding":p["primary_binding_member"],
                    "exclude_all_other_primary_members":True}
                and manifest["parent_current_evidence_prefixes"] == p["preserved_parent_current_prefixes"]
                and manifest["upload_root_contract"] == "RUNNER_TEMP; exact paths, no suffix matching"
                and manifest["native_scope"] == p["producer_scope"]
                and manifest["caps"] == {"selected_files_including_manifest":1024,
                    "selected_bytes_including_manifest":1610612736,"selection_wall_seconds":240},
                "Wrong complete A0 selection contract")
        require(manifest["selector"]["repository_path"] == ref["workflow"]["companion_path"]
                and manifest["workflow_name"] == ref["workflow"]["name"]
                and manifest["job_name"] == ref["workflow"]["job_name"],
                "Wrong literal A0 producer paths")
        expected_record(complete_record(manifest["selector"]["record"], "selector"),
                        p["actual_selector_record"], "actual A0 selector")
        expected_record(complete_record(manifest["selector"]["frozen_host_record"], "host"),
                        p["actual_producer_controller_record"], "actual A0 host")
        upload = manifest["primary_upload"]
        require(upload["outcome"] == "success" and upload["artifact_id"] == p["primary_artifact"]["id"]
                and upload["archive_sha256"] == p["primary_artifact"]["sha256"]
                and upload["archive_bytes"] is None
                and upload["authority"] == "Original successful upload-artifact action outputs",
                "Original primary upload identity or unknown-size qualification changed")
        rows = manifest["files"]
        require(type(rows) is dict and len(rows) == p["selected_existing_files"]
                and set(member_records) == set(rows) | {p["manifest_member"]},
                "Missing, extra or unlisted companion member")
        for name, record in rows.items():
            safe_relative(name)
            complete_record(record, name)
            require(name.startswith(prefix) and member_records[name]["bytes"] == record["bytes"],
                    "Wrong exact selected prefix or member size")
        require(sum(r["bytes"] for r in rows.values()) == manifest["selected_existing_bytes"],
                "Selected expansion total differs")
        binding_name = prefix + p["primary_binding_member"]
        require(manifest["primary_binding_member"] == binding_name and binding_name in rows,
                "Wrong original primary binding member")
        expected_record(complete_record(manifest["primary_binding_record"], "primary binding"),
                        p["primary_binding_record"], "Root-bound primary binding")
        expected_record(rows[binding_name], p["primary_binding_record"], "manifest primary binding")
        binding, binding_raw, binding_record = read_json(snapshot / safe_relative(binding_name), lim["small_json_bytes"])
        expected_record(binding_record, p["primary_binding_record"], "carried original A0 binding")
        require(binding["schema"] == p["expected_primary_schema"]
                and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                and binding["source_commit"] == p["source_commit"]
                and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                and binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
                and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                and binding["fallback_upload_paths"] == []
                and binding["whole_future_six_verified"] is True
                and binding["whole_future_six_member"] == "original/current-six-compact.zip"
                and binding["future_six_parent_artifact"] == prior["artifact"]
                and binding["retained_compact320_verified"] is True
                and binding["retained_compact320_member"] == p["compact_member"]
                and binding["historical_compact320_artifact"] == self.spec["compact_parent"]["artifact"]
                and binding["six_native_objects_installed_into_A0"] == 0
                and binding["historical_archive_endpoint_requests"] == binding["recursive_history_copies"] == 0
                and binding["selected_scope"] == p["producer_scope"]
                and binding["native_acceptance_claimed_by_collector"] is False
                and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0,
                "Incomplete or mismatched original A0 custody")
        original_files = binding["files"]
        require(type(original_files) is dict
                and len(original_files) == binding["copied_files"] == manifest["primary_payload_files"]
                == p["primary_payload_files"], "Wrong complete primary file count")
        for name, record in original_files.items():
            safe_relative(name)
            complete_record(record, name)
        extras, parent_prefixes = p["extra_exact_parent_provenance"], p["preserved_parent_current_prefixes"]
        require(len(extras) == len(set(extras)) == 2
                and len(parent_prefixes) == len(set(parent_prefixes)) == 5
                and all(name in original_files for name in extras)
                and manifest["preserved_parent_manifest_and_binding"] ==
                    {name:original_files[name] for name in extras},
                "Missing exact original340 manifest/binding provenance")
        selected = sorted(name for name in original_files if name == p["compact_member"]
                          or name.startswith(tuple(p["selection_prefixes"])) or name in extras
                          or name.startswith(tuple(parent_prefixes)))
        require(set(rows) == {prefix+name for name in selected} | {binding_name},
                "Future A0 selected-member bijection differs")
        require(manifest["parent_current_evidence_records"] ==
                {name:original_files[name] for name in selected if name.startswith(tuple(parent_prefixes))},
                "Original340 current evidence was omitted or relabelled")
        excluded = "original/current-six-compact.zip"
        require(excluded in original_files and prefix+excluded not in rows
                and not any(name.startswith(prefix+"input/") for name in rows),
                "Recursive whole340 or expanded A0 inputs are not companion members")
        expected_record(complete_record(manifest["excluded_whole_future_six_record"], "excluded parent"),
                        original_files[excluded], "complete original340 archive record")
        require(original_files[excluded]["bytes"] == prior["artifact"]["bytes"]
                and original_files[excluded]["sha256"] == prior["artifact"]["sha256"]
                and manifest["original_parent_six"] == prior["artifact"],
                "Older340 archive authority changed")
        for name in selected:
            expected_record(rows[prefix+name], original_files[name], "primary selection "+name)
        compact_name = prefix+p["compact_member"]
        compact_record, compact_authority = rows[compact_name], self.spec["compact_parent"]["artifact"]
        require(compact_record["bytes"] == compact_authority["bytes"]
                and compact_record["sha256"] == compact_authority["sha256"]
                and manifest["compact320_artifact"] == compact_authority,
                "Carried compact320 is not the exact admitted original")
        expected_record(manifest["compact320_record"], compact_record, "compact selector pointer")
        expected_record(projected(binding["retained_compact320_record"]), compact_record,
                        "compact primary pointer")
        # The outer ZIP authenticated these exact physical snapshot bytes.
        # The excluded original A0 ZIP is neither reconstructed nor claimed live-hashed.
        for name, expected in rows.items():
            expected_record(member_records[name], expected, "complete carried original A0 member "+name)
        expected_record(member_records[p["manifest_member"]], identity(manifest_raw),
                        "carried original A0 manifest")

        def original_json(relative):
            name = prefix+relative
            require(name in rows and name != compact_name, "Required original JSON is absent")
            value, _, record = read_json(snapshot / safe_relative(name), lim["small_json_bytes"])
            expected_record(record, rows[name], "original A0 "+relative)
            return value

        producer = original_json("source/"+ref["workflow"]["spec_path"])
        require(producer["schema"] == "p196-a0-core14-retry-future-six-host-spec-v1"
                and producer["workflow"] == ref["workflow"]
                and producer["repository"] == self.spec["repository"]
                and producer["branch"] == self.spec["branch"]
                and producer["source_files"] == ref["source_files"]
                and producer["parent"] == prior,
                "Frozen A0 producer/source authority changed")
        producer_rows = {r["path"]:projected(r) for r in producer["source_files"]}
        require(len(producer_rows) == len(producer["source_files"]) == 9, "Wrong A0 producer input closure")
        producer_rows.update({
            ref["workflow"]["controller_path"]:p["actual_producer_controller_record"],
            ref["workflow"]["spec_path"]:p["actual_producer_spec_record"],
            ref["workflow"]["inactive_path"]:p["actual_producer_workflow_record"],
            ref["workflow"]["companion_path"]:p["actual_selector_record"]})
        source = original_json("receipts/source-preflight.json")
        result = original_json("receipts/host-result.json")
        job = original_json("receipts/current-job-binding.json")
        jobs = original_json("metadata/current-jobs.original.json")
        require(source["schema"] == p["expected_source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and all(source[k] == p[k] for k in ("source_commit","base_commit","run_id","attempt"))
                and source["repository"] == self.spec["repository"] and source["branch"] == self.spec["branch"]
                and source["workflow_name"] == ref["workflow"]["name"]
                and source["job_key"] == ref["workflow"]["job_key"]
                and source["job_name"] == ref["workflow"]["job_name"]
                and source["workflow_path"] == ref["workflow"]["active_path"]
                and source["changed_paths"] == {ref["workflow"]["active_path"]:"A",
                                                 ref["workflow"]["activation_path"]:"M"}
                and source["provider_requests_before_source_gate"] == 0
                and source["source_records"] == producer_rows and len(producer_rows) == 13,
                "All thirteen literal producer-source records and actual source joins are required")
        for relative, record in producer_rows.items():
            complete_record(record, relative)
            name = prefix+"source/"+relative
            require(name in rows, "Missing frozen producer source")
            expected_record(rows[name], record, "exact A0 source "+relative)
        require({n for n in rows if n.startswith(prefix+"source/")} ==
                {prefix+"source/"+n for n in producer_rows}, "Unexpected producer source snapshot")
        require(job["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"
                and all(job[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                and job["source_records"] == producer_rows, "Wrong original current-job binding")
        expected_record(job["raw_metadata_record"], rows[prefix+"metadata/current-jobs.original.json"],
                        "original current-job metadata pointer")
        require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Wrong original job count")
        meta = jobs["jobs"][0]
        require(meta["id"] == p["job_id"] and meta["run_id"] == p["run_id"]
                and meta["head_sha"] == p["source_commit"] and meta["status"] == "in_progress"
                and meta["name"] == ref["workflow"]["job_name"]
                and meta["workflow_name"] == ref["workflow"]["name"]
                and meta["head_branch"] == self.spec["branch"]
                and meta["url"] == "https://api.github.com/repos/"+self.spec["repository"]
                                  +"/actions/jobs/"+str(p["job_id"]),
                "Original pre-intake job metadata is not this A0 execution")
        require(result["schema"] == p["expected_result_schema"]
                and all(result[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                and result["status"] == p["observed_host_status"] and result["request_counts"] == expected_counts
                and result["future_six_complete_byte_authority_validated"] is True
                and result["six_new_objects_installed_into_A0"] == 0
                and result["native_scope"] == p["producer_scope"]
                and result["canonical_ledger_written"] is False
                and result["provider_requests_by_component"] == result["historical_archive_endpoint_requests"] == 0
                and result["accepted_prefix_recompilations"] == result["accepted_prefix_replays"] == 0,
                "Genuine A0 result differs from Root's observed custody or outcome")
        validation = original_json(history["historical_a0_validation"])
        expected_record(binding["observed_future_six_validation"],
                        original_files[history["historical_a0_validation"]], "original A0 admission pointer")
        require(validation["schema"] == "p196-a0-retry-future-six-compact-authentication-v1"
                and validation["status"] == "WHOLE_SIX_COMPANION_ALL_SELECTED_MEMBERS_AND_CARRIED320_AUTHENTICATED"
                and all(validation[k] == prior[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                and validation["current_compact_artifact"] == prior["artifact"]
                and validation["authenticated_regular_files"] == prior["regular_files"]
                and validation["authenticated_uncompressed_bytes"] == prior["total_uncompressed_bytes"]
                and validation["six_objects_installed_into_A0"] == 0
                and validation["six_endpoint_credit"] == 0
                and validation["extra_supplier_objects_installed_into_A0"] == 0
                and validation["failed336_objects_installed_into_A0"] == 0
                and validation["historical_archive_endpoint_requests"] == 0
                and validation["native_acceptance_claimed"] is False
                and validation["original_observed_outcome"]["host_status"] == prior["observed_host_status"]
                and manifest["original_parent_observed_outcome"] == validation["original_observed_outcome"],
                "A0 did not preserve the genuine failed340 custody boundary")
        for actual, expected in ((validation["manifest_record"],prior["manifest_record"]),
                                 (validation["primary_binding_record"],prior["primary_binding_record"]),
                                 (validation["whole_current_compact_record"],original_files[excluded]),
                                 (result["whole_future_six_record"],original_files[excluded]),
                                 (validation["retained_compact_record"],compact_record),
                                 (result["retained_compact320_record"],compact_record)):
            expected_record(projected(actual), projected(expected), "exact prior-byte correspondence")

        contract = self.spec["retained_a0_native_contract"]
        def optional_original(name, pointer, present_key, record_key, status_key, schema):
            present = p[present_key]
            expected = binding[pointer]
            if not present:
                require(expected is None and name not in original_files and prefix+name not in rows,
                        "Observed absent original is present")
                return None
            require(name in original_files and prefix+name in rows, "Observed original is missing")
            expected_record(complete_record(expected,pointer),p[record_key],"Root-bound optional original")
            expected_record(original_files[name],p[record_key],"complete optional original pointer")
            value = original_json(name)
            require(value["schema"] == schema and value["status"] == p[status_key]
                    and all(value[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")),
                    "Optional original has another schema, execution or outcome")
            return value
        attempt = optional_original(contract["attempt_member"],"observed_attempt",
            "observed_attempt_present","observed_native_attempt_record","observed_attempt_status",contract["attempt_schema"])
        acceptance = optional_original(contract["acceptance_member"],"observed_a0_acceptance",
            "observed_acceptance_present","observed_acceptance_record","observed_acceptance_status",contract["acceptance_schema"])
        success = result["status"] == contract["success_status"]
        if success:
            require(result["failure"] is None and result["native_failure"] is None
                    and result["component_started"] is True
                    and result["compact_input_byte_authority_validated"] is True
                    and attempt is not None and acceptance is not None
                    and attempt["status"] == acceptance["status"] == result["status"],
                    "Reported A0 success has incomplete original receipts")
        else:
            require(result["status"] == contract["failure_status"] and result["failure"] is not None,
                    "Genuine A0 failure cannot be relabelled as success")
        if attempt is not None:
            require(attempt["canonical_ledger_written"] is False
                    and attempt["provider_requests_by_component"] == 0,
                    "Unexpected original A0 provider or ledger action")
        observation = {"host_status":result["status"],"failure":result["failure"],
            "native_failure":result["native_failure"],"component_started":result["component_started"],
            "attempt_status":None if attempt is None else attempt["status"],
            "scoped_acceptance_status":None if acceptance is None else acceptance["status"],
            "qualification":"HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NATIVE_REVIEW" if success
                            else "HOST_FAILED; retained original receipts do not override that outcome"}
        require(manifest["observed_original_outcome"] == observation,
                "Original A0 outcome qualification changed")

        # All original340 current prefixes must survive the A0 selection, not only its object.
        prior_manifest_name = p["extra_exact_parent_provenance"][0]
        prior_binding_name = p["extra_exact_parent_provenance"][1]
        expected_record(original_files[prior_manifest_name],prior["manifest_record"],"literal original340 selection")
        expected_record(original_files[prior_binding_name],prior["primary_binding_record"],"literal original340 binding")
        prior_manifest, prior_binding = original_json(prior_manifest_name), original_json(prior_binding_name)
        require(prior_manifest["schema"] == prior["expected_manifest_schema"]
                and prior_manifest["source_commit"] == history["execution"]["source_commit"]
                and prior_manifest["run_id"] == history["execution"]["run_id"]
                and prior_manifest["job_id"] == history["execution"]["job_id"]
                and prior_binding["schema"] == prior["expected_primary_schema"]
                and prior_binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                and prior_binding["source_commit"] == history["execution"]["source_commit"]
                and str(prior_binding["run_id"]) == str(history["execution"]["run_id"])
                and str(prior_binding["attempt"]) == "1"
                and prior_binding["custody_errors"] == []
                and prior_binding["unverified_diagnostic_files"] == {},
                "Pinned original340 custody metadata differs")
        earlier_files = prior_binding["files"]
        require(len(earlier_files) == prior["primary_payload_files"],"Wrong original340 complete primary count")
        original340_current = {name:r for name,r in earlier_files.items()
                               if name.startswith(tuple(p["selection_prefixes"]))}
        preserved340 = {}
        for name, record in original340_current.items():
            member = history["parent_current_prefix"]+name
            require(member in original_files and prefix+member in rows,
                    "An original340 current source/context/evidence member is missing")
            expected_record(original_files[member],record,"unchanged original340 current "+name)
            expected_record(prior_manifest["files"][prior["output_prefix"]+name],record,
                            "original340 selection/native-member correspondence")
            preserved340[member] = record
        require({name for name in original_files if name.startswith(tuple(parent_prefixes))}
                == set(preserved340), "Unexpected original340 current-prefix addition")
        for name, expected in ((history["context_source"],history["source"]),
                               (history["context_audit"],history["audit"]),
                               (history["context_object"],history["object"])):
            require(name in original_files and prefix+name in rows,"Missing scoped accepted340 bytes")
            expected_record(original_files[name],expected,"accepted340 source/audit/object")
        for name, expected in history["originals"].items():
            require(expected["member"] in original_files,"Missing accepted340 original "+name)
            expected_record(original_files[expected["member"]],projected(expected),"accepted340 raw "+name)
        object_relative = prefix+history["context_object"]
        object_path = snapshot / safe_relative(object_relative)
        self.accepted340_record = file_record(object_path,history["object"]["bytes"],tick=self.remaining)
        expected_record(self.accepted340_record,history["object"],"live current accepted340 object")
        self.accepted340_location = {"root_directory":str(snapshot),"relative_path":object_relative}
        self.remaining()
        receipt = {
            "schema":"p196-remaining5-retained-a0-snapshot-authentication-v1",
            "status":"ALL_ORIGINAL_A0_SELECTED_BYTES_AND_ACCEPTED340_AUTHENTICATED_IN_CURRENT_NEXT18_CARRIER",
            **{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
            "historical_A0_companion_artifact":p["artifact"],
            "historical_A0_archive_live_hash_claimed":False,"historical_A0_archive_reconstructed":False,
            "manifest_record":identity(manifest_raw),"primary_binding_record":identity(binding_raw),
            "authenticated_original_selected_regular_files":len(member_records),
            "authenticated_original_selected_uncompressed_bytes":sum(v["bytes"] for v in member_records.values()),
            "retained_compact_record":self.compact_record,"original_observed_outcome":observation,
            "accepted340_execution":history["execution"],"accepted340_module":history["module"],
            "accepted340_object":self.accepted340_record,"accepted340_location":self.accepted340_location,
            "accepted340_root_admission":history["root_admission"],
            "accepted340_independent_review":history["independent_review"],
            "preserved_original340_current_records":preserved340,
            "preserved_parent_manifest_and_binding":{name:original_files[name] for name in extras},
            "accepted_prefix_compile_replay_audit":0,"A0_objects_installed":0,
            "failed_source_objects_installed":0,"accepted_base_objects":25,"accepted_base_files":60,
            "component_restored_objects":29,"component_restored_files":74,
            "all_selected_parent_bytes_preserved":True,"whole_original340_reconstructed":False,
            "historical_archive_endpoint_requests":0,"native_acceptance_claimed":False}
        new_json(self.out/"receipts/retained-a0-snapshot-authentication.json",receipt,self.out)
        return receipt

    def actual_component_binding(self):
        directory = self.workspace / safe_relative(self.spec["component"]["directory"])
        rec, body = file_record(directory / "run-binding.inactive.json",
                                self.spec["component"]["binding_template"]["bytes"], True)
        expected_record(rec, projected(self.spec["component"]["binding_template"]), "frozen component template")
        binding = json.loads(body)
        require(binding["state"] == "INACTIVE_SOURCE_ONLY_FIVE_REMAINING_CURRENT_CARRIER_AND_EXECUTION_UNBOUND"
                and binding["parent"] == self.scope["admitted_parent"],
                "Wrong exact inactive component")
        for name in ("source_commit", "base_commit", "run_id", "job_id", "attempt", "workflow_name",
                     "job_name", "root_input_review", "input_root", "runtime_root",
                     "whole_current_carrier_custody", "whole_compact_carrier_custody"):
            require(binding[name] is None, "Inactive component contains guessed current authority")
        require(binding["supplier_mode"] == "RESTORE_ACCEPTED25_MERGE_EXISTING3_RESTORE340_BUILD_FIVE_NEW"
                and self.post_next18_authenticated is True
                and self.accepted340_location is not None and self.accepted340_record is not None,
                "Accepted340 needs the complete authenticated current carrier first")
        accepted = dict(binding["accepted340_object"])
        require(accepted["state"] == "UNBOUND_NO_CURRENT_CARRIER_MEMBER_OBSERVED"
                and all(accepted[k] is None for k in ("current_source_commit", "root_directory",
                    "relative_path", "carrier_artifact_id", "carrier_custody_review")),
                "Inactive accepted340 binding contains guessed current authority")
        expected_record(self.accepted340_record, projected(self.scope["accepted340"]["object"]),
                        "authenticated current accepted340 object")
        accepted.update(state="ROOT_BOUND_AUTHENTICATED_CURRENT_CARRIER_MEMBER",
                        current_source_commit=self.source["source_commit"],
                        root_directory=self.accepted340_location["root_directory"],
                        relative_path=self.accepted340_location["relative_path"],
                        carrier_artifact_id=self.spec["parent"]["artifact"]["id"],
                        carrier_custody_review=self.spec["parent"]["root_custody_review"])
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
            state="ROOT_BOUND_COMPACT25_EXISTING_SUPPLIERS_ACCEPTED340_FOR_FIVE_FRESH",
            source_commit=self.source["source_commit"], base_commit=self.source["base_commit"],
            run_id=self.source["run_id"], job_id=self.job_id, attempt=1,
            workflow_name=self.spec["workflow"]["name"], job_name=self.spec["workflow"]["job_key"],
            root_input_review=self.source["root_host_review"], compact_parent=compact,
            accepted340_object=accepted,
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
            gate = self.component.OriginalRemainingFive(self.scope, self.scope_raw, binding, bound_raw, prepared)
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
            self.status = "RUNNING_ONLY_FIVE_FRESH_COMPILE_REPLAY_AND_SEVEN_FULL_ENDPOINT_AUDITS"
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
                    "Remaining5 gate failed; exact original stage streams remain retained")
            self.status = gate.status
        except BaseException as error:
            if self.gate is None and self.prepared is not None:
                new_json(self.out / "receipts/component-preparation-failure.json", {
                    "schema": "p196-original18-remaining5-post-next18-host-preparation-failure-v1",
                    "status": "FAILED_BEFORE_NATIVE", "failure": failure_record(error),
                    "provider_requests_by_component": 0, "native_processes": 0,
                    "whole_compact_remains_at": str(self.prepared.archive)}, self.out)
            raise

    def run(self):
        require_future_parent_ready(self.spec)
        token = os.environ.get("GH_TOKEN", "")
        require(token, "Current metadata and the one bound next18 primary need the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_post_next18(path)
        self.execute_component()

    def close(self, failure):
        new_json(self.out / "receipts/host-result.json", {
            "schema": "p196-original18-remaining5-post-next18-host-result-v1",
            "status": self.status if failure is None else "FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE",
            **{k: self.source[k] for k in ("source_commit", "base_commit", "run_id", "attempt")},
            "job_id": self.job_id, "failure": failure, "native_failure": self.native_failure,
            "component_started": self.component_started, "request_counts": self.counts,
            "whole_post_next18_record": self.archive_record,
            "retained_compact320_record": self.compact_record,
            "post_next18_complete_byte_authority_validated": self.post_next18_authenticated,
            "A0_new_objects_installed_into_remaining5": 0, "next18_objects_installed_into_remaining5": 0,
            "accepted340_authenticated_original_object": self.accepted340_record,
            "accepted340_authenticated_original_location": self.accepted340_location,
            "compact_input_byte_authority_validated": self.parent_validated,
            "native_scope": self.spec["component"]["unchanged_scope"],
            "accepted_prefix_recompilations": 0, "accepted_prefix_replays": 0,
            "canonical_ledger_written": False, "provider_requests_by_component": 0,
            "historical_archive_endpoint_requests": 0,
            "elapsed_seconds": time.monotonic() - self.started}, self.out)


def export_original_component_bindings(spec, out):
    """Export only two present original host bindings, separately from all native raw frames."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-remaining5-host-original-component-bindings-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json",
                                   "receipts/materialized-component-binding.json"]
            and cfg["receipt"] == "receipts/component-bindings-export.json"
            and cfg["prefix"] == "REMAINING5_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 8500000000
            and cfg["maximum_files"] == 2
            and all(cfg[k] == 0 for k in ("native_raw_members_added", "original_bytes_rewritten",
                    "missing_originals_synthesized", "provider_requests", "native_processes")),
            "Wrong fixed original-binding export contract")
    root_directory(str(out))
    started = time.monotonic()
    emitted, total = 0, 0
    files, missing, errors = {}, [], []
    source = {"source_commit": os.environ.get("GITHUB_SHA"),
              "run_id": os.environ.get("GITHUB_RUN_ID"),
              "attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}

    def remaining():
        require(time.monotonic() - started < cfg["wall_seconds"],
                "Original-binding export time bound exhausted")

    def emit(kind, value):
        nonlocal emitted
        remaining()
        line = cfg["prefix"] + "_" + kind + " " + json.dumps(
            value, sort_keys=True, separators=(",", ":"))
        size = len(line.encode("utf-8")) + 1
        require(emitted + size <= cfg["console_bytes"],
                "Original-binding console byte bound exhausted")
        print(line, flush=True)
        emitted += size

    for ordinal, member in enumerate(cfg["members"]):
        path = out / safe_relative(member)
        if not path.exists() and not path.is_symlink():
            missing.append(member)
            continue
        try:
            remaining()
            record, raw = file_record(path, cfg["per_file_bytes"], keep=True, tick=remaining)
            require(identity(raw) == record, "Original-binding complete byte identity differs")
            total += len(raw)
            require(total <= cfg["total_original_bytes"],
                    "Original-binding aggregate raw byte bound exhausted")
            chunks = max(1, (len(raw) + cfg["chunk_raw_bytes"] - 1) // cfg["chunk_raw_bytes"])
            transfer = cfg["first_transfer_id"] + ordinal
            header = {"schema": cfg["schema"], **source, "transfer_id": transfer,
                      "member": member, "record": record, "chunks": chunks,
                      "chunk_raw_bytes": cfg["chunk_raw_bytes"],
                      "native_acceptance_claimed": False}
            emit("BEGIN", header)
            for number in range(chunks):
                part = raw[number * cfg["chunk_raw_bytes"]:(number + 1) * cfg["chunk_raw_bytes"]]
                encoded = base64.b64encode(part).decode("ascii")
                require(len(encoded) <= cfg["chunk_base64_bytes"],
                        "Original-binding encoded chunk bound exhausted")
                emit("CHUNK", {"transfer_id": transfer, "member": member,
                               "index": number, "count": chunks, "base64": encoded})
            emit("COMPLETE", {**header, "status": "COMPLETE_ORIGINAL_BYTES"})
            files[member] = record
        except BaseException as error:
            errors.append({"member": member, **failure_record(error)})
    report = {"schema": cfg["schema"],
              "status": "ALL_TWO_ORIGINAL_BINDINGS_EXPORTED" if len(files) == 2 and not errors
                        else "PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE",
              **source, "files": files, "missing_originals": missing, "export_errors": errors,
              "raw_original_bytes_read": total, "raw_frame_console_bytes": emitted,
              "caps": cfg, "native_raw_members_added": 0,
              "native_acceptance_claimed": False, "original_bytes_rewritten": 0,
              "missing_originals_synthesized": 0, "provider_requests": 0, "native_processes": 0}
    record = new_json(out / cfg["receipt"], report, out)
    emit("EXPORT", {"schema": cfg["schema"], "receipt": cfg["receipt"],
                    "record": record, "report": report})
    return report


def collect(spec):
    """Retain the complete next18 primary, its selected whole parentA0 snapshot, exact compact320 and remaining5 trees."""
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
            require(observed["schema"] == "p196-original18-remaining5-post-next18-request-event-v1"
                    and observed["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(observed["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and observed["attempt"] == 1
                    and all(type(observed[k]) is int and observed[k] in (0, 1) for k in names)
                    and observed["parent_storage_transfers"] <= observed["parent_archive_endpoint_requests"],
                    "Wrong measured single-request counter")
            counts = {k: observed[k] for k in names}
    except BaseException as error:
        errors.append({"phase": "small-request-counter", **failure_record(error)})
    # These two originals are outside native raw frames; absence on failure is not synthesized.
    try:
        exported = export_original_component_bindings(spec, out)
        if exported["export_errors"]:
            errors.append({"phase": "original-component-bindings-export",
                           "errors": exported["export_errors"]})
    except BaseException as error:
        errors.append({"phase": "original-component-bindings-export", **failure_record(error)})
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
            errors.append({"phase": "whole-compact-identity", "message": "Wrong complete versus partial custody"})
    compact_record = files.get(spec["paths"]["compact_archive"])
    compact_verified = (compact_record is not None
                        and compact_record["bytes"] == spec["compact_parent"]["artifact"]["bytes"]
                        and compact_record["sha256"] == spec["compact_parent"]["artifact"]["sha256"])
    if compact_record is not None and not compact_verified:
        errors.append({"phase": "local-compact320-identity", "message": "Wrong carried compact320 bytes"})
    result = {
        "schema": "p196-original18-remaining5-post-next18-complete-custody-v1",
        "status": "COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts": counts, "request_counts_known": counts is not None,
        "post_next18_parent_artifact": art,
        "whole_post_next18_member": spec["paths"]["archive"] if verified else None,
        "whole_post_next18_verified": verified,
        "retained_compact320_member": spec["paths"]["compact_archive"] if compact_verified else None,
        "retained_compact320_record": compact_record, "retained_compact320_verified": compact_verified,
        "historical_compact320_artifact": spec["compact_parent"]["artifact"],
        "observed_post_next18_validation": files.get("receipts/post-next18-compact-authentication.json"),
        "observed_original_component_bindings_export": files.get(spec["host_binding_export"]["receipt"]),
        "A0_native_objects_installed_into_remaining5": 0, "next18_objects_installed_into_remaining5": 0,
        "historical_archive_endpoint_requests": 0,
        "recursive_history_copies": 0, "relocated_once": relocation,
        "fallback_upload_paths": fallback, "files": files, "copied_files": len(files),
        "unverified_diagnostic_files": unverified, "custody_errors": errors,
        "collector_provider_requests": 0, "collector_native_processes": 0,
        "native_acceptance_claimed_by_collector": False,
        "observed_parent_validation": files.get("child/evidence/accepted29-prefix340-validation.json"),
        "observed_remaining5_acceptance": files.get("child/evidence/original18-remaining5-acceptance.json"),
        "observed_attempt": files.get("child/evidence/attempt-result.json"),
        "selected_scope": spec["component"]["unchanged_scope"],
        "expanded_runtime_upload_required": False,
        "exact_runtime_zip_retained": files.get("input/runtime-cache/exact-r95.zip")}
    rec = new_json(binding_path, result, out)
    print("REMAINING5_NEXT18_CUSTODY " + json.dumps({
        "status": result["status"], "binding_record": rec, "files": len(files),
        "unverified_files": len(unverified), "custody_errors": len(errors),
        "whole_post_next18_verified": verified, "retained_compact320_verified": compact_verified,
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
        print("REMAINING5_NEXT18_SOURCE " + json.dumps({
            "status": source["status"], "source_commit": source["source_commit"],
            "selected_files": len(source["source_records"]), "provider_requests": 0,
            "new_modules": 5, "full_endpoints": 7, "explicit_arguments": 96}, sort_keys=True), flush=True)
        return 0
    host = RemainingFiveHost(spec, raw, workspace, tmp, source, component, scope, scope_raw)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("REMAINING5_NEXT18_HOST_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
    require(failure is None, "Current remaining5 host failed; current compact and raw evidence remain retained")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
