#!/usr/bin/env python3
"""One actual352 primary; preserve all originals and run only three remaining original18 modules."""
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
SPEC_GIT = "e0c10ee8dc97df1f5ebffbbf8b98369a697d6cba"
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


h = verified_module(HERE / "helpers/custody_transport.py", TRANSPORT, "remaining3_retained352_transport")
require, identity, projected = h.require, h.identity, h.projected
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json, read_json = h.file_record, h.new_bytes, h.new_json, h.read_json
expected_record, failure_record = h.expected_record, h.failure_record


def load_spec():
    spec, raw, rec = read_json(HERE / "host-spec.json", 1024 * 1024)
    require(rec["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-original18-remaining3-retained352-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm", "Wrong exact remaining3 host specification")
    require(spec["component"]["controller"]["computed_git_blob"] == "8a297eb8dfb2d31b494dde9c86924941198cf49c"
            and spec["component"]["spec"]["computed_git_blob"] == "4ef858ad7e38f75c9e71d2b817b686a5e106c863"
            and spec["component"]["binding_template"]["computed_git_blob"] == "c999adb185a0b2dfbd0ab5d0610c5328d62f3457"
            and spec["component"]["parent_helper"]["computed_git_blob"] == "1c1171386699bb2f427e71365b547ccc6aebfc35",
            "The literal remaining3 component changed")
    require(spec["counts"] == {"base_objects":25,"base_context_files":60,"existing_supplier_objects":3,"accepted340_objects":1,"accepted352_objects":2,"parent_objects":31,"parent_context_files":80,"new_source_compiles":3,"new_object_replays":3,"new_full_audits":3,"new_full_endpoints":5,"explicit_arguments":60,"native_stages":9,"initial_context_files":86,"final_objects":34,"final_context_files":89,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,"failed_source_objects_installed":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,"current_job_metadata_requests":1,"current_primary_archive_endpoint_requests":1,"current_primary_storage_transfers":1,"historical_archive_requests":0},
            "Wrong remaining3 counts or accepted-rerun policy")
    require(len(spec["source_files"]) == 107 and spec["native_component_unchanged"] is True
            and spec["component"]["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and spec["component"]["native_prior_debits"]["wall_seconds"] == 662
            and spec["component"]["native_prior_debits"]["cpu_seconds"] == 605
            and spec["native_limits"]["overall_wall_seconds"] == 1800
            and spec["native_limits"]["overall_cpu_seconds"] == 1800
            and spec["native_limits"]["virtual_memory_bytes"] == 8589934592
            and spec["native_limits"]["one_cpu"] is True and spec["native_limits"]["threads"] == 1,
            "Wrong literal source closure or finite native policy")
    require(spec["parent"]["artifact"] == {
                "id":17966102054,"bytes":3706539217,
                "sha256":"354053b8e49b4b8b0a4541ec4990539ef57cc70c04b9ad2f16ff72860107fe6c"}
            and spec["parent"]["root_custody_review"] == "b8db61b42b46baebf092da0e983f7a05cc9890fd"
            and spec["accepted352"]["independent_review"] == "cf1f10cdf346d8023c40f0c378651d79e0b5fc55"
            and spec["parent"]["primary_payload_files"] == 1260
            and spec["parent"]["regular_files"] == 1261
            and spec["limits"]["parent_max_archive_bytes"] == 5368709120
            and spec["limits"]["parent_expanded_bytes"] == 5368709120,
            "Actual352 carrier or scoped admission differs")
    require(spec["accepted_next18"]["status"] == "ROOT_AND_INDEPENDENT_ADMITTED_A0_NEXT18"
            and spec["accepted_next18"]["carrier"]["artifact_id"] == 17964920078
            and spec["accepted_next18"]["carrier"]["archive_record"] == {
                "bytes":2178043270,"sha256":"dfcafa010b1ac0360c66a40672ee4ccd6bef080c98ec27c9e0ba0d232ca66b48"}
            and spec["compact_parent"]["artifact"]["id"] == 17951617177
            and spec["compact_parent"]["selection_record"] is None,
            "Retained349 or the local compact320 authority differs")
    require(spec["parent"]["output_prefix"] == "p196-original18-remaining5-post-next18-evidence/"
            and spec["parent"]["nested_next18_member"] == "original/current-next18-primary.zip"
            and spec["parent"]["parent_snapshot_prefix"] == "parentNext18/"
            and 17964920078 in spec["forbidden_artifact_ids"]
            and 17951617177 in spec["forbidden_artifact_ids"]
            and spec["derived_archive"]["extract_whole349_copy"] is False
            and spec["companion"]["enabled"] is False,
            "No guessed root, truncated companion, duplicate349 copy or historical endpoint is permitted")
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
    """The actual352 primary must be observed and Root-bound before any provider request."""
    require(spec["skeleton"]["adapter_logic_complete"] is True
            and spec["skeleton"]["actual_parent_authority_bound"] is True,
            "Actual352 custody is not observed and bound")
    p = spec["parent"]
    for name in ("source_commit","base_commit","root_custody_review"):
        require(type(p[name]) is str and re.fullmatch("[0-9a-f]{40}",p[name]),
                "Unbound actual352 " + name)
    for name in ("run_id","job_id","regular_files","primary_payload_files"):
        require(type(p[name]) is int and p[name] > 0, "Unbound actual352 " + name)
    require(type(p["attempt"]) is int and p["attempt"] == 1
            and p["regular_files"] == p["primary_payload_files"] + 1
            and p["regular_files"] <= spec["limits"]["parent_zip_entries"],
            "Wrong bound current primary inventory")
    art = p["artifact"]
    require(type(art) is dict and set(art) == {"id","bytes","sha256"}
            and type(art["id"]) is int and art["id"] > 0
            and art["id"] not in spec["forbidden_artifact_ids"]
            and type(art["bytes"]) is int and 0 < art["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and type(art["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",art["sha256"]),
            "Only the newly bound remaining5 primary may be requested")
    for name in ("primary_binding_record","root_custody_review_record"):
        complete_record(p[name],name)
        require(0 < p[name]["bytes"] <= spec["limits"]["small_json_bytes"], "Oversized original authority")
    require(p["root_custody_review_record"]["computed_git_blob"] == p["root_custody_review"]
            and p["archive_role"] == "ACTUAL352_PRIMARY_COMPLETE_CUSTODY_PARTIAL_PREFIX_RESTORATION"
            and p["inventory_identity_mode"] == "EXACT_WHOLE_PRIMARY_AND_COMPLETE_BOUND_PAYLOAD_TABLE",
            "Actual352 authority is not a complete primary-custody decision")
    for record in (spec["accepted352"]["root_admission_record"],spec["accepted352"]["independent_review_record"]):
        complete_record(record,"scoped actual352 admission")
    require(spec["accepted352"]["state"] == "ROOT_AND_INDEPENDENT_SCOPED_TWO_MODULE_PREFIX_ADMITTED"
            and spec["accepted352"]["root_admission_record"] == p["root_custody_review_record"]
            and spec["accepted352"]["independent_review_record"]["computed_git_blob"]
                == p["independent_native_review"],
            "Both exact scoped352 authorities are required")
    success = p["observed_host_status"] == spec["parent_native_contract"]["success_status"]
    require(success or p["observed_host_status"] == spec["parent_native_contract"]["failure_status"],
            "The future original remaining5 outcome is not observed")
    for present,record,status in (
            ("observed_attempt_present","observed_native_attempt_record","observed_attempt_status"),
            ("observed_acceptance_present","observed_acceptance_record","observed_acceptance_status")):
        require(type(p[present]) is bool, "Unknown original presence is not absence")
        if p[present]:
            complete_record(p[record],record)
            require(0 < p[record]["bytes"] <= spec["limits"]["small_json_bytes"]
                    and type(p[status]) is str and 0 < len(p[status]) <= 128, "Unbound original outcome")
        else:
            require(p[record] is None and p[status] is None, "Absent original has invented identity")
    require(not success or (p["observed_attempt_present"] and p["observed_acceptance_present"]
            and p["observed_attempt_status"] == p["observed_acceptance_status"] == p["observed_host_status"]),
            "Reported remaining5 success requires its genuine complete original receipts")



def validate_remaining3_input_contract(spec, scope):
    selected = spec["strict_input_selection"]
    modules = sorted(name[:-6].replace("/",".") for name in scope["parent_context"] if name.endswith(".olean"))
    require(modules == selected["base_modules"] and len(modules) == 25
            and sorted(scope["parent_context"]) == selected["base_context_paths"]
            and len(scope["parent_context"]) == 60, "Strict base25 context differs")
    require(sorted(scope["accepted352"]["restored_context"]) == selected["accepted_parent_context_paths"]
            and len(scope["accepted352"]["restored_context"]) == 80
            and sorted(scope["accepted352"]["restored_objects"]) == selected["accepted_parent_objects"]
            and len(scope["accepted352"]["restored_objects"]) == 31
            and scope["counts"]["retained_parent_objects"] == 31
            and scope["counts"]["retained_parent_context_files"] == 80
            and scope["counts"]["initial_context_files"] == 86
            and scope["counts"]["final_context_objects"] == 34
            and scope["counts"]["final_context_files"] == 89
            and scope["retry_budget"]["aggregate_debit"] == {"wall_seconds":662,"cpu_seconds":605}
            and scope["retry_budget"]["cumulative_native_group_caps"] == spec["component"]["native_group_caps"],
            "Remaining3 restoration or preserved cumulative costs differ")
    require(scope["work_directory"] == spec["paths"]["child_work_directory"]
            and scope["paths"]["input_directory"] == spec["paths"]["materialized_input_directory"]
            and scope["paths"]["runtime_directory"] == spec["paths"]["runtime_directory"],
            "Component-owned physical roots differ")
    require(scope["accepted352"]["authority"]["root"]["git_blob"] == spec["accepted352"]["root_admission"]
            and scope["accepted352"]["authority"]["peer"]["git_blob"] == spec["accepted352"]["independent_review"]
            and scope["accepted352"]["whole_batch_outcome"] == "FAILURE"
            and scope["accepted352"]["failed_object_installed"] is False
            and scope["accepted352"]["after_native_compiler_observation"] is None,
            "The partial-prefix admission or failed-batch boundary differs")
    require(selected["failed_source_objects_installed"] == selected["A0_objects_installed"]
                == selected["next18_objects_installed"] == 0
            and [r["module"] for r in scope["targets"]] == [
                "P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate",
                "P196.Actual196NongrowthAdjacency.ZeroGapOriginal88UnguardedReturn",
                "P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingProfile"],
            "Only the three remaining targets enter the new native queue")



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
              "optional_companion_disabled"}
    require(set(activation) == fields
            and activation["schema"] == "p196-original18-remaining3-retained352-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE_CURRENT352_PRIMARY_FOR_REMAINING3",
            "Inactive current host activation")
    for field in ("base_commit", "root_host_review", "fresh_carrier_clearance"):
        require(type(activation[field]) is str and re.fullmatch("[0-9a-f]{40}", activation[field]),
                "Current base, source review, or sole carrier clearance is not bound")
    expected = {"repository": spec["repository"], "branch": spec["branch"], "workflow_name": w["name"],
                "job_key": w["job_key"], "job_name": w["job_name"], "workflow_path": w["active_path"],
                "spec_git_blob": SPEC_GIT, "parent_artifact_id": spec["parent"]["artifact"]["id"]}
    require(all(activation[k] == value for k, value in expected.items()), "Wrong activation selection")
    own, own_raw = file_record(HERE / "remaining3_host.py", 256 * 1024, True)
    require(own["computed_git_blob"] == activation["controller_git_blob"], "Wrong host controller")
    ast.parse(own_raw.decode("utf-8"), filename="remaining3_host.py")
    require(activation["optional_companion_disabled"] is True and spec["companion"]["enabled"] is False,
            "No unreviewed compact selection is enabled")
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
    review_path = workspace / safe_relative(spec["parent"]["root_custody_review_file"])
    review_record, review_raw = file_record(review_path, spec["limits"]["small_json_bytes"], True)
    expected_record(review_record, spec["parent"]["root_custody_review_record"], "future original custody review")
    require(type(json.loads(review_raw.decode("utf-8", errors="strict"))) is dict,
            "Future Root custody review is not a complete JSON envelope")
    records[spec["parent"]["root_custody_review_file"]] = review_record
    for path, rec in records.items():
        require(identity(h.git(workspace, ["show", activation["base_commit"] + ":" + path])) == rec,
                "Reviewed source changed after the clean base")
    directory = workspace / safe_relative(spec["component"]["directory"])
    component = verified_module(directory / "original18_remaining3_after352.py", spec["component"]["controller"],
                                "compact25_remaining3_component")
    component_spec, component_raw = component.load_spec()
    expected_record(identity(component_raw), spec["component"]["spec"], "unchanged component spec")
    require(component_spec["limits"] == spec["native_limits"]
            and component_spec["preparation_limits"] == spec["preparation_limits"]
            and component_spec["counts"]["native_stages"] == 9
            and component_spec["counts"]["explicit_arguments"] == 60,
            "Frozen remaining3 scope or finite limits changed")
    validate_remaining3_input_contract(spec, component_spec)
    for name in ("root","peer"):
        row = component_spec["accepted352"]["authority"][name]
        original_record, original_raw = file_record(directory / safe_relative(row["path"]),row["bytes"],True)
        expected_record(original_record,projected(row),"scoped352 " + name + " authority")
        value = json.loads(original_raw.decode("utf-8",errors="strict"))
        for check in row["checks"]:
            leaf = value
            for key in check["path"]:
                leaf = leaf[key]
            require(leaf == check["equals"],"Scoped352 " + name + " authority field differs")
    source.update(base_commit=activation["base_commit"], root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"])
    source.update(schema="p196-original18-remaining3-retained352-source-gate-v1", status="EXACT_SOURCE_GATE_PASSED",
                  source_records=records, changed_paths=changed, activation_record=arec,
                  provider_requests_before_source_gate=0)
    return workspace, tmp, source, component, component_spec, component_raw


class RemainingThreeHost(h.RemainingFourHost):
    """Five reviewed request methods and three bounded local ZIP methods are inherited."""
    def __init__(self, spec, raw, workspace, tmp, source, component, scope, scope_raw):
        self.spec, self.raw, self.workspace, self.tmp, self.source = spec, raw, workspace, tmp, source
        self.component, self.scope, self.scope_raw, self.g = component, scope, scope_raw, component.g
        self.started, self.event_number, self.job_id = time.monotonic(), 0, None
        self.counts = {"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,"parent_storage_transfers":0}
        self.archive_record, self.prepared, self.gate = None, None, None
        self.parent_validated, self.component_started, self.component_closed = False, False, False
        self.remaining5_authenticated = False
        self.compact_record = self.nested_record = self.parent_binding_record = None
        self.parent_member_records, self.observed_remaining5 = {}, None
        self.current_restore_locations, self.current_restore_records, self.original352_records = {}, {}, {}
        self.status, self.native_failure = "STARTED_NO_NATIVE_ACCEPTANCE", None
        self.out = tmp / spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(), "Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","retained","metadata","receipts","source"):
            (self.out/name).mkdir(mode=0o700)
        for relative in ("materialized_input_directory","runtime_directory","child_work_directory"):
            target = tmp / spec["paths"][relative]
            require(not target.exists() and not target.is_symlink(), "Existing owned component output")
        new_json(self.out/"receipts/source-preflight.json", source, self.out)
        for relative, rec in source["source_records"].items():
            actual, data = file_record(workspace/safe_relative(relative), rec["bytes"], True)
            expected_record(actual,rec,relative)
            new_bytes(self.out/"source"/safe_relative(relative),data,self.out,readonly=True)


    def event(self, state, **extra):
        self.event_number += 1
        return new_json(self.out / ("receipts/request-event-" + str(self.event_number).zfill(3) + ".json"), {
            **self.source, "schema": "p196-original18-remaining3-retained352-request-event-v1", "event": self.event_number,
            "state": state, **self.counts, "historical_archive_endpoint_requests": 0, **extra}, self.out)

    def authenticate_current352_primary(self, path):
        """Authenticate actual352 once; preserve all originals and expose only admitted340/352 object inputs."""
        require_future_parent_ready(self.spec)
        p, ref, lim = self.spec["parent"], self.spec["producer_reference"], self.spec["limits"]
        known, inp = self.spec["accepted_next18"], self.spec["accepted_next18_input"]
        expected_counts = {"current_job_metadata_requests":1,"parent_archive_endpoint_requests":1,
                           "parent_storage_transfers":1}
        require(self.counts == expected_counts
                and self.archive_record["bytes"] == p["artifact"]["bytes"]
                and self.archive_record["sha256"] == p["artifact"]["sha256"],
                "The complete current remaining5 primary must be authenticated first")
        prefix, retained_prefix = p["output_prefix"], p["parent_snapshot_prefix"]
        snapshot = self.out/self.spec["paths"]["parent_snapshot"]
        require(not snapshot.exists() and not snapshot.is_symlink(), "Existing parent snapshot")
        snapshot.mkdir(mode=0o700)
        with zipfile.ZipFile(path,"r") as archive:
            members = self.zip_members(archive,lim["parent_zip_entries"],lim["parent_expanded_bytes"])
            binding_name = prefix+p["primary_binding_member"]
            require(len(members) == p["regular_files"] == p["primary_payload_files"]+1
                    and binding_name in members, "Wrong complete remaining5 primary inventory")
            binding, binding_raw = self.read_member(archive,members[binding_name],p["primary_binding_record"])
            require(binding["schema"] == p["expected_primary_schema"]
                    and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and binding["source_commit"] == p["source_commit"]
                    and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                    and binding["request_counts_known"] is True
                    and binding["request_counts"] == p["expected_original_request_counts"]
                    and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                    and binding["fallback_upload_paths"] == []
                    and binding["post_next18_parent_artifact"] == {
                        "id":known["carrier"]["artifact_id"],**known["carrier"]["archive_record"]}
                    and binding["whole_post_next18_verified"] is True
                    and binding["whole_post_next18_member"] == p["nested_next18_member"]
                    and binding["retained_compact320_verified"] is True
                    and binding["retained_compact320_member"] == p["compact_member"]
                    and binding["historical_compact320_artifact"] == self.spec["compact_parent"]["artifact"]
                    and binding["A0_native_objects_installed_into_remaining5"] == 0
                    and binding["next18_objects_installed_into_remaining5"] == 0
                    and binding["historical_archive_endpoint_requests"] == binding["recursive_history_copies"] == 0
                    and binding["selected_scope"] == p["producer_scope"]
                    and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0
                    and binding["native_acceptance_claimed_by_collector"] is False,
                    "Incomplete or mismatched genuine remaining5 custody")
            files = binding["files"]
            require(type(files) is dict and len(files) == binding["copied_files"] == p["primary_payload_files"],
                    "Wrong complete remaining5 payload count")
            for name,record in files.items():
                safe_relative(name)
                complete_record(record,name)
            require(set(members) == {prefix+name for name in files} | {binding_name},
                    "The new primary differs from its complete original member table")
            expanded_bytes = len(binding_raw)+sum(record["bytes"] for record in files.values())
            require(expanded_bytes == sum(info.file_size for info in members.values())
                    and expanded_bytes <= lim["parent_expanded_bytes"], "Primary expansion bound differs")
            for name,record in files.items():
                require(members[prefix+name].file_size == record["bytes"], "Wrong primary member length")
            nested_name, compact_name = p["nested_next18_member"],p["compact_member"]
            require(nested_name in files and compact_name in files, "Required carried archives are absent")
            nested_record, compact_record = files[nested_name],files[compact_name]
            require({k:nested_record[k] for k in ("bytes","sha256")} == known["carrier"]["archive_record"],
                    "The retained whole349 archive changed")
            require({k:compact_record[k] for k in ("bytes","sha256")} ==
                    {k:self.spec["compact_parent"]["artifact"][k] for k in ("bytes","sha256")},
                    "The retained compact320 archive changed")
            expected_record(projected(binding["retained_compact320_record"]),compact_record,
                            "genuine current compact pointer")
            selected = sorted(name for name in files if name.startswith(tuple(p["selection_prefixes"]))
                              or name.startswith(retained_prefix))
            require(nested_name not in selected and compact_name not in selected
                    and not any(name.startswith(("input/","accepted27-input/")) for name in selected),
                    "Whole archives and expanded inputs are not snapshot members")
            require(sum(files[name]["bytes"] for name in selected)+len(binding_raw)
                    <= lim["materialized_parent_selected_bytes"], "Bounded complete selected snapshot is too large")
            materialized = {prefix+name:files[name] for name in selected}
            materialized[binding_name] = p["primary_binding_record"]
            new_bytes(snapshot/safe_relative(binding_name),binding_raw,snapshot,readonly=True)
            # Rehash every payload; materialize only the exact selected snapshot and local compact320.
            # Whole349 remains inside the preserved current352 primary; no duplicate ZIP is extracted.
            for name in sorted(files,key=lambda x:members[prefix+x].header_offset):
                destination = None
                if name in selected:
                    destination = snapshot/safe_relative(prefix+name)
                elif name == compact_name:
                    destination = self.out/self.spec["paths"]["compact_archive"]
                self.stream_member(archive,members[prefix+name],files[name],destination)
            self.compact_record,self.nested_record = compact_record,nested_record
            self.parent_binding_record,self.parent_member_records = identity(binding_raw),materialized

            def original_json(relative):
                require(relative in files and prefix+relative in materialized, "Required original was not preserved: "+relative)
                value,raw,record = read_json(snapshot/safe_relative(prefix+relative),lim["small_json_bytes"])
                expected_record(record,files[relative],"complete original "+relative)
                return value

            source = original_json("receipts/source-preflight.json")
            result = original_json("receipts/host-result.json")
            validation = original_json("receipts/post-next18-compact-authentication.json")
            require(source["schema"] == p["expected_source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and result["schema"] == p["expected_result_schema"] and result["status"] == p["observed_host_status"]
                    and validation["schema"] == "p196-remaining5-post-next18-compact-authentication-v1"
                    and validation["status"] == "WHOLE_NEXT18_PRIMARY_ALL_PAYLOADS_COMPLETE_PARENTA0_AND_ACCEPTED340_AUTHENTICATED",
                    "Wrong literal original producer schemas or outcome")
            for key in ("source_commit","base_commit","run_id","attempt"):
                require(source[key] == result[key] == p[key], "Original remaining5 execution differs: "+key)
            require(result["job_id"] == p["job_id"] and result["request_counts"] == expected_counts
                    and result["post_next18_complete_byte_authority_validated"] is True
                    and result["A0_new_objects_installed_into_remaining5"] == 0
                    and result["next18_objects_installed_into_remaining5"] == 0
                    and result["accepted_prefix_recompilations"] == result["accepted_prefix_replays"] == 0
                    and result["canonical_ledger_written"] is False
                    and result["provider_requests_by_component"] == result["historical_archive_endpoint_requests"] == 0
                    and result["native_scope"] == p["producer_scope"], "Original remaining5 control differs")
            for actual,expected in ((result["whole_post_next18_record"],nested_record),
                    (result["retained_compact320_record"],compact_record),
                    (validation["whole_current_primary_record"],nested_record),
                    (validation["primary_binding_record"],projected(known["carrier_binding_record"])),
                    (validation["retained_compact_record"],compact_record)):
                expected_record(projected(actual),expected,"original nested-byte identity")
            require(all(validation[k] == known["execution"][k]
                        for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                    and validation["current_primary_artifact"] == {
                        "id":known["carrier"]["artifact_id"],**known["carrier"]["archive_record"]}
                    and validation["authenticated_all_primary_payloads"] == inp["original_primary_payload_files"]
                    and validation["accepted_prefix_compile_replay_audit"] == 0
                    and validation["A0_objects_installed"] == validation["next18_objects_installed"] == 0,
                    "The carried349 provenance differs")
            producer_records = {row["path"]:projected(row) for row in ref["source_files"]}
            for key,field in (("controller_path","host"),("spec_path","spec"),
                              ("inactive_path","inactive_workflow"),("companion_path","selector")):
                producer_records[ref["workflow"][key]] = ref[field]
            require(source["source_records"] == producer_records, "Original full producer source closure differs")
            for relative,expected in producer_records.items():
                member = "source/"+relative
                require(member in files and prefix+member in materialized, "Original producer text is missing")
                expected_record(files[member],expected,"literal original producer "+relative)
            job = original_json("receipts/current-job-binding.json")
            require(job["source_commit"] == p["source_commit"] and job["run_id"] == p["run_id"]
                    and job["job_id"] == p["job_id"] and job["attempt"] == 1,
                    "Original current-job binding differs")

            # Compare the carried349 snapshot with its own unchanged complete original binding.
            old_root = retained_prefix+inp["original_primary_output_prefix"]
            old_binding_name = old_root+inp["original_primary_binding_member"]
            require(old_binding_name in files, "Complete original349 primary binding was not carried")
            expected_record(files[old_binding_name],projected(known["carrier_binding_record"]),"genuine original349 binding")
            old_binding = original_json(old_binding_name)
            require(old_binding["schema"] == known["carrier_binding_schema"]
                    and old_binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and old_binding["source_commit"] == known["execution"]["source_commit"]
                    and str(old_binding["run_id"]) == str(known["execution"]["run_id"])
                    and str(old_binding["attempt"]) == "1"
                    and len(old_binding["files"]) == old_binding["copied_files"] == known["carrier_payload_files"],
                    "Wrong literal original349 member table")
            old_files = old_binding["files"]
            for name,record in old_files.items():
                safe_relative(name)
                complete_record(record,"original349 "+name)
            old_selected = {old_root+name:record for name,record in old_files.items()
                if name.startswith(tuple(inp["original_materialization_prefixes"]))
                or name.startswith(inp["original_parent_snapshot_prefix"])}
            old_selected[old_binding_name] = projected(known["carrier_binding_record"])
            require({name for name in files if name.startswith(retained_prefix)} == set(old_selected),
                    "The complete carried parentNext18 snapshot was truncated or expanded")
            for name,record in old_selected.items():
                expected_record(files[name],record,"unchanged carried349 "+name)
            expected_record(old_files[inp["original_compact_member"]],compact_record,"one separately carried compact320")
            original_rows = {inp["original_primary_output_prefix"]+name:record for name,record in old_files.items()
                if name == inp["original_compact_member"]
                or name.startswith(tuple(inp["original_materialization_prefixes"]))
                or name.startswith(inp["original_parent_snapshot_prefix"])}
            original_rows[inp["original_primary_output_prefix"]+inp["original_primary_binding_member"]] = projected(known["carrier_binding_record"])
            require(validation["materialized_original_records"] == original_rows,
                    "Original349 materialization receipt differs from its complete projected table")
            for relative,row in known["evidence_members"].items():
                member = old_root+row["primary_member"]
                require(member in old_selected, "Required genuine parent27 input is missing")
                expected_record(files[member],projected(row["record"]),"actual349 original "+relative)

            original352_records = {}
            for row in self.spec["accepted352"]["original_native_records"]:
                name = "child/evidence/"+row["member"]
                require(name in files and prefix+name in materialized,"Missing original352 native record")
                expected_record(files[name],projected(row["record"]),"original352 "+name)
                original352_records[name] = files[name]
            for row in self.spec["accepted352"]["original_binding_records"]:
                name = row["member"]
                require(name in files and prefix+name in materialized,"Missing original352 host binding")
                expected_record(files[name],projected(row["record"]),"original352 binding "+name)
                original352_records[name] = files[name]
            require(len(original352_records) == 54,"The complete52+2 original352 boundary changed")
            locations, object_records = {}, {}
            require(len(self.spec["restored_current_objects"]) == 3,
                    "Only admitted340 and the two admitted352 objects are eligible")
            for module,row in self.spec["restored_current_objects"].items():
                require(row["module"] == module,"Current restore module key differs")
                for field in ("source","audit","object"):
                    name = row[field+"_member"]
                    require(name in files and prefix+name in materialized,"Missing admitted source/audit/object")
                    expected_record(files[name],row[field],"original352 "+module+" "+field)
                member = prefix+row["object_member"]
                actual = file_record(snapshot/safe_relative(member),row["object"]["bytes"],tick=self.remaining)
                expected_record(actual,row["object"],"physical admitted object "+module)
                locations[module] = {"root_directory":str(snapshot),"relative_path":member}
                object_records[module] = actual
            self.current_restore_locations,self.current_restore_records = locations,object_records
            self.original352_records = original352_records
            contract = self.spec["parent_native_contract"]
            def optional_original(name,pointer,present_key,record_key,status_key,schema):
                present,expected = p[present_key],binding[pointer]
                if not present:
                    require(expected is None and name not in files, "Observed absent remaining5 original is present")
                    return None
                require(name in files, "Observed remaining5 original is missing")
                expected_record(complete_record(expected,pointer),p[record_key],"Root-bound original pointer")
                expected_record(files[name],p[record_key],"whole remaining5 optional original")
                value = original_json(name)
                require(value["schema"] == schema and value["status"] == p[status_key]
                        and all(value[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")),
                        "Remaining5 original schema/execution/outcome differs")
                return value
            attempt = optional_original(contract["attempt_member"],"observed_attempt",
                "observed_attempt_present","observed_native_attempt_record","observed_attempt_status",contract["attempt_schema"])
            acceptance = optional_original(contract["acceptance_member"],"observed_remaining5_acceptance",
                "observed_acceptance_present","observed_acceptance_record","observed_acceptance_status",contract["acceptance_schema"])
            success = result["status"] == contract["success_status"]
            if success:
                require(result["failure"] is None and result["native_failure"] is None
                        and result["component_started"] is True
                        and attempt is not None and acceptance is not None
                        and attempt["status"] == acceptance["status"] == result["status"],
                        "Reported remaining5 success lacks its original receipts")
            else:
                require(result["status"] == contract["failure_status"] and result["failure"] is not None,
                        "A failed remaining5 run cannot be relabelled")
            self.observed_remaining5 = {"host_status":result["status"],"failure":result["failure"],
                "native_failure":result["native_failure"],"component_started":result["component_started"],
                "attempt_status":None if attempt is None else attempt["status"],
                "scoped_acceptance_status":None if acceptance is None else acceptance["status"],
                "new_mathematical_credit_from_parent_read":0,"eligible_accepted340_objects":1,"eligible_accepted352_objects":2}
            self.remaining5_authenticated = True
            receipt = {"schema":"p196-remaining3-current352-primary-authentication-v1",
                "status":"WHOLE352_ALL_PAYLOADS_AND_COMPLETE_ACCEPTED349_SNAPSHOT_AUTHENTICATED",
                **{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
                "current_primary_artifact":p["artifact"],"whole_current_primary_record":self.archive_record,
                "primary_binding_record":self.parent_binding_record,"authenticated_regular_files":len(members),
                "authenticated_payload_files":len(files),"authenticated_uncompressed_bytes":expanded_bytes,
                "materialized_original_records":materialized,"retained_compact_record":compact_record,
                "retained_whole349_record":nested_record,"retained_whole349_original_member":prefix+nested_name,
                "accepted_next18_execution":known["execution"],"accepted_next18_root":known["root_admission_record"],
                "accepted_next18_peer":known["independent_review_record"],
                "complete_original349_snapshot_records":old_selected,
                "original_remaining5_outcome":self.observed_remaining5,
                "all_selected_parent_bytes_preserved":True,"accepted_dependency_native_runs":0,
                "accepted340_restore_inputs":1,"accepted352_restore_inputs":2,"failed_source_objects_installed":0,
                "original352_records":original352_records,"restored_object_records":object_records,
                "restored_object_locations":locations,"accepted352_root":self.spec["accepted352"]["root_admission_record"],
                "accepted352_peer":self.spec["accepted352"]["independent_review_record"],
                "historical_archive_endpoint_requests":0,"nested349_extractions":0,
                "recursive349_extractions":0,"native_acceptance_claimed":False}
            new_json(self.out/"receipts/current352-primary-authentication.json",receipt,self.out)
            return receipt



    def actual_component_binding(self):
        directory = self.workspace / safe_relative(self.spec["component"]["directory"])
        rec, body = file_record(directory / "inactive-binding.json",
                                self.spec["component"]["binding_template"]["bytes"], True)
        expected_record(rec, projected(self.spec["component"]["binding_template"]), "frozen component template")
        binding = json.loads(body)
        require(binding["state"] == "INACTIVE_SOURCE_ONLY_THREE_REMAINING_CURRENT_CARRIER_AND_EXECUTION_UNBOUND"
                and binding["parent"] == self.scope["admitted_parent"],
                "Wrong exact inactive component")
        for name in ("source_commit", "base_commit", "run_id", "job_id", "attempt", "workflow_name",
                     "job_name", "root_input_review", "input_root", "runtime_root",
                     "whole_current_carrier_custody", "whole_compact_carrier_custody"):
            require(binding[name] is None, "Inactive component contains guessed current authority")
        accepted340_module = self.scope["accepted340"]["module"]
        require(accepted340_module in self.current_restore_locations
                and len(self.current_restore_locations) == len(self.current_restore_records) == 3,
                "The three exact physical accepted inputs are not authenticated")
        accepted340_location = self.current_restore_locations[accepted340_module]
        accepted340_record = self.current_restore_records[accepted340_module]
        require(binding["supplier_mode"] == "RESTORE_ACCEPTED25_MERGE_EXISTING3_RESTORE340_RESTORE352_BUILD_THREE_NEW"
                and self.remaining5_authenticated is True
                and accepted340_location is not None and accepted340_record is not None,
                "Accepted340 needs the complete authenticated current carrier first")
        accepted = dict(binding["accepted340_object"])
        require(accepted["state"] == "UNBOUND_NO_CURRENT_CARRIER_MEMBER_OBSERVED"
                and all(accepted[k] is None for k in ("current_source_commit", "root_directory",
                    "relative_path", "carrier_artifact_id", "carrier_custody_review")),
                "Inactive accepted340 binding contains guessed current authority")
        expected_record(accepted340_record, projected(self.scope["accepted340"]["object"]),
                        "authenticated current accepted340 object")
        accepted.update(state="ROOT_BOUND_AUTHENTICATED_CURRENT_CARRIER_MEMBER",
                        current_source_commit=self.source["source_commit"],
                        root_directory=accepted340_location["root_directory"],
                        relative_path=accepted340_location["relative_path"],
                        carrier_artifact_id=self.spec["parent"]["artifact"]["id"],
                        carrier_custody_review=self.spec["parent"]["root_custody_review"])
        accepted352 = dict(binding["accepted352_objects"])
        selected352 = self.scope["accepted352"]["objects"]
        require(accepted352["state"] == "UNBOUND_NO_CURRENT_CARRIER_MEMBERS_OBSERVED"
                and all(accepted352[k] is None for k in ("current_source_commit","root_directory",
                    "carrier_artifact_id","carrier_custody_review"))
                and set(accepted352["relative_paths"]) == set(selected352)
                and all(v is None for v in accepted352["relative_paths"].values()),
                "Inactive accepted352 binding contains guessed current authority")
        relative_paths = {}
        for module,record in selected352.items():
            require(module in self.current_restore_locations and module != accepted340_module,
                    "A selected352 object is absent or collides with340")
            expected_record(self.current_restore_records[module],projected(record),
                            "authenticated current accepted352 object")
            location = self.current_restore_locations[module]
            require(location["root_directory"] == accepted340_location["root_directory"],
                    "Accepted current inputs do not share the authenticated snapshot")
            relative_paths[module] = location["relative_path"]
        accepted352.update(state="ROOT_BOUND_AUTHENTICATED_CURRENT_CARRIER_MEMBERS",
            current_source_commit=self.source["source_commit"],
            root_directory=accepted340_location["root_directory"],relative_paths=relative_paths,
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
            state="ROOT_BOUND_COMPACT25_EXISTING_SUPPLIERS_ACCEPTED352_FOR_THREE_FRESH",
            source_commit=self.source["source_commit"], base_commit=self.source["base_commit"],
            run_id=self.source["run_id"], job_id=self.job_id, attempt=1,
            workflow_name=self.spec["workflow"]["name"], job_name=self.spec["workflow"]["job_key"],
            root_input_review=self.source["root_host_review"], compact_parent=compact,
            accepted340_object=accepted, accepted352_objects=accepted352,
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
            gate = self.component.OriginalRemainingThree(self.scope, self.scope_raw, binding, bound_raw, prepared)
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
            self.status = "RUNNING_ONLY_THREE_REMAINING_COMPILE_REPLAY_AUDIT_GROUPS"
            failure = None
            try:
                gate.run()
            except BaseException as error:
                failure = failure_record(error)
            finally:
                try:
                    gate.close_receipt(failure)
                    self.component_closed = True
                except BaseException as error:
                    if failure is None:
                        failure = failure_record(error)
            self.native_failure = failure
            require(failure is None and not gate.export_errors,
                    "Remaining3 gate failed; exact original stage streams remain retained")
            self.status = gate.status
        except BaseException as error:
            if self.gate is None and self.prepared is not None:
                new_json(self.out / "receipts/component-preparation-failure.json", {
                    "schema": "p196-original18-remaining3-retained352-preparation-failure-v1",
                    "status": "FAILED_BEFORE_NATIVE", "failure": failure_record(error),
                    "provider_requests_by_component": 0, "native_processes": 0,
                    "whole_compact_remains_at": str(self.prepared.archive)}, self.out)
            raise

    def run(self):
        require_future_parent_ready(self.spec)
        token = os.environ.get("GH_TOKEN","")
        require(token, "Current metadata and the sole current352 primary need the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_current352_primary(path)
        self.execute_component()



    def close(self, failure):
        new_json(self.out/"receipts/host-result.json", {
            "schema":"p196-original18-remaining3-retained352-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_FULL_THREE_MODULE_ACCEPTANCE",
            **{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":self.counts,"whole_current352_record":self.archive_record,
            "retained_compact320_record":self.compact_record,"retained_whole349_record":self.nested_record,
            "whole349_duplicate_extractions":0,
            "current352_complete_byte_authority_validated":self.remaining5_authenticated,
            "original_current352_outcome":self.observed_remaining5,
            "accepted352_root":self.spec["accepted352"]["root_admission_record"],
            "accepted352_peer":self.spec["accepted352"]["independent_review_record"],
            "authenticated_original352_records":self.original352_records,
            "authenticated_restored_object_records":self.current_restore_records,
            "authenticated_restored_object_locations":self.current_restore_locations,
            "failed_source_objects_installed":0,"A0_objects_installed":0,"next18_objects_installed":0,
            "accepted_dependency_native_runs":0,
            "compact_input_byte_authority_validated":self.parent_validated,
            "native_scope":self.spec["component"]["unchanged_scope"],
            "native_prior_debits":self.spec["component"]["native_prior_debits"],
            "canonical_ledger_written":False,"provider_requests_by_component":0,
            "historical_archive_endpoint_requests":0,"optional_companion_selected":False,
            "elapsed_seconds":time.monotonic()-self.started},self.out)


def export_original_component_bindings(spec, out):
    """Export only two present original host bindings, separately from all native raw frames."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-remaining3-host-original-component-bindings-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json",
                                   "receipts/materialized-component-binding.json"]
            and cfg["receipt"] == "receipts/component-bindings-export.json"
            and cfg["prefix"] == "REMAINING3_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 8700000000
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
    """Retain whole352, every selected original, local compact320 and all new remaining3 originals."""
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
            require(observed["schema"] == "p196-original18-remaining3-retained352-request-event-v1"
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
    # Rename each owned tree once; any failed rename leaves its original upload path intact.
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
        "schema":"p196-original18-remaining3-retained352-complete-custody-v1",
        "status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts":counts,"request_counts_known":counts is not None,
        "current352_parent_artifact":art,
        "whole_current352_member":spec["paths"]["archive"] if verified else None,
        "whole_current352_verified":verified,
        "retained_compact320_member":spec["paths"]["compact_archive"] if compact_verified else None,
        "retained_compact320_record":compact_record,"retained_compact320_verified":compact_verified,
        "historical_compact320_artifact":spec["compact_parent"]["artifact"],
        "accepted_next18_carrier":spec["accepted_next18"]["carrier"],
        "accepted_next18_nested_original_member":spec["derived_archive"]["original_member"],
        "whole349_duplicate_extractions":0,
        "observed_current352_validation":files.get("receipts/current352-primary-authentication.json"),
        "accepted352_root":spec["accepted352"]["root_admission_record"],
        "accepted352_peer":spec["accepted352"]["independent_review_record"],
        "original352_whole_batch_outcome":"FAILURE",
        "scoped352_accepted_modules":2,"accepted340_restoration_modules":1,
        "observed_original_component_bindings_export":files.get(spec["host_binding_export"]["receipt"]),
        "failed_source_objects_installed":0,"A0_objects_installed":0,"next18_objects_installed":0,
        "accepted_dependency_native_runs":0,
        "historical_archive_endpoint_requests":0,"recursive349_extractions":0,
        "relocated_once":relocation,"fallback_upload_paths":fallback,"files":files,"copied_files":len(files),
        "unverified_diagnostic_files":unverified,"custody_errors":errors,
        "collector_provider_requests":0,"collector_native_processes":0,
        "native_acceptance_claimed_by_collector":False,
        "observed_parent_validation":files.get("child/evidence/accepted31-prefix352-validation.json"),
        "observed_remaining3_acceptance":files.get("child/evidence/original18-remaining3-acceptance.json"),
        "observed_attempt":files.get("child/evidence/attempt-result.json"),
        "selected_scope":spec["component"]["unchanged_scope"],
        "expanded_runtime_upload_required":False,"optional_companion_selected":False,
        "exact_runtime_zip_retained":files.get("input/runtime-cache/exact-r95.zip")}
    rec = new_json(binding_path,result,out)
    print("REMAINING3_CURRENT352_CUSTODY "+json.dumps({
        "status":result["status"],"binding_record":rec,"files":len(files),
        "unverified_files":len(unverified),"custody_errors":len(errors),
        "whole_current352_verified":verified,"retained_compact320_verified":compact_verified,
        "request_counts":counts,"fallback_upload_paths":fallback,"native_acceptance":False},
        sort_keys=True,separators=(",",":")),flush=True)
    require(not errors and not unverified,"Partial current custody; all available files remain uploaded")



def main():
    spec, raw = load_spec()
    args = sys.argv[1:]
    require(args in (["preflight"], ["run"], ["collect"]), "Use preflight, run, or collect")
    if args == ["collect"]:
        collect(spec)
        return 0
    workspace, tmp, source, component, scope, scope_raw = source_preflight(spec, raw)
    if args == ["preflight"]:
        print("REMAINING3_CURRENT352_SOURCE " + json.dumps({
            "status": source["status"], "source_commit": source["source_commit"],
            "selected_files": len(source["source_records"]), "provider_requests": 0,
            "new_modules": 3, "full_endpoints": 5, "explicit_arguments": 60}, sort_keys=True), flush=True)
        return 0
    host = RemainingThreeHost(spec, raw, workspace, tmp, source, component, scope, scope_raw)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("REMAINING3_CURRENT352_HOST_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
    require(failure is None, "Current remaining3 host failed; whole current parent and raw evidence remain retained")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
