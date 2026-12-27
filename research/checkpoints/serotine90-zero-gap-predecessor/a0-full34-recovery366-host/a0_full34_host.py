#!/usr/bin/env python3
"""One failed366 primary; virtual audit362/356/352, one protected temporary349 file and unchanged full34."""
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
SPEC_GIT = "d14f6b9ce07ea7ba746e2f19c42df4a81faea2a9"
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


h = verified_module(HERE / "helpers/custody_transport.py", TRANSPORT, "full34_recovery366_transport")
require, identity, projected = h.require, h.identity, h.projected
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json, read_json = h.file_record, h.new_bytes, h.new_json, h.read_json
expected_record, failure_record = h.expected_record, h.failure_record


def load_spec():
    spec, raw, rec = read_json(HERE / "host-spec.json", 1024 * 1024)
    require(rec["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-a0-full34-recovery366-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm", "Wrong exact full34 host specification")
    require(spec["component"]["controller"]["computed_git_blob"] == "ca84f90bdde5de381222acac8453315bcfb59194"
            and spec["component"]["spec"]["computed_git_blob"] == "59c84b3332703973dd03c252a837763a04d724b5"
            and spec["component"]["binding_template"]["computed_git_blob"] == "b6f83064ce2be3a83d30e62a45926e4b3bd17ad2"
            and spec["component"]["parent_helper"]["computed_git_blob"] == "23dae717b3a191fb3300581373dd86eb1bbe8087",
            "The literal full34 component changed")
    require(spec["counts"] == {"base_objects":25,"base_context_files":60,"additional_accepted_objects":2,
            "parent_objects":27,"parent_context_files":66,"new_source_compiles":2,"new_object_replays":2,
            "new_full_audits":2,"new_full_endpoints":2,"explicit_arguments":34,"native_stages":6,
            "initial_context_files":70,"final_objects":29,"final_context_files":72,
            "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
            "remaining3_objects_installed":0,"retained352_objects_installed":0,"audit_objects_installed":0,
            "infrastructure_compiles":0,"canonical_ledger_entries_added":0,
            "current_job_metadata_requests":1,"current_primary_archive_endpoint_requests":1,
            "current_primary_storage_transfers":1,"historical_archive_requests":0},
            "Wrong full34 counts or accepted-rerun policy")
    require(spec["component"]["independent_index"] == "84c86715fef84742af8391fb6b5d9bbdadadab63"
            and spec["component"]["independent_review"] == "b8eedf5ad06d7662fc1733d0bd2ec31d003c7451"
            and spec["component"]["independent_checks"] == 648,
            "The completed source-only component peer must stay bound")
    require(len(spec["source_files"]) == 24 and spec["native_component_unchanged"] is True
            and spec["component"]["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and spec["component"]["native_prior_debits"]["wall_seconds"] == 0
            and spec["component"]["native_prior_debits"]["cpu_seconds"] == 0
            and spec["native_limits"]["overall_wall_seconds"] == 1800
            and spec["native_limits"]["overall_cpu_seconds"] == 1800,
            "Wrong literal source closure or finite native limits")
    require(spec["accepted_next18"]["status"] == "ROOT_AND_INDEPENDENT_ADMITTED_A0_NEXT18"
            and spec["accepted_next18"]["carrier"]["artifact_id"] == 17964920078
            and spec["accepted_next18"]["carrier"]["archive_record"] == {
                "bytes":2178043270,"sha256":"dfcafa010b1ac0360c66a40672ee4ccd6bef080c98ec27c9e0ba0d232ca66b48"}
            and spec["accepted_next18_input"]["files"] == 38
            and spec["compact_parent"]["artifact"]["id"] == 17951617177
            and spec["compact_parent"]["selection_record"] is None,
            "Actual349 or the local compact320 authority differs")
    require(spec["retained_audit"]["output_prefix"] == "p196-original18-oldest-audit-retained356-evidence/"
            and spec["retained_audit"]["nested_current356_member"] == "original/current356-primary.zip"
            and spec["retained_audit"]["runtime_cache_member"] == "retained/exact-r95.zip"
            and spec["retained356"]["output_prefix"] == "p196-original18-remaining3-retained352-evidence/"
            and spec["retained356"]["nested_current352_member"] == "original/current352-primary.zip"
            and spec["retained356"]["artifact"] == {"id":17969286790,"bytes":5356322182,
                "sha256":"d704058478c6534de4b121e0158fc533d6218eedd1dffeee92026ed98ccca7ce"}
            and spec["retained356"]["primary_binding_record"] == {"bytes":608115,
                "computed_git_blob":"62c0a08065e348f6f08c83a80b6031b38cd1e036",
                "sha256":"cd2c740e55caa14d69900a32fa60851ab718a44360307b3103c3ad98c47bed20"}
            and spec["retained352"]["artifact"] == {"id":17966102054,"bytes":3706539217,
                "sha256":"354053b8e49b4b8b0a4541ec4990539ef57cc70c04b9ad2f16ff72860107fe6c"}
            and spec["retained352"]["primary_binding_record"] == {"bytes":410672,
                "computed_git_blob":"ee341afe2511e92c8abcb82f26f2a23bd08e360f",
                "sha256":"2d442ef7d649e890b10db52ea6605fc430e0da19e38a6dd715202c021ca5158b"}
            and spec["retained352_input"]["virtual_zip_view_only"] is True
            and spec["retained352_input"]["materialized_whole_archive_copies"] == 0
            and spec["producer_reference"]["host"]["computed_git_blob"] == "0308853b93a74551021aabdc33bf173dd85cb0d0"
            and spec["producer_reference"]["spec"]["computed_git_blob"] == "a9e8247264858468b771513e954f2660f15f9950"
            and spec["retained356_producer_reference"]["host"]["computed_git_blob"] == "10d55ad4a6961cbcbe0646502c0c8a0d7ad85ef7"
            and spec["retained356_producer_reference"]["spec"]["computed_git_blob"] == "e0c10ee8dc97df1f5ebffbbf8b98369a697d6cba"
            and all(number in spec["forbidden_artifact_ids"] for number in
                    (17971991313,17969286790,17966102054,17964920078,17951617177)),
            "Only new366 may be acquired; audit362 and every older ZIP stay local")
    require(spec["limits"]["parent_max_archive_bytes"] == spec["limits"]["parent_expanded_bytes"] == 12884901888
            and spec["limits"]["nested_audit_expanded_bytes"] == 12884901888
            and spec["limits"]["nested356_expanded_bytes"] == 10737418240
            and spec["limits"]["nested352_expanded_bytes"] == spec["limits"]["nested349_expanded_bytes"] == 5368709120,
            "Explicit finite custody caps differ")
    return spec, raw



def complete_record(record, label):
    require(type(record) is dict and set(record) == {"bytes", "sha256", "computed_git_blob"}
            and type(record["bytes"]) is int and record["bytes"] >= 0
            and type(record["sha256"]) is str and re.fullmatch("[0-9a-f]{64}", record["sha256"])
            and type(record["computed_git_blob"]) is str
            and re.fullmatch("[0-9a-f]{40}", record["computed_git_blob"]),
            "Unbound or incomplete byte record: " + label)
    return record


def byte_record(value,label):
    require(type(value) is dict,"Wrong fingerprint "+label)
    sizes=[value[k] for k in ("bytes","size") if k in value]
    hashes=[value[k] for k in ("computed_git_blob","git_blob") if k in value]
    require(sizes and all(type(x) is int and x >= 0 and x == sizes[0] for x in sizes)
            and hashes and all(x == hashes[0] for x in hashes),"Conflicting fingerprint "+label)
    return complete_record({"bytes":sizes[0],"computed_git_blob":hashes[0],"sha256":value.get("sha256")},label)


def require_retained_audit_ready(spec):
    """Historical362 is bound for local-only verification; its endpoint is closed."""
    require(spec["skeleton"]["adapter_logic_complete"] is True
            and spec["skeleton"]["actual_parent_authority_bound"] is True,
            "Retained audit custody is not observed and bound")
    p = spec["retained_audit"]
    for name in ("source_commit","base_commit","root_custody_review"):
        require(type(p[name]) is str and re.fullmatch("[0-9a-f]{40}",p[name]),
                "Unbound retained audit " + name)
    for name in ("run_id","job_id","regular_files","primary_payload_files"):
        require(type(p[name]) is int and p[name] > 0, "Unbound future audit " + name)
    require(type(p["attempt"]) is int and p["attempt"] == 1
            and p["regular_files"] == p["primary_payload_files"] + 1
            and p["regular_files"] <= spec["limits"]["parent_zip_entries"],
            "Wrong bound retained audit inventory")
    art = p["artifact"]
    require(type(art) is dict and set(art) == {"id","bytes","sha256"}
            and type(art["id"]) is int and art["id"] > 0
            and art["id"] in spec["forbidden_artifact_ids"]
            and type(art["bytes"]) is int and 0 < art["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and type(art["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",art["sha256"]),
            "Retained audit authority must remain local and endpoint-forbidden")
    for name in ("primary_binding_record","root_custody_review_record"):
        complete_record(p[name],name)
        require(0 < p[name]["bytes"] <= spec["limits"]["small_json_bytes"], "Oversized original authority")
    require(p["root_custody_review_record"]["computed_git_blob"] == p["root_custody_review"]
            and p["archive_role"] == "FUTURE_AUDIT_PRIMARY_WITH_VIRTUAL356_AND352_AND_EXACT349"
            and p["inventory_identity_mode"] == "EXACT_WHOLE_PRIMARY_AND_COMPLETE_BOUND_PAYLOAD_TABLE",
            "Retained authority is not a complete primary-custody decision")
    success = p["observed_host_status"] == spec["parent_native_contract"]["success_status"]
    require(success or p["observed_host_status"] == spec["parent_native_contract"]["failure_status"],
            "The retained original audit outcome is not observed")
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
            "Reported audit success requires its genuine complete original receipts")



def require_future_parent_ready(spec):
    """Only the unused failed366 primary is current; all older carriers remain local."""
    p, lim = spec["parent"], spec["limits"]
    require(spec["skeleton"]["adapter_logic_complete"] is True
            and spec["skeleton"]["actual_parent_authority_bound"] is True,
            "Current failed366 custody is not fully bound")
    for name in ("source_commit","base_commit","root_custody_review"):
        require(type(p[name]) is str and re.fullmatch("[0-9a-f]{40}",p[name]),
                "Unbound current366 "+name)
    require(p["source_commit"] == "704aed58f7515882ed5e4aaf40f57780d2729947"
            and p["base_commit"] == "ffe10c631ec287a70afdfac223895ebdcddbdc49"
            and p["run_id"] == 52101848951 and p["job_id"] == 161104443219
            and p["attempt"] == 1 and p["terminal_outcome"] == "FAILURE"
            and p["primary_payload_files"] == 1871 and p["regular_files"] == 1872,
            "Wrong observed failed366 execution or complete inventory")
    require(p["artifact"] == {"id":17972463584,"bytes":7259174803,
                "sha256":"2b5d3627f46e00ea2fde12d23f0e6026379c47013fecefb399ccee87bf3da4f9"}
            and p["artifact"]["id"] not in spec["forbidden_artifact_ids"]
            and p["artifact"]["bytes"] <= lim["parent_max_archive_bytes"]
            and p["archive_role"] == "CURRENT_FAILED366_PRIMARY_WITH_VIRTUAL362_356_352_AND_ONE_TEMP349",
            "Only the exact unused current366 archive may be requested")
    for name in ("primary_binding_record","root_custody_review_record","independent_custody_review_record","binding_export_record"):
        complete_record(p[name],name)
        require(0 < p[name]["bytes"] <= lim["small_json_bytes"],"Unbounded original authority")
    require(p["primary_binding_record"] == {"bytes":745791,
                "computed_git_blob":"5a480c9bbf5cb46e0a8eb85bc11ec7c8a6a20ada",
                "sha256":"c31e87a03f642f81419ac9a643e62e7bba1e19b3e491310cdbfc79e6f60be915"}
            and p["root_custody_review_record"]["computed_git_blob"] == p["root_custody_review"]
            and p["observed_host_status"] == "FAILED_NO_FULL34_ACCEPTANCE"
            and p["observed_failure"]["type"] == "FileNotFoundError"
            and p["observed_component_started"] is False and p["observed_component_closed"] is False
            and p["observed_native_failure"] is None and p["observed_accepted349_input"] is None
            and p["observed_native_raw_members"] == p["observed_binding_originals"] == 0
            and p["native_wall_debit"] == p["native_cpu_debit"] == 0,
            "Observed pre-native failure may not create native acceptance or debit")
    require(p["output_prefix"] == "p196-a0-full34-post-audit-evidence/"
            and p["nested_audit_member"] == "original/current-audit-primary.zip"
            and p["historical_snapshot_prefix"] == "parentAudit/"
            and spec["retained_audit"]["artifact"]["id"] == 17971991313
            and 17971991313 in spec["forbidden_artifact_ids"],
            "Current366 and closed retained362 must stay distinct")
    require(p["independent_custody_review"] == "c26c8a7b0c3a38c997ef1442ec44315494145a03"
            and p["independent_custody_review_record"]["computed_git_blob"] == p["independent_custody_review"],
            "The completed independent366 custody review is required")
    require_retained_audit_ready(spec)


def validate_authority_source_paths(spec):
    """Both accepted349 authority reads must close over the exact preflight source map."""
    rows = {row["path"]:row for row in spec["source_files"]}
    require(len(rows) == len(spec["source_files"]),"Duplicate selected source paths")
    directory = spec["workflow"]["packet_directory"]
    for field, identity_field, filename in (
            ("root_review_file","root_admission_record","root.original.json"),
            ("peer_review_file","independent_review_record","peer.original.json")):
        path = spec["accepted_next18_input"][field]
        require(path == directory+"/accepted349/"+filename and path in rows,
                "Accepted349 authority path is outside the exact source closure")
        safe_relative(path)
        expected_record(projected(rows[path]),projected(spec["accepted_next18"][identity_field]),
                        "pre-intake accepted349 authority "+field)
    for role in ("retained_audit","parent"):
        authority = spec[role]
        path = authority["root_custody_review_file"]
        require(path in rows, "Custody authority path is outside the exact source map")
        safe_relative(path)
        expected_record(projected(rows[path]),authority["root_custody_review_record"],role+" authority alias")
    peer_path = spec["parent"]["independent_custody_review_file"]
    require(peer_path == directory+"/accepted366/peer-custody.original.json" and peer_path in rows,
            "Independent366 authority is outside the exact source closure")
    expected_record(projected(rows[peer_path]),spec["parent"]["independent_custody_review_record"],
                    "independent366 authority alias")
    component = spec["component"]
    for relative,key in (("a0_full34.py","controller"),("scope.json","spec"),
                         ("run-binding.inactive.json","binding_template"),
                         ("helpers/accepted_next18_parent.py","parent_helper")):
        path = component["directory"]+"/"+relative
        require(path in rows,"Literal component authority is outside selected source map")
        expected_record(projected(rows[path]),projected(component[key]),"component alias "+key)
    transport = directory+"/helpers/custody_transport.py"
    require(spec["transport"]["path"] == transport and transport in rows,
            "Current helper alias is outside selected source map")
    expected_record(projected(rows[transport]),projected(spec["transport"]),"current transport alias")
    workflow = spec["workflow"]
    require(workflow["controller_path"] == directory+"/a0_full34_host.py"
            and workflow["spec_path"] == directory+"/host-spec.json"
            and workflow["inactive_path"] == directory+"/workflow.inactive.yml"
            and workflow["activation_path"] == directory+"/run-activation.json"
            and workflow["companion_path"] == directory+"/compact_companion.py",
            "Own runtime path aliases differ from the exact packet")


def validate_full34_input_contract(spec, scope):
    selected = spec["strict_input_selection"]
    modules = sorted(name[:-6].replace("/",".") for name in scope["parent_context"] if name.endswith(".olean"))
    require(modules == selected["base_modules"] and len(modules) == 25
            and sorted(scope["parent_context"]) == selected["base_context_paths"]
            and len(scope["parent_context"]) == 60, "Strict base25 context differs")
    require(scope["accepted_next18_requirement"]["bound_parent"] == spec["accepted_next18"]
            and scope["counts"]["additional_accepted_objects"] == 2
            and scope["counts"]["retained_parent_objects"] == 27
            and scope["counts"]["retained_parent_context_files"] == 66
            and scope["counts"]["initial_context_files"] == 70
            and scope["counts"]["final_context_objects"] == 29
            and scope["counts"]["final_context_files"] == 72
            and scope["native_group_caps"] == spec["component"]["native_group_caps"]
            and scope["native_prior_debits"] == spec["component"]["native_prior_debits"],
            "Full34 restoration or finite native policy differs")
    require(scope["work_directory"] == spec["paths"]["child_work_directory"]
            and scope["paths"]["input_directory"] == spec["paths"]["materialized_input_directory"]
            and scope["paths"]["runtime_directory"] == spec["paths"]["runtime_directory"]
            and scope["accepted_next18_requirement"]["evidence_root_directory"]
                == spec["paths"]["accepted_next18_input_directory"],
            "Component-owned physical roots differ")
    require(selected["audit_objects_installed"] == selected["remaining3_objects_installed"] == selected["retained352_objects_installed"]
            == selected["failed_source_objects_installed"] == 0
            and [r["module"] for r in scope["targets"]] == [
                "P196.Direct196Overflow.AZeroMinimumWidthResidue",
                "P196.Direct196Overflow.AZeroMinimumWidthPalindromic"],
            "Only the two full17 consumers enter the new native queue")



def validate_failed366_authorities(spec, workspace):
    """Pin both complete reviews and their common original failure/custody facts before intake."""
    p, ref = spec["parent"], spec["failed366_producer_reference"]
    root, _, root_record = read_json(workspace/safe_relative(p["root_custody_review_file"]),
                                    spec["limits"]["small_json_bytes"])
    peer, _, peer_record = read_json(workspace/safe_relative(p["independent_custody_review_file"]),
                                    spec["limits"]["small_json_bytes"])
    expected_record(root_record,p["root_custody_review_record"],"complete Root366 authority")
    expected_record(peer_record,p["independent_custody_review_record"],"complete independent366 authority")
    execution = {k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt",
                 "workflow_name","job_name","runner_temp","os_defpath","terminal_outcome")}
    require(root["schema"] == "p196-root179-actual366-pre-native-failure-custody-review-v1"
            and root["status"] == "VERIFIED_PRE_NATIVE_PATH_FAILURE_COMPLETE_CUSTODY_ZERO_PROOF_CREDIT"
            and root["check_count"] == 85 and root["execution"] == execution
            and peer["schema"] == "p196-original366-independent-diagnostic-review-publication-v1"
            and peer["status"] == "PASS_INDEPENDENT_PRE_NATIVE_FAILURE_AND_REPORTED_COMPLETE_CUSTODY_NO_PROOF_CREDIT"
            and peer["check_count"] == 572 and peer["execution"] == execution,
            "Root and independent366 failure authority disagree")
    custody, conclusion = peer["custody"], peer["conclusion"]
    artifact = root["output_primary"]
    require(custody["output_primary"] == artifact
            and artifact["id"] == p["artifact"]["id"] and artifact["size_in_bytes"] == p["artifact"]["bytes"]
            and artifact["digest"] == "sha256:"+p["artifact"]["sha256"]
            and artifact["workflow_run"]["id"] == p["run_id"]
            and artifact["workflow_run"]["head_sha"] == p["source_commit"]
            and root["payload_files"] == custody["payload_files"] == p["primary_payload_files"]
            and root["regular_files"] == custody["regular_files_including_binding"] == p["regular_files"]
            and root["current_output_binding_record"] == custody["primary_binding_record"] == p["primary_binding_record"],
            "Complete current366 artifact/binding authority differs")
    require(root["host_failure"]["value"] == p["observed_failure"]
            and root["binding_export_metadata"]["value"]["report"] == p["binding_export_report"]
            and root["custody_marker"]["value"]["status"] == custody["producer_reported_status"] == "COMPLETE_OUTPUT_INVENTORY"
            and custody["unverified_files"] == custody["custody_errors"] == 0
            and custody["fallback_upload_paths"] == []
            and custody["whole_old362_verified"] is True and custody["retained_compact320_verified"] is True
            and custody["old_parent_request_counts"] == p["expected_original_request_counts"],
            "Genuine reported failure/custody facts disagree")
    require(all(root[k] == 0 for k in ("native_stages","source_compiles","replays","full_audits",
                                      "compiler_observations","native_wall_debit","native_cpu_debit"))
            and all(conclusion[k] == 0 for k in ("current_native_stages","source_compiles","same_object_replays",
                "full_audits","compiler_observations","added_native_wall_debit","added_native_cpu_debit","new_mathematical_endpoints"))
            and root["native_acceptance"] is False and conclusion["native_acceptance"] is False
            and conclusion["second_lookup_reached"] is False
            and conclusion["first_failed_spec_field"] == "$.accepted_next18_input.root_review_file"
            and conclusion["second_stale_field"] == "$.accepted_next18_input.peer_review_file",
            "Pre-native failure may not create proof credit or native debit")
    expected_record(projected(root["original_log"]),projected(ref["original_log"]),"Root original366 LOG")
    expected_record(projected(peer["exact_originals"]["log"]),projected(ref["original_log"]),"peer original366 LOG")
    for key in ("host","spec","selector","workflow"):
        expected_record(projected(peer["source_identity"][key]),projected(ref[key]),"original reviewed producer "+key)


def source_preflight(spec, raw):
    require_future_parent_ready(spec)
    validate_authority_source_paths(spec)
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
            and activation["schema"] == "p196-a0-full34-recovery366-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE_FAILED366_PRIMARY_FOR_FULL34",
            "Inactive current host activation")
    for field in ("base_commit", "root_host_review", "fresh_carrier_clearance"):
        require(type(activation[field]) is str and re.fullmatch("[0-9a-f]{40}", activation[field]),
                "Current base, source review, or sole carrier clearance is not bound")
    expected = {"repository": spec["repository"], "branch": spec["branch"], "workflow_name": w["name"],
                "job_key": w["job_key"], "job_name": w["job_name"], "workflow_path": w["active_path"],
                "spec_git_blob": SPEC_GIT, "parent_artifact_id": spec["parent"]["artifact"]["id"]}
    require(all(activation[k] == value for k, value in expected.items()), "Wrong activation selection")
    own, own_raw = file_record(HERE / "a0_full34_host.py", 256 * 1024, True)
    require(own["computed_git_blob"] == activation["controller_git_blob"], "Wrong host controller")
    ast.parse(own_raw.decode("utf-8"), filename="a0_full34_host.py")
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
    for role in ("retained_audit","parent"):
        authority = spec[role]
        expected_record(records[authority["root_custody_review_file"]],
                        authority["root_custody_review_record"],role+" complete selected authority")
    validate_failed366_authorities(spec, workspace)
    require(len(records) == 28, "The complete current source and three custody-authority closure differs")
    for path, rec in records.items():
        require(identity(h.git(workspace, ["show", activation["base_commit"] + ":" + path])) == rec,
                "Reviewed source changed after the clean base")
    directory = workspace / safe_relative(spec["component"]["directory"])
    component = verified_module(directory / "a0_full34.py", spec["component"]["controller"],
                                "compact25_full34_component")
    component_spec, component_raw = component.load_spec()
    expected_record(identity(component_raw), spec["component"]["spec"], "unchanged component spec")
    require(component_spec["limits"] == spec["native_limits"]
            and component_spec["preparation_limits"] == spec["preparation_limits"]
            and component_spec["counts"]["native_stages"] == 6
            and component_spec["counts"]["explicit_arguments"] == 34,
            "Frozen full34 scope or finite limits changed")
    validate_full34_input_contract(spec, component_spec)
    source.update(base_commit=activation["base_commit"], root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"])
    source.update(schema="p196-a0-full34-recovery366-source-gate-v1", status="EXACT_SOURCE_GATE_PASSED",
                  source_records=records, changed_paths=changed, activation_record=arec,
                  provider_requests_before_source_gate=0)
    return workspace, tmp, source, component, component_spec, component_raw


class Full34Host(h.RemainingFourHost):
    """Five reviewed request methods and three bounded local ZIP methods are inherited."""
    def __init__(self, spec, raw, workspace, tmp, source, component, scope, scope_raw):
        self.spec, self.raw, self.workspace, self.tmp, self.source = spec, raw, workspace, tmp, source
        self.component, self.scope, self.scope_raw, self.g = component, scope, scope_raw, component.g
        self.started, self.event_number, self.job_id = time.monotonic(), 0, None
        self.counts = {"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,"parent_storage_transfers":0}
        self.archive_record, self.prepared, self.gate = None, None, None
        self.parent_validated, self.component_started, self.component_closed = False, False, False
        self.remaining3_authenticated = self.audit_authenticated = self.current366_authenticated = False
        self.audit_archive_record = self.audit_binding_record = None
        self.observed_failed366 = None
        self.compact_record = self.nested_record = self.parent_binding_record = None
        self.retained352_record = self.retained352_binding_record = self.nested_route_receipt = None
        self.parent_member_records, self.observed_remaining3 = {}, None
        self.audit_member_records, self.observed_audit = {}, None
        self.retained356_record = self.retained356_binding_record = None
        self.derived_retirement, self.accepted_input_record = None, None
        self.status, self.native_failure = "STARTED_NO_NATIVE_ACCEPTANCE", None
        self.out = tmp / spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(), "Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","retained","derived","metadata","receipts","source"):
            (self.out/name).mkdir(mode=0o700)
        for relative in ("materialized_input_directory","runtime_directory","child_work_directory",
                         "accepted_next18_input_directory"):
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
            **self.source, "schema": "p196-a0-full34-recovery366-request-event-v1", "event": self.event_number,
            "state": state, **self.counts, "historical_archive_endpoint_requests": 0, **extra}, self.out)

    def bound_inventory(self, archive, route, maximum_bytes, label):
        """Read the single exact binding and require a complete safe member-table bijection."""
        prefix = route["output_prefix"]
        members = self.zip_members(archive, self.spec["limits"]["parent_zip_entries"], maximum_bytes)
        binding_name = prefix + route["primary_binding_member"]
        require(len(members) == route["regular_files"] == route["primary_payload_files"] + 1
                and binding_name in members, "Wrong exact " + label + " regular inventory")
        binding, raw = self.read_member(archive, members[binding_name], route["primary_binding_record"])
        require(binding["schema"] == route["expected_primary_schema"]
                and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                and binding["source_commit"] == route["source_commit"]
                and str(binding["run_id"]) == str(route["run_id"])
                and str(binding["attempt"]) == str(route["attempt"]) == "1",
                "Wrong literal " + label + " binding identity")
        files = binding["files"]
        require(type(files) is dict and len(files) == binding["copied_files"] == route["primary_payload_files"],
                "Wrong complete " + label + " payload count")
        for name, record in files.items():
            safe_relative(name)
            complete_record(record, label + " " + name)
        require(set(members) == {prefix + name for name in files} | {binding_name},
                label + " archive is not the exact complete bound file set")
        total = len(raw) + sum(record["bytes"] for record in files.values())
        require(total == sum(info.file_size for info in members.values()) and total <= maximum_bytes,
                "Wrong bounded " + label + " expanded bytes")
        for name, record in files.items():
            require(members[prefix + name].file_size == record["bytes"], "Wrong " + label + " member length")
        return members, binding, raw, files, total

    def authenticate_retained352_and349(self, outer, outer_members, outer_files, compact_record, snapshot):
        """Keep352 virtual; derive only the one regular349 file required by the unchanged native helper."""
        p, old, inp = self.spec["retained356"], self.spec["retained352"], self.spec["retained352_input"]
        known, a0inp, lim = self.spec["accepted_next18"], self.spec["accepted_next18_input"], self.spec["limits"]
        member = p["output_prefix"] + p["nested_current352_member"]
        expected352 = outer_files[p["nested_current352_member"]]
        expected_record(expected352, self.retained352_record, "whole retained352 route")
        with outer.open(outer_members[member], "r") as stream352:
            require(stream352.seekable(), "The exact retained352 member is not a seekable local ZIP view")
            self.remaining()
            with zipfile.ZipFile(stream352, "r") as archive352:
                members, binding, raw, files, total = self.bound_inventory(
                    archive352, old, lim["nested352_expanded_bytes"], "retained352")
                expected_record(identity(raw), old["primary_binding_record"], "unchanged original352 binding")
                selected352 = {name:record for name,record in files.items()
                    if name.startswith(tuple(inp["original_materialization_prefixes"]))
                    or name.startswith(inp["original_parent_snapshot_prefix"])}
                nested_snapshot = p["parent_snapshot_prefix"] + old["output_prefix"]
                projected352 = {nested_snapshot+name:record for name,record in selected352.items()}
                projected352[nested_snapshot+old["primary_binding_member"]] = identity(raw)
                require({name for name in outer_files if name.startswith(p["parent_snapshot_prefix"])}
                        == set(projected352), "The whole carried352 snapshot was truncated or expanded")
                for name, record in projected352.items():
                    expected_record(outer_files[name], record, "complete carried352 snapshot " + name)
                expected_record(files[inp["original_compact_member"]], compact_record, "carried compact320 versus352")
                original349_name = inp["nested_next18_member"]
                require(original349_name in files, "Whole original349 is absent from the retained352 ZIP")
                original349_record = files[original349_name]
                require({k:original349_record[k] for k in ("bytes","sha256")} == known["carrier"]["archive_record"],
                        "The exact original349 archive identity changed")
                # Header-offset order avoids arbitrary repeated backward traversals of the nested view.
                for name in sorted(files, key=lambda x:members[old["output_prefix"]+x].header_offset):
                    destination = (self.out/self.spec["paths"]["derived_next18_archive"]
                                   if name == original349_name else None)
                    self.stream_member(archive352, members[old["output_prefix"]+name], files[name], destination)
                selected352_receipt = {old["output_prefix"]+name:record for name,record in selected352.items()}
                selected352_receipt[old["output_prefix"]+old["primary_binding_member"]] = identity(raw)
                self.nested_record = original349_record
                self.retained352_binding_record = identity(raw)
        # No regular352 file was created. Only this one temporary349 path is opened below.
        route349 = {
            "output_prefix":a0inp["original_primary_output_prefix"],
            "primary_binding_member":a0inp["original_primary_binding_member"],
            "regular_files":a0inp["original_primary_regular_files"],
            "primary_payload_files":a0inp["original_primary_payload_files"],
            "primary_binding_record":projected(known["carrier_binding_record"]),
            "expected_primary_schema":known["carrier_binding_schema"],
            **{k:known["execution"][k] for k in ("source_commit","run_id","attempt")}}
        target349 = self.out/self.spec["paths"]["derived_next18_archive"]
        target_record = file_record(target349, self.nested_record["bytes"], tick=self.remaining)
        expected_record(target_record, self.nested_record, "one complete derived349 file")
        with zipfile.ZipFile(target349, "r") as archive349:
            members349, binding349, raw349, files349, total349 = self.bound_inventory(
                archive349, route349, lim["nested349_expanded_bytes"], "retained349")
            selected349 = {name:record for name,record in files349.items()
                if name.startswith(tuple(a0inp["original_materialization_prefixes"]))
                or name.startswith(a0inp["original_parent_snapshot_prefix"])}
            original_snapshot_prefix = inp["original_parent_snapshot_prefix"] + route349["output_prefix"]
            original_snapshot = {original_snapshot_prefix+name:record for name,record in selected349.items()}
            original_snapshot[original_snapshot_prefix+route349["primary_binding_member"]] = identity(raw349)
            require({name for name in files if name.startswith(inp["original_parent_snapshot_prefix"])}
                    == set(original_snapshot), "Original352 did not retain the complete bound349 snapshot")
            for name, record in original_snapshot.items():
                expected_record(files[name], record, "original352 carried349 " + name)
            expected_record(files349[a0inp["original_compact_member"]], compact_record, "compact320 versus genuine349")
            for name in sorted(files349, key=lambda x:members349[route349["output_prefix"]+x].header_offset):
                self.stream_member(archive349, members349[route349["output_prefix"]+name], files349[name])
            for relative, row in known["evidence_members"].items():
                name = a0inp["source_snapshot_prefix"] + row["primary_member"]
                require(name in outer_files, "Missing exact accepted27 original: " + relative)
                expected_record(outer_files[name], projected(row["record"]), "genuine349 input " + relative)
        receipt = {
            "schema":"p196-full34-local352-view-and-single349-derivation-v1",
            "status":"WHOLE352_AND349_ALL_BOUND_MEMBERS_AUTHENTICATED",
            "whole_current_parent_record":self.archive_record,
            "whole352_record":expected352,"original352_binding_record":identity(raw),
            "whole352_regular_files":len(members),"whole352_payload_files":len(files),"whole352_expanded_bytes":total,
            "whole349_record":self.nested_record,"original349_binding_record":identity(raw349),
            "whole349_regular_files":len(members349),"whole349_payload_files":len(files349),"whole349_expanded_bytes":total349,
            "nested_member_route":self.spec["derived_archive"]["original_members"],
            "whole352_materializations":0,"temporary349_regular_files":1,
            "temporary349_required_by_literal_helper":"23dae717b3a191fb3300581373dd86eb1bbe8087",
            "historical_archive_endpoint_requests":0,"recursive_extraction":False,
            "accepted_dependency_native_runs":0,"retirement_after_component_close_required":True}
        self.nested_route_receipt = new_json(self.out/"receipts/nested352-349-authentication.json",receipt,self.out)
        return selected352_receipt, original_snapshot, receipt

    def authenticate_failed366(self, path):
        """Authenticate current366 in full, then only its retained local archive route."""
        require_future_parent_ready(self.spec)
        p, old, ref, lim = self.spec["parent"], self.spec["retained_audit"], self.spec["failed366_producer_reference"], self.spec["limits"]
        expected_counts = {"current_job_metadata_requests":1,"parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
        require(self.counts == expected_counts and self.archive_record["bytes"] == p["artifact"]["bytes"]
                and self.archive_record["sha256"] == p["artifact"]["sha256"],"Whole current366 must authenticate first")
        prefix = p["output_prefix"]
        with zipfile.ZipFile(path,"r") as archive:
            members,binding,binding_raw,files,expanded = self.bound_inventory(archive,p,lim["parent_expanded_bytes"],"current failed366")
            require(binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
                    and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                    and binding["fallback_upload_paths"] == [] and binding["audit_parent_artifact"] == old["artifact"]
                    and binding["whole_audit_verified"] is True and binding["whole_audit_member"] == p["nested_audit_member"]
                    and binding["retained_compact320_verified"] is True and binding["retained_compact320_member"] == p["compact_member"]
                    and binding["historical_compact320_artifact"] == self.spec["compact_parent"]["artifact"]
                    and binding["accepted_next18_carrier"] == self.spec["accepted_next18"]["carrier"]
                    and binding["accepted_next18_nested_original_members"] == ref["original_nested_members"]
                    and binding["selected_scope"] == ref["original_native_scope"]
                    and binding["retained356_carrier"] == self.spec["retained356"]["artifact"]
                    and binding["retained352_carrier"] == self.spec["retained352"]["artifact"]
                    and binding["whole356_materializations"] == binding["whole352_materializations"] == 0
                    and binding["audit_objects_installed_into_full34"] == binding["remaining3_objects_installed_into_full34"] == binding["accepted_dependency_native_runs"] == 0
                    and binding["historical_archive_endpoint_requests"] == binding["recursive349_extractions"] == 0
                    and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0
                    and binding["native_acceptance_claimed_by_collector"] is False and binding["expanded_runtime_upload_required"] is False,
                    "Original failed366 complete custody or no-native boundary differs")
            require(p["nested_audit_member"] in files and p["compact_member"] in files,"Missing whole audit362 or compact320")
            audit_record,compact_record = files[p["nested_audit_member"]],files[p["compact_member"]]
            require({k:audit_record[k] for k in ("bytes","sha256")} == {k:old["artifact"][k] for k in ("bytes","sha256")},
                    "Retained audit362 may not be relabelled as current366")
            require({k:compact_record[k] for k in ("bytes","sha256")} == {k:self.spec["compact_parent"]["artifact"][k] for k in ("bytes","sha256")},
                    "Original failed366 compact320 differs")
            expected_record(projected(binding["retained_compact320_record"]),compact_record,"original compact pointer")
            absent = ["receipts/current-component-binding.json","receipts/materialized-component-binding.json",
                      "receipts/accepted349-input-materialization.json","child/evidence/attempt-result.json",
                      "child/evidence/full34-acceptance.json","child/evidence/full34-parent27-validation.json"]
            require(all(name not in files for name in absent) and not any(name.startswith(("child/","input/")) for name in files)
                    and binding["observed_accepted349_input"] is None and binding["observed_parent_validation"] is None
                    and binding["observed_full34_acceptance"] is None and binding["observed_attempt"] is None
                    and binding["exact_runtime_zip_retained"] is None,"Unexpected current native/runtime evidence")
            for name in sorted(files,key=lambda n:members[prefix+n].header_offset):
                self.stream_member(archive,members[prefix+name],files[name])
            self.parent_binding_record = identity(binding_raw)
            self.audit_archive_record = audit_record
            with archive.open(members[prefix+p["nested_audit_member"]],"r") as audit_stream:
                require(audit_stream.seekable(),"Retained362 requires a seekable local ZIP view")
                with zipfile.ZipFile(audit_stream,"r") as audit_zip:
                    historical = self.authenticate_audit_primary(audit_zip)
            require(self.audit_authenticated and self.remaining3_authenticated and self.nested_record is not None
                    and self.compact_record is not None,"Complete local362/356/352/349 route is required")
            expected_record(self.compact_record,compact_record,"outer366 versus retained compact320")
            historical_records = dict(self.parent_member_records)
            expected_snapshot = {p["historical_snapshot_prefix"]+name:record for name,record in historical_records.items()}
            require({name for name in files if name.startswith(p["historical_snapshot_prefix"])} == set(expected_snapshot),
                    "Original366 complete selected audit/older snapshot differs")
            for name,record in expected_snapshot.items():
                expected_record(files[name],record,"original366 historical snapshot "+name)
            snapshot = self.out/self.spec["paths"]["parent_snapshot"]
            selected = sorted(name for name in files if name.startswith(tuple(p["selection_prefixes"])))
            require(not any(name.startswith(("original/","retained/","input/","child/","accepted27-input/")) for name in selected),
                    "Failed inputs may not become accepted data")
            current_records = {prefix+name:files[name] for name in selected}
            binding_name = prefix+p["primary_binding_member"]
            current_records[binding_name] = identity(binding_raw)
            require(not (set(current_records)&set(historical_records)),"Current and historical snapshot names collide")
            require(sum(r["bytes"] for r in current_records.values())+sum(r["bytes"] for r in historical_records.values())
                    <= lim["materialized_parent_selected_bytes"],"Complete selected snapshots exceed finite cap")
            new_bytes(snapshot/safe_relative(binding_name),binding_raw,snapshot,readonly=True)
            for name in sorted(selected,key=lambda n:members[prefix+n].header_offset):
                self.stream_member(archive,members[prefix+name],files[name],snapshot/safe_relative(prefix+name))
            self.parent_member_records.update(current_records)
            def original_json(name):
                require(name in files and prefix+name in current_records,"Required original366 record missing: "+name)
                value,raw,record = read_json(snapshot/safe_relative(prefix+name),lim["small_json_bytes"])
                expected_record(record,files[name],"complete original366 "+name)
                return value
            source = original_json("receipts/source-preflight.json")
            result = original_json("receipts/host-result.json")
            job = original_json("receipts/current-job-binding.json")
            validated = original_json("receipts/post-audit-primary-authentication.json")
            exported = original_json(p["binding_export_receipt"])
            require(source["schema"] == p["expected_source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and result["schema"] == p["expected_result_schema"] and result["status"] == p["observed_host_status"]
                    and result["failure"] == p["observed_failure"] and result["native_failure"] is None
                    and result["component_started"] is False and result["component_closed"] is False
                    and result["accepted_next18_input_materialization"] is None
                    and result["compact_input_byte_authority_validated"] is False,
                    "Original366 source failure may not acquire native outcome")
            for key in ("source_commit","base_commit","run_id","attempt"):
                require(source[key] == result[key] == p[key],"Original366 execution differs: "+key)
            require(job["source_commit"] == p["source_commit"] and job["run_id"] == p["run_id"]
                    and job["job_id"] == result["job_id"] == p["job_id"] and job["attempt"] == 1
                    and result["request_counts"] == expected_counts
                    and source["root_host_review"] == ref["root_source_review"]["computed_git_blob"]
                    and source["fresh_carrier_clearance"] == ref["clearance"]["computed_git_blob"],
                    "Original366 actual job/review/clearance differs")
            expected_record(projected(source["activation_record"]),projected(ref["activation"]),"original366 activation")
            require(source["source_records"] == ref["source_records"] and len(source["source_records"]) == 26,
                    "All26 original source snapshots must remain literal")
            for relative,record in ref["source_records"].items():
                require("source/"+relative in files,"Missing original366 source snapshot")
                expected_record(files["source/"+relative],projected(record),"original producer source "+relative)
            require(result["audit_complete_byte_authority_validated"] is True
                    and result["native_scope"] == self.spec["component"]["unchanged_scope"]
                    and result["audit_objects_installed_into_full34"] == result["remaining3_objects_installed_into_full34"] == result["accepted_dependency_native_runs"] == 0
                    and result["canonical_ledger_written"] is False
                    and result["provider_requests_by_component"] == result["historical_archive_endpoint_requests"] == 0,
                    "Original366 no-accepted-native boundary differs")
            for actual,expected in (
                    (result["whole_audit_record"],audit_record),(result["retained_compact320_record"],compact_record),
                    (result["derived_next18_record"],self.nested_record),(result["virtual356_record"],self.retained356_record),
                    (result["virtual356_binding_record"],self.retained356_binding_record),
                    (result["virtual352_record"],self.retained352_record),(result["virtual352_binding_record"],self.retained352_binding_record)):
                expected_record(projected(actual),expected,"original366 retained route identity")
            require(validated["schema"] == ref["original_parent_validation_schema"]
                    and validated["status"] == ref["original_parent_validation_status"]
                    and all(validated[k] == old[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                    and validated["current_primary_artifact"] == old["artifact"]
                    and validated["materialized_original_records"] == historical_records
                    and validated["original_audit_outcome"] == self.observed_audit
                    and validated["original_remaining3_outcome"] == self.observed_remaining3
                    and result["original_audit_outcome"] == self.observed_audit
                    and result["original_remaining3_outcome"] == self.observed_remaining3,
                    "Original366 historical validation differs from live nested bytes")
            expected_record(projected(validated["whole_current_primary_record"]),audit_record,"original audit whole identity")
            expected_record(projected(validated["primary_binding_record"]),self.audit_binding_record,"original audit binding identity")
            for field,name in (
                    ("observed_audit_validation","receipts/post-audit-primary-authentication.json"),
                    ("observed_original_component_bindings_export",p["binding_export_receipt"]),
                    ("observed_nested352_349_authentication","receipts/nested352-349-authentication.json"),
                    ("observed_retained356_validation","receipts/retained356-primary-authentication.json"),
                    ("observed_derived_retirement",self.spec["derived_archive"]["provenance_receipt"])):
                require(name in files,"Missing complete original366 custody receipt")
                expected_record(projected(binding[field]),files[name],"original366 receipt pointer "+field)
            expected_record(files[p["binding_export_receipt"]],p["binding_export_record"],"genuine empty binding export")
            require(exported == p["binding_export_report"] and exported["files"] == {}
                    and set(exported["missing_originals"]) == set(self.spec["host_binding_export"]["members"])
                    and exported["raw_original_bytes_read"] == exported["native_raw_members_added"] == exported["native_processes"] == 0,
                    "Absent original component bindings may not be synthesized")
            partial = {name[len("accepted27-input/"):]:record for name,record in files.items() if name.startswith("accepted27-input/")}
            expected_partial = {relative:projected(row["record"]) for relative,row in self.spec["accepted_next18"]["evidence_members"].items()}
            expected_partial["authority/carrier-binding.original.json"] = projected(self.spec["accepted_next18"]["carrier_binding_record"])
            require(len(expected_partial) == 36 and partial == expected_partial,
                    "Original36 partial inputs differ; they remain custody-only")
            self.observed_failed366 = {"status":result["status"],"failure":result["failure"],"component_started":False,
                "component_closed":False,"native_failure":None,"native_stages":0,"native_wall_debit":0,"native_cpu_debit":0,
                "original_bindings_present":0,"accepted349_input_receipt_present":False,
                "partial_input_files_retained_only":36,"new_mathematical_credit":0}
            receipt = {"schema":"p196-full34-current366-primary-authentication-v1",
                "status":"WHOLE_FAILED366_VIRTUAL362_356_352_EXACT_ACCEPTED349_AUTHENTICATED",
                **{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
                "current_primary_artifact":p["artifact"],"whole_current_primary_record":self.archive_record,
                "primary_binding_record":self.parent_binding_record,"authenticated_regular_files":len(members),
                "authenticated_payload_files":len(files),"authenticated_uncompressed_bytes":expanded,
                "materialized_original_records":self.parent_member_records,"retained_audit_artifact":old["artifact"],
                "virtual_audit_record":self.audit_archive_record,"virtual_audit_binding_record":self.audit_binding_record,
                "whole_audit_materializations":0,"retained_compact_record":self.compact_record,
                "derived_next18_record":self.nested_record,"accepted_next18_execution":self.spec["accepted_next18"]["execution"],
                "accepted_next18_root":self.spec["accepted_next18"]["root_admission_record"],
                "accepted_next18_peer":self.spec["accepted_next18"]["independent_review_record"],
                "original_failed366_outcome":self.observed_failed366,"original_audit_outcome":self.observed_audit,
                "original_remaining3_outcome":self.observed_remaining3,"audit_objects_installed":0,
                "remaining3_objects_installed":0,"accepted_dependency_native_runs":0,"old_audit_endpoint_requests":0,
                "historical_archive_endpoint_requests":0,"nested349_extractions":1,"whole356_materializations":0,
                "whole352_materializations":0,"native_acceptance_claimed":False}
            new_json(self.out/"receipts/current366-parent-validation.json",receipt,self.out)
            self.current366_authenticated = True
            return receipt


    def authenticate_audit_primary(self, archive):
        """Authenticate the retained362 local ZIP view without a provider or a regular362 copy."""
        require_retained_audit_ready(self.spec)
        p, ref, lim = self.spec["retained_audit"], self.spec["producer_reference"], self.spec["limits"]
        old = self.spec["retained356"]
        expected_counts = {"current_job_metadata_requests":1,"parent_archive_endpoint_requests":1,
                           "parent_storage_transfers":1}
        require(self.counts == expected_counts
                and self.audit_archive_record["bytes"] == p["artifact"]["bytes"]
                and self.audit_archive_record["sha256"] == p["artifact"]["sha256"],
                "Whole retained audit362 member must authenticate before its older local route")
        prefix = p["output_prefix"]
        snapshot = self.out/self.spec["paths"]["parent_snapshot"]
        require(not snapshot.exists() and not snapshot.is_symlink(), "Existing complete parent snapshot")
        snapshot.mkdir(mode=0o700)
        members, binding, binding_raw, files, expanded_bytes = self.bound_inventory(
            archive, p, lim["nested_audit_expanded_bytes"], "retained362 audit-only producer")
        require(binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
                and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                and binding["fallback_upload_paths"] == []
                and binding["current356_parent_artifact"] == old["artifact"]
                and binding["whole_current356_verified"] is True
                and binding["whole_current356_member"] == p["nested_current356_member"]
                and binding["direct_runtime_cache_verified"] is True
                and binding["direct_runtime_cache_member"] == p["runtime_cache_member"]
                and binding["source_compiles"] == binding["object_replays"] == 0
                and binding["historical_archive_endpoint_requests"] == binding["older_archive_extractions"]
                    == binding["older_snapshot_copies"] == 0
                and binding["selected_scope"] == p["producer_scope"]
                and binding["optional_companion_selected"] is False
                and binding["expanded_runtime_upload_required"] is False
                and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0
                and binding["native_acceptance_claimed_by_collector"] is False,
                "Incomplete or mismatched literal audit-only custody")
        nested_name, runtime_name = p["nested_current356_member"], p["runtime_cache_member"]
        require(nested_name in files and runtime_name in files, "Retained356 or exact runtime is absent")
        nested_record, runtime_record = files[nested_name], files[runtime_name]
        require({k:nested_record[k] for k in ("bytes","sha256")} ==
                {k:old["artifact"][k] for k in ("bytes","sha256")},
                "Retained whole356 differs from its genuine historical authority")
        require(runtime_record["sha256"] == ref["runtime"]["zip_sha256"]
                and 0 < runtime_record["bytes"] <= ref["runtime"]["zip_max_bytes"],
                "The audit producer's retained R95 ZIP differs")
        expected_record(projected(binding["direct_runtime_cache_record"]), runtime_record,
                        "original audit runtime pointer")
        selected = sorted(name for name in files if name.startswith(tuple(p["selection_prefixes"])))
        require(nested_name not in selected and runtime_name not in selected
                and not any(name.startswith(("input/","original/","retained/","runtime-preparation/"))
                            for name in selected),
                "Archives and expanded audit inputs are not snapshot copies")
        require(sum(files[name]["bytes"] for name in selected)+len(binding_raw)
                <= lim["materialized_parent_selected_bytes"], "Audit snapshot exceeds finite cap")
        binding_name = prefix+p["primary_binding_member"]
        materialized = {prefix+name:files[name] for name in selected}
        materialized[binding_name] = p["primary_binding_record"]
        new_bytes(snapshot/safe_relative(binding_name),binding_raw,snapshot,readonly=True)
        for name in sorted(files,key=lambda x:members[prefix+x].header_offset):
            destination = snapshot/safe_relative(prefix+name) if name in selected else None
            self.stream_member(archive,members[prefix+name],files[name],destination)
        self.audit_binding_record = identity(binding_raw)
        self.audit_member_records = dict(files)
        self.parent_member_records.update(materialized)
        self.retained356_record = nested_record
        # Both retained356 and its retained352 are seekable authenticated views, never disk copies.
        with archive.open(members[prefix+nested_name],"r") as member_stream:
            require(member_stream.seekable(), "Retained356 needs a bounded seekable ZIP view")
            with zipfile.ZipFile(member_stream,"r") as retained:
                historical = self.authenticate_retained356(retained)
        require(self.remaining3_authenticated and self.nested_record is not None
                and self.compact_record is not None, "Complete356/352/349 custody route is required")
        require(sum(r["bytes"] for r in self.parent_member_records.values())
                <= lim["materialized_parent_selected_bytes"],
                "Complete audit plus retained356 snapshot exceeds finite combined cap")

        def original_json(relative):
            require(relative in files and prefix+relative in materialized,
                    "Required original audit host record was not preserved: "+relative)
            value,raw,record = read_json(snapshot/safe_relative(prefix+relative),lim["small_json_bytes"])
            expected_record(record,files[relative],"complete audit original "+relative)
            return value

        source = original_json("receipts/source-preflight.json")
        result = original_json("receipts/host-result.json")
        job = original_json("receipts/current-job-binding.json")
        validation_name = "receipts/current356-parent-validation.json"
        validation = original_json(validation_name)
        expected_record(projected(binding["observed_parent_validation"]),files[validation_name],
                        "direct356 validation pointer")
        require(source["schema"] == p["expected_source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and result["schema"] == p["expected_result_schema"] and result["status"] == p["observed_host_status"]
                and validation["schema"] == "p196-original18-oldest-audit-resume-current356-input-validation-v1"
                and validation["status"] == "WHOLE356_AUTHENTICATED_CURRENT34_CONTEXT_SELECTED",
                "Wrong original audit producer or direct-input schema")
        for key in ("source_commit","base_commit","run_id","attempt"):
            require(source[key] == result[key] == validation[key] == p[key],
                    "Original audit execution differs: "+key)
        require(job["source_commit"] == p["source_commit"] and job["run_id"] == p["run_id"]
                and job["job_id"] == result["job_id"] == validation["job_id"] == p["job_id"]
                and job["attempt"] == 1 and result["request_counts"] == expected_counts
                and source["root_host_review"] == ref["root_source_review"]["computed_git_blob"],
                "Original audit job/source-review binding differs")
        require(source["source_records"] == ref["source_records"],
                "Complete original audit producer source closure differs")
        for relative, expected in ref["source_records"].items():
            name = "source/"+relative
            require(name in files and prefix+name in materialized, "Original audit source is missing")
            expected_record(files[name],expected,"literal audit producer source "+relative)
        require(result["current356_complete_byte_authority_validated"] is True
                and result["selected_context_files"] == 89 and result["selected_original_native_files"] == 64
                and result["native_scope"] == p["producer_scope"]
                and result["native_prior_debits"] == ref["native_prior_debits"]
                and result["source_compiles"] == result["object_replays"] == 0
                and result["historical_archive_endpoint_requests"] == result["older_archive_extractions"]
                    == result["older_snapshot_copies"] == result["provider_requests_by_component"] == 0
                and result["canonical_ledger_written"] is False,
                "Original audit controls or no-recompile boundary differ")
        for actual, expected in (
                (result["whole_current356_record"],nested_record),
                (result["original_primary_binding_record"],old["primary_binding_record"]),
                (result["current356_parent_validation"],files[validation_name]),
                (result["retained_runtime_zip_record"],runtime_record),
                (validation["whole_current356_record"],nested_record),
                (validation["original_primary_binding_record"],old["primary_binding_record"]),
                (validation["runtime_zip_record"],runtime_record)):
            expected_record(projected(actual),expected,"audit/retained356 byte join")
        original_context = self.spec["retained356_context_records"]
        original_native = self.spec["retained356_native_original_records"]
        require(validation["parent_execution"] ==
                    {k:old[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")}
                and validation["artifact"] == old["artifact"]
                and validation["parent_artifact_id"] == old["artifact"]["id"]
                and validation["parent_archive_record"] == {k:old["artifact"][k] for k in ("bytes","sha256")}
                and validation["regular_files"] == old["regular_files"]
                and validation["payload_files"] == old["primary_payload_files"]
                and validation["context_records"] == original_context
                and validation["native_original_records"] == original_native
                and validation["context_files"] == 89 and validation["context_objects"] == 34
                and validation["native_original_files"] == 64
                and validation["all_original_members_authenticated"] is True
                and validation["failed_stage09_context_after_is_null"] is True
                and validation["failed_stage09_process_is_null"] is True
                and validation["old_source_compiles"] == validation["old_object_replays"]
                    == validation["historical_archive_endpoint_requests"] == validation["older_archive_extractions"]
                    == validation["full_historical_snapshot_copies"] == 0
                and validation["native_acceptance_claimed"] is False,
                "Original direct89/64 selection or failed356 qualification differs")
        for key, expected in (("root_admission_record",ref["root356_admission_record"]),
                              ("independent_review_record",ref["peer356_review_record"]),
                              ("exact_runtime_zip_record",runtime_record)):
            expected_record(projected(validation[key]),expected,"original audit input "+key)
        require({k:byte_record(v,k) for k,v in validation["original_context_projection"].items()} == original_context
                and {k:byte_record(v,k) for k,v in validation["original_member_records"].items()} == original_native,
                "Original native projections differ from full historical byte records")
        expected_inputs = {"context/"+name:record for name,record in original_context.items()}
        expected_inputs.update({"originals/"+name:record for name,record in original_native.items()})
        expected_inputs.update({"authority/root-admission.json":ref["root356_admission_record"],
                                "authority/independent-review.json":ref["peer356_review_record"],
                                "authority/host-parent-validation.json":files[validation_name]})
        require(len(expected_inputs) == 156 and result["direct_input_records"] == expected_inputs,
                "Original audit's complete156 direct inputs differ")
        for relative, expected in expected_inputs.items():
            name = "input/"+relative
            require(name in files, "Complete retained audit input is missing")
            expected_record(files[name],expected,"retained audit input "+relative)
        old_outcome = validation["original_outcome"]
        require(result["original_current356_outcome"] == old_outcome
                and old_outcome["status"] == self.observed_remaining3["host_status"]
                and old_outcome["failure"] == self.observed_remaining3["failure"]
                and old_outcome["native_failure"] == self.observed_remaining3["native_failure"]
                and old_outcome["oldest_source_compile_and_same_object_replay_preserved"] is True
                and old_outcome["oldest_full18_audit_admitted"] is False
                and old_outcome["remaining3_full_batch_admitted"] is False,
                "Failed historical356 outcome may not acquire retrospective acceptance")

        contract = self.spec["parent_native_contract"]
        def optional_original(name,pointer,present_key,record_key,status_key,schema):
            present,expected = p[present_key],binding[pointer]
            if not present:
                require(expected is None and name not in files, "Observed absent audit original is present")
                return None
            require(name in files, "Observed audit original is missing")
            expected_record(complete_record(expected,pointer),p[record_key],"Root-bound audit original pointer")
            expected_record(files[name],p[record_key],"complete audit original")
            value = original_json(name)
            require(value["schema"] == schema and value["status"] == p[status_key]
                    and all(value[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")),
                    "Audit original execution/status differs")
            return value
        attempt = optional_original(contract["attempt_member"],"observed_attempt",
            "observed_attempt_present","observed_native_attempt_record","observed_attempt_status",contract["attempt_schema"])
        acceptance = optional_original(contract["acceptance_member"],"observed_oldest_audit_acceptance",
            "observed_acceptance_present","observed_acceptance_record","observed_acceptance_status",contract["acceptance_schema"])
        context = {name[len("child/context/"):]:record for name,record in files.items()
                   if name.startswith("child/context/")}
        success = result["status"] == contract["success_status"]
        if success:
            require(result["failure"] is None and result["native_failure"] is None
                    and result["component_started"] is True and result["component_closed"] is True
                    and attempt is not None and acceptance is not None
                    and attempt["status"] == acceptance["status"] == result["status"],
                    "Reported audit completion lacks complete originals")
            required = ["child/evidence/"+name for name in ref["success_native_members"]]
            required += ref["host_binding_export"]["members"]
            require(len(required) == len(set(required)) == 21 and all(name in files for name in required),
                    "Reported audit success lacks its19+2 original members")
            require(context == ref["revised_context_records"] and len(context) == 89
                    and len([name for name in context if name.endswith(".olean")]) == 34
                    and acceptance["completed_module_count"] == acceptance["completed_full_endpoint_count"] == 1
                    and acceptance["completed_explicit_arguments"] == 18
                    and acceptance["current_source_compilations"] == acceptance["current_same_object_replays"] == 0
                    and acceptance["current_full_imported_audits"] == 1
                    and acceptance["final_context_objects"] == 34 and acceptance["final_context_files"] == 89
                    and {k:byte_record(v,k) for k,v in acceptance["final_context_records"].items()} == context
                    and acceptance["new_object_files"] == acceptance["canonical_ledger_entries_added"] == 0
                    and acceptance["canonical_ledger_written"] is False,
                    "Reported audit-only completion changed source/object/context scope")
        else:
            require(result["status"] == contract["failure_status"] and result["failure"] is not None,
                    "Failed audit output may not be relabelled")
        self.observed_audit = {"host_status":result["status"],"failure":result["failure"],
            "native_failure":result["native_failure"],"component_started":result["component_started"],
            "attempt_status":None if attempt is None else attempt["status"],
            "scoped_acceptance_status":None if acceptance is None else acceptance["status"],
            "preserved_context_records":context,"failed_post_stage_context_not_inferred":True,
            "mathematical_credit_used_by_full34":0,"objects_installed_into_full34":0}
        self.audit_authenticated = True
        receipt = {"schema":"p196-full34-post-audit-primary-authentication-v1",
            "status":"WHOLE_AUDIT_PRIMARY_VIRTUAL356_AND352_EXACT_ACCEPTED349_AUTHENTICATED",
            **{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
            "retained_audit_artifact":p["artifact"],"whole_retained_audit_record":self.audit_archive_record,
            "retained_audit_binding_record":self.audit_binding_record,
            "authenticated_regular_files":len(members),"authenticated_payload_files":len(files),
            "authenticated_uncompressed_bytes":expanded_bytes,
            "materialized_original_records":self.parent_member_records,
            "retained_compact_record":self.compact_record,
            "virtual356_record":self.retained356_record,"virtual356_binding_record":self.retained356_binding_record,
            "virtual356_materializations":0,"virtual352_record":self.retained352_record,
            "virtual352_materializations":0,"derived_next18_record":self.nested_record,
            "derived_next18_original_members":self.spec["derived_archive"]["original_members"],
            "retained356_authentication":historical,"nested_authentication_receipt":self.nested_route_receipt,
            "accepted_next18_execution":self.spec["accepted_next18"]["execution"],
            "accepted_next18_root":self.spec["accepted_next18"]["root_admission_record"],
            "accepted_next18_peer":self.spec["accepted_next18"]["independent_review_record"],
            "original_audit_outcome":self.observed_audit,
            "original_remaining3_outcome":self.observed_remaining3,
            "all_selected_parent_bytes_preserved":True,"accepted_dependency_native_runs":0,
            "audit_objects_installed":0,"remaining3_objects_installed":0,"retained352_objects_installed":0,
            "historical_archive_endpoint_requests":0,"nested349_extractions":1,
            "recursive349_extractions":0,"native_acceptance_claimed":False,"role":"RETAINED362_LOCAL_ONLY_NOT_CURRENT366"}
        new_json(self.out/"receipts/post-audit-primary-authentication.json",receipt,self.out)
        return receipt

    def authenticate_retained356(self, archive):
        """Reuse the complete original remaining3 reader on a pinned local ZIP view."""
        p, ref, lim = self.spec["retained356"], self.spec["retained356_producer_reference"], self.spec["limits"]
        known, inp, old = self.spec["accepted_next18"], self.spec["accepted_next18_input"], self.spec["retained352"]
        expected_counts = {"current_job_metadata_requests":1,"parent_archive_endpoint_requests":1,
                           "parent_storage_transfers":1}
        require(self.retained356_record is not None
                and {k:self.retained356_record[k] for k in ("bytes","sha256")} ==
                    {k:p["artifact"][k] for k in ("bytes","sha256")},
                "Retained356 has no authenticated outer byte authority")
        prefix = p["output_prefix"]
        snapshot = root_directory(str(self.out/self.spec["paths"]["parent_snapshot"]))
        members, binding, binding_raw, files, expanded_bytes = self.bound_inventory(
            archive,p,lim["nested356_expanded_bytes"],"retained356")
        require(binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
                and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                and binding["fallback_upload_paths"] == []
                and binding["current352_parent_artifact"] == old["artifact"]
                and binding["whole_current352_verified"] is True
                and binding["whole_current352_member"] == p["nested_current352_member"]
                and binding["retained_compact320_verified"] is True
                and binding["retained_compact320_member"] == p["compact_member"]
                and binding["historical_compact320_artifact"] == self.spec["compact_parent"]["artifact"]
                and binding["accepted_next18_carrier"] == known["carrier"]
                and binding["accepted_next18_nested_original_member"] == old["output_prefix"] + old["nested_next18_member"]
                and binding["whole349_duplicate_extractions"] == 0
                and binding["original352_whole_batch_outcome"] == "FAILURE"
                and binding["scoped352_accepted_modules"] == 2 and binding["accepted340_restoration_modules"] == 1
                and binding["failed_source_objects_installed"] == binding["A0_objects_installed"]
                    == binding["next18_objects_installed"] == binding["accepted_dependency_native_runs"] == 0
                and binding["historical_archive_endpoint_requests"] == binding["recursive349_extractions"] == 0
                and binding["selected_scope"] == p["producer_scope"]
                and binding["optional_companion_selected"] is False
                and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0
                and binding["native_acceptance_claimed_by_collector"] is False,
                "Incomplete or mismatched literal remaining3 custody")
        for role in ("root","peer"):
            expected_record(projected(binding["accepted352_"+role]),
                self.spec["retained352_accepted_prefix"][role+"_admission_record" if role=="root" else "independent_review_record"],
                "producer's historical352 "+role)
        nested_name, compact_name = p["nested_current352_member"],p["compact_member"]
        require(nested_name in files and compact_name in files, "Required retained archives are absent")
        nested_record,compact_record = files[nested_name],files[compact_name]
        require({k:nested_record[k] for k in ("bytes","sha256")} ==
                {k:old["artifact"][k] for k in ("bytes","sha256")}, "Whole retained352 archive changed")
        require({k:compact_record[k] for k in ("bytes","sha256")} ==
                {k:self.spec["compact_parent"]["artifact"][k] for k in ("bytes","sha256")},
                "Carried compact320 archive changed")
        expected_record(projected(binding["retained_compact320_record"]),compact_record,"current compact pointer")
        selected = sorted(name for name in files if name.startswith(tuple(p["selection_prefixes"]))
                          or name.startswith(p["parent_snapshot_prefix"]))
        require(nested_name not in selected and compact_name not in selected
                and not any(name.startswith(("input/","accepted27-input/")) for name in selected),
                "Whole archives and expanded inputs are not selected snapshot files")
        require(sum(files[name]["bytes"] for name in selected)+len(binding_raw)
                <= lim["materialized_parent_selected_bytes"], "Complete selected snapshot exceeds its explicit bound")
        binding_name = prefix+p["primary_binding_member"]
        materialized = {prefix+name:files[name] for name in selected}
        materialized[binding_name] = p["primary_binding_record"]
        new_bytes(snapshot/safe_relative(binding_name),binding_raw,snapshot,readonly=True)
        # Hash all outer payloads. Never materialize the whole352 member.
        for name in sorted(files,key=lambda x:members[prefix+x].header_offset):
            destination = snapshot/safe_relative(prefix+name) if name in selected else None
            if name == compact_name:
                destination = self.out/self.spec["paths"]["compact_archive"]
            self.stream_member(archive,members[prefix+name],files[name],destination)
        self.compact_record,self.retained352_record = compact_record,nested_record
        self.retained356_binding_record = identity(binding_raw)
        self.parent_member_records.update(materialized)
        selected352,selected349,nested_receipt = self.authenticate_retained352_and349(
            archive,members,files,compact_record,snapshot)

        def original_json(relative):
            require(relative in files and prefix+relative in materialized,
                    "Required original was not preserved: "+relative)
            value,raw,record = read_json(snapshot/safe_relative(prefix+relative),lim["small_json_bytes"])
            expected_record(record,files[relative],"complete original "+relative)
            return value

        source = original_json("receipts/source-preflight.json")
        result = original_json("receipts/host-result.json")
        validation_name = "receipts/current352-primary-authentication.json"
        validation = original_json(validation_name)
        expected_record(projected(binding["observed_current352_validation"]),files[validation_name],
                        "original352 validation pointer")
        require(source["schema"] == p["expected_source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and result["schema"] == p["expected_result_schema"] and result["status"] == p["observed_host_status"]
                and validation["schema"] == "p196-remaining3-current352-primary-authentication-v1"
                and validation["status"] == "WHOLE352_ALL_PAYLOADS_AND_COMPLETE_ACCEPTED349_SNAPSHOT_AUTHENTICATED",
                "Wrong actual remaining3 producer schemas or observed status")
        for key in ("source_commit","base_commit","run_id","attempt"):
            require(source[key] == result[key] == p[key],"Original remaining3 execution differs: "+key)
        require(result["job_id"] == p["job_id"] and result["request_counts"] == expected_counts
                and result["current352_complete_byte_authority_validated"] is True
                and result["whole349_duplicate_extractions"] == 0
                and result["failed_source_objects_installed"] == result["A0_objects_installed"]
                    == result["next18_objects_installed"] == result["accepted_dependency_native_runs"] == 0
                and result["canonical_ledger_written"] is False
                and result["provider_requests_by_component"] == result["historical_archive_endpoint_requests"] == 0
                and result["native_scope"] == p["producer_scope"]
                and result["native_prior_debits"] == ref["native_prior_debits"]
                and result["optional_companion_selected"] is False,
                "Original remaining3 finite control differs")
        for actual,expected in (
            (result["whole_current352_record"],nested_record),
            (result["retained_compact320_record"],compact_record),
            (result["retained_whole349_record"],self.nested_record),
            (validation["whole_current_primary_record"],nested_record),
            (validation["primary_binding_record"],old["primary_binding_record"]),
            (validation["retained_compact_record"],compact_record),
            (validation["retained_whole349_record"],self.nested_record)):
            expected_record(projected(actual),expected,"complete historical custody join")
        require(all(validation[k] == old[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                and validation["current_primary_artifact"] == old["artifact"]
                and validation["authenticated_regular_files"] == old["regular_files"]
                and validation["authenticated_payload_files"] == old["primary_payload_files"]
                and validation["materialized_original_records"] == selected352
                and validation["complete_original349_snapshot_records"] == selected349
                and validation["nested349_extractions"] == validation["recursive349_extractions"] == 0
                and validation["accepted_dependency_native_runs"] == validation["historical_archive_endpoint_requests"] == 0
                and validation["all_selected_parent_bytes_preserved"] is True
                and validation["native_acceptance_claimed"] is False,
                "The carried352 complete materialization receipt differs")
        require(result["original_current352_outcome"] == validation["original_remaining5_outcome"]
                and validation["original_remaining5_outcome"]["host_status"] == old["observed_host_status"]
                and validation["original_remaining5_outcome"]["attempt_status"] == old["observed_attempt_status"]
                and validation["original_remaining5_outcome"]["scoped_acceptance_status"] is None,
                "The failed historical352 batch may not be relabelled")
        require(result["authenticated_original352_records"] == validation["original352_records"]
                    == ref["original352_records"]
                and len(validation["original352_records"]) == 54
                and result["authenticated_restored_object_records"] == validation["restored_object_records"]
                    == {module:row["object"] for module,row in ref["restored_current_objects"].items()}
                and result["authenticated_restored_object_locations"] == validation["restored_object_locations"]
                and validation["accepted340_restore_inputs"] == 1 and validation["accepted352_restore_inputs"] == 2
                and validation["failed_source_objects_installed"] == 0,
                "Historical52+2 and the producer's three exact restoration inputs differ")
        for role,key in (("root","root_admission_record"),("peer","independent_review_record")):
            for observed in (result["accepted352_"+role],validation["accepted352_"+role]):
                expected_record(projected(observed),self.spec["retained352_accepted_prefix"][key],"retained352 "+role)
        producer_records = {row["path"]:projected(row) for row in ref["source_files"]}
        for key,field in (("controller_path","host"),("spec_path","spec"),("inactive_path","inactive_workflow")):
            producer_records[ref["workflow"][key]] = ref[field]
        require(ref["workflow"]["companion_path"] is None and source["source_records"] == producer_records,
                "Original complete remaining3 source closure differs")
        for relative,expected in producer_records.items():
            name = "source/"+relative
            require(name in files and prefix+name in materialized,"Original producer source is absent")
            expected_record(files[name],expected,"literal producer "+relative)
        job = original_json("receipts/current-job-binding.json")
        require(job["source_commit"] == p["source_commit"] and job["run_id"] == p["run_id"]
                and job["job_id"] == p["job_id"] and job["attempt"] == 1,
                "Original remaining3 current-job binding differs")

        contract = self.spec["retained356_native_contract"]
        def optional_original(name,pointer,present_key,record_key,status_key,schema):
            present,expected = p[present_key],binding[pointer]
            if not present:
                require(expected is None and name not in files,"Observed absent original is present")
                return None
            require(name in files,"Observed original is missing")
            expected_record(complete_record(expected,pointer),p[record_key],"Root-bound current original pointer")
            expected_record(files[name],p[record_key],"complete current original")
            value = original_json(name)
            require(value["schema"] == schema and value["status"] == p[status_key]
                    and all(value[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")),
                    "Current original execution/status differs")
            return value
        attempt = optional_original(contract["attempt_member"],"observed_attempt",
            "observed_attempt_present","observed_native_attempt_record","observed_attempt_status",contract["attempt_schema"])
        acceptance = optional_original(contract["acceptance_member"],"observed_remaining3_acceptance",
            "observed_acceptance_present","observed_acceptance_record","observed_acceptance_status",contract["acceptance_schema"])
        success = result["status"] == contract["success_status"]
        if success:
            require(result["failure"] is None and result["native_failure"] is None
                    and result["component_started"] is True and result["component_closed"] is True
                    and attempt is not None and acceptance is not None
                    and attempt["status"] == acceptance["status"] == result["status"],
                    "A reported remaining3 success lacks its complete originals")
            required = ["child/evidence/"+name for name in ref["raw_output_contract"]["success_native_members"]]
            required += ref["raw_output_contract"]["binding_export"]["members"]
            require(len(required) == len(set(required)) == 72 and all(name in files for name in required),
                    "A successful producer must carry all70+2 exact original members")
        else:
            require(result["status"] == contract["failure_status"] and result["failure"] is not None,
                    "A failed remaining3 run cannot be relabelled")
        self.observed_remaining3 = {"host_status":result["status"],"failure":result["failure"],
            "native_failure":result["native_failure"],"component_started":result["component_started"],
            "attempt_status":None if attempt is None else attempt["status"],
            "scoped_acceptance_status":None if acceptance is None else acceptance["status"],
            "mathematical_credit_used_by_full34":0,"objects_installed_into_full34":0}
        self.remaining3_authenticated = True
        receipt = {"schema":"p196-full34-retained356-primary-authentication-v1",
            "status":"WHOLE_RETAINED356_VIRTUAL352_AND_EXACT_ACCEPTED349_AUTHENTICATED",
            **{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
            "current_primary_artifact":p["artifact"],"whole_current_primary_record":self.retained356_record,
            "primary_binding_record":self.retained356_binding_record,"authenticated_regular_files":len(members),
            "authenticated_payload_files":len(files),"authenticated_uncompressed_bytes":expanded_bytes,
            "materialized_original_records":materialized,"retained_compact_record":compact_record,
            "virtual352_record":nested_record,"virtual352_materializations":0,
            "derived_next18_record":self.nested_record,"derived_next18_original_members":self.spec["derived_archive"]["original_members"],
            "nested_authentication_receipt":self.nested_route_receipt,
            "accepted_next18_execution":known["execution"],"accepted_next18_root":known["root_admission_record"],
            "accepted_next18_peer":known["independent_review_record"],
            "complete_original349_snapshot_records":selected349,
            "original_remaining3_outcome":self.observed_remaining3,
            "all_selected_parent_bytes_preserved":True,"accepted_dependency_native_runs":0,
            "remaining3_objects_installed":0,"retained352_objects_installed":0,"historical_archive_endpoint_requests":0,
            "nested349_extractions":1,"recursive349_extractions":0,"native_acceptance_claimed":False}
        new_json(self.out/"receipts/retained356-primary-authentication.json",receipt,self.out)
        return receipt


    def materialize_parent27(self):
        """Copy exactly38 authenticated originals for the unchanged accepted-next18 helper."""
        require(self.current366_authenticated and self.audit_authenticated and self.remaining3_authenticated and self.nested_record is not None,
                "Parent custody must authenticate before any native-input selection")
        known, inp, p = self.spec["accepted_next18"],self.spec["accepted_next18_input"],self.spec["retained356"]
        root = self.tmp/self.spec["paths"]["accepted_next18_input_directory"]
        require(not root.exists() and not root.is_symlink(), "Existing accepted27 input root")
        root.mkdir(mode=0o700)
        snapshot = self.out/self.spec["paths"]["parent_snapshot"]
        prefix = p["output_prefix"]+inp["source_snapshot_prefix"]
        records = {}
        for relative,row in known["evidence_members"].items():
            self.remaining()
            member = prefix+row["primary_member"]
            require(member in self.parent_member_records, "Missing selected accepted349 original")
            expected_record(self.parent_member_records[member],projected(row["record"]),"bound accepted349 member")
            rec,raw = file_record(snapshot/safe_relative(member),row["record"]["bytes"],True,tick=self.remaining)
            expected_record(rec,projected(row["record"]),"complete accepted349 input "+relative)
            new_bytes(root/safe_relative(relative),raw,root,readonly=True)
            records[relative] = rec
        member = prefix+inp["original_primary_binding_member"]
        rec,raw = file_record(snapshot/safe_relative(member),known["carrier_binding_record"]["bytes"],True,tick=self.remaining)
        expected_record(rec,projected(known["carrier_binding_record"]),"whole genuine349 binding")
        new_bytes(root/"authority/carrier-binding.original.json",raw,root,readonly=True)
        records["authority/carrier-binding.original.json"] = rec
        for role,record_key,relative in (
                ("root_review_file","root_admission_record","authority/root-admission.original.json"),
                ("peer_review_file","independent_review_record","authority/independent-review.original.json")):
            rec,raw = file_record(self.workspace/safe_relative(inp[role]),
                                 known[record_key]["bytes"],True,tick=self.remaining)
            expected_record(rec,projected(known[record_key]),"genuine349 fixed review")
            new_bytes(root/safe_relative(relative),raw,root,readonly=True)
            records[relative] = rec
        actual = set()
        for directory,dirs,names in os.walk(root,followlinks=False):
            for name in dirs:
                q = Path(directory)/name
                require(q.is_dir() and not q.is_symlink(), "Unsafe accepted27 input directory")
            for name in names:
                q = Path(directory)/name
                require(q.is_file() and not q.is_symlink(), "Unsafe accepted27 original")
                actual.add(q.relative_to(root).as_posix())
        require(actual == set(records) and len(records) == inp["files"] == 38,
                "The exact accepted27 original input set differs")
        receipt = {"schema":"p196-full34-accepted349-original-input-materialization-v1",
            "status":"EXACT38_ORIGINAL_FILES_MATERIALIZED_NO_ACCEPTED_NATIVE_RUN",
            "accepted_next18_execution":known["execution"],
            "retained356_artifact":p["artifact"],"retained356_root_custody_review":p["root_custody_review"],
            "current366_artifact":self.spec["parent"]["artifact"],
            "original_member_prefix":prefix,"root_directory":str(root),"files":records,
            "whole349_derived_record":self.nested_record,
            "whole349_original_members":self.spec["derived_archive"]["original_members"],
            "whole349_original_endpoint_requests":0,"remaining3_objects_selected":0,
            "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0}
        self.accepted_input_record = new_json(self.out/"receipts/accepted349-input-materialization.json",receipt,self.out)
        return root


    def actual_component_binding(self):
        directory = self.workspace/safe_relative(self.spec["component"]["directory"])
        rec,body = file_record(directory/"run-binding.inactive.json",
                               self.spec["component"]["binding_template"]["bytes"],True)
        expected_record(rec,self.spec["component"]["binding_template"],"literal full34 template")
        binding = json.loads(body)
        require(binding["state"] == "INACTIVE_ACTUAL349_NEXT18_BOUND_CURRENT_FULL34_UNBOUND"
                and binding["supplier_mode"] == "RESTORE_ACCEPTED27_BUILD_FULL34"
                and binding["parent"] == self.scope["admitted_parent"]
                and binding["accepted_next18"] == self.spec["accepted_next18"]
                and binding["compact_parent"] == self.scope["accepted_next18_requirement"]["bound_compact_parent"],
                "Wrong unchanged full34 input authority")
        for name in ("source_commit","base_commit","run_id","job_id","attempt","workflow_name",
                     "job_name","root_input_review","input_root","runtime_root","whole_current_carrier_custody",
                     "whole_compact_carrier_custody","accepted_next18_root","whole_next18_carrier_custody"):
            require(binding[name] is None, "Inactive component contains guessed current authority")
        parent_root = self.materialize_parent27()
        binding.update(state="ROOT_BOUND_ACCEPTED_NEXT18_PARENT27_FOR_FULL34",
            source_commit=self.source["source_commit"],base_commit=self.source["base_commit"],
            run_id=self.source["run_id"],job_id=self.job_id,attempt=1,
            workflow_name=self.spec["workflow"]["name"],job_name=self.spec["workflow"]["job_key"],
            root_input_review=self.source["root_host_review"],
            whole_compact_carrier_custody=str(self.out/self.spec["paths"]["compact_archive"]),
            accepted_next18_root=str(parent_root),
            whole_next18_carrier_custody=str(self.out/self.spec["paths"]["derived_next18_archive"]))
        self.component.check_binding(binding,self.scope)
        path = self.out/"receipts/current-component-binding.json"
        raw = h.json_bytes(binding)
        new_bytes(path,raw,self.out,readonly=True)
        return binding,raw,path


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
            gate = self.component.AZeroFullConsumers(self.scope, self.scope_raw, binding, bound_raw, prepared)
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
            self.status = "RUNNING_ONLY_TWO_FULL17_COMPILE_REPLAY_AUDIT_GROUPS"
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
                    "Full34 gate failed; exact original stage streams remain retained")
            self.status = gate.status
        except BaseException as error:
            if self.gate is None and self.prepared is not None:
                new_json(self.out / "receipts/component-preparation-failure.json", {
                    "schema": "p196-a0-full34-recovery366-host-preparation-failure-v1",
                    "status": "FAILED_BEFORE_NATIVE", "failure": failure_record(error),
                    "provider_requests_by_component": 0, "native_processes": 0,
                    "whole_compact_remains_at": str(self.prepared.archive)}, self.out)
            raise

    def run(self):
        require_future_parent_ready(self.spec)
        token = os.environ.get("GH_TOKEN","")
        require(token, "Current metadata and the sole unused failed366 primary need the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_failed366(path)
        self.execute_component()


    def retire_derived_next18(self):
        """Retire only verified temporary349; reauthenticated whole current366 preserves every original."""
        target = self.out/self.spec["paths"]["derived_next18_archive"]
        if not target.exists() and not target.is_symlink():
            return None
        started = time.monotonic()
        def remaining():
            require(time.monotonic()-started < self.spec["limits"]["derived_retirement_wall_seconds"],
                    "Derived349 retirement deadline exhausted")
        result = {"schema":"p196-full34-derived349-retirement-v1",
            "status":"RETAINED_DIAGNOSTIC_COPY_NO_DELETION","derived_member":self.spec["paths"]["derived_next18_archive"],
            "original_retained_members":self.spec["derived_archive"]["original_members"],
            "retained_audit_virtual_only":True,"whole_audit_materializations":0,
            "retained356_virtual_only":True,"whole356_materializations":0,
            "retained352_virtual_only":True,"whole352_materializations":0,
            "whole_current_primary_member":self.spec["paths"]["archive"],
            "whole_current_primary_record":self.archive_record,"derived_record":self.nested_record,
            "component_closed":self.component_closed,"provider_requests":0,"original_payload_deleted":False}
        try:
            require(self.remaining3_authenticated and self.nested_record is not None
                    and (self.gate is None or self.component_closed),
                    "Only an authenticated temporary copy after native closure may be retired")
            outer = file_record(self.out/self.spec["paths"]["archive"],
                                self.spec["parent"]["artifact"]["bytes"],tick=remaining)
            expected_record(outer,self.archive_record,"whole original primary retained before derived retirement")
            rec = file_record(target,self.nested_record["bytes"],tick=remaining)
            expected_record(rec,self.nested_record,"unchanged extracted349 before retirement")
            before = target.lstat()
            require(stat.S_ISREG(before.st_mode) and not target.is_symlink()
                    and before.st_nlink == 1,"Unsafe derived archive")
            remaining()
            target.unlink()
            require(not target.exists() and not target.is_symlink(),"Derived archive was not retired")
            result.update(status="AUTHENTICATED_DERIVED_COPY_RETIRED_ORIGINAL_STILL_IN_WHOLE_PARENT",
                          derived_record=rec,whole_current_primary_record=outer,deleted_derived_bytes=rec["bytes"])
        except BaseException as error:
            result["failure"] = failure_record(error)
            result["retained_in_primary_output"] = target.exists() or target.is_symlink()
        new_json(self.out/self.spec["derived_archive"]["provenance_receipt"],result,self.out)
        self.derived_retirement = result
        return result

    def close(self, failure):
        retirement = self.retire_derived_next18()
        new_json(self.out/"receipts/host-result.json", {
            "schema":"p196-a0-full34-recovery366-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_FULL34_ACCEPTANCE",
            **{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":self.counts,"whole_current366_record":self.archive_record,
            "current366_complete_byte_authority_validated":self.current366_authenticated,
            "original_failed366_outcome":self.observed_failed366,
            "virtual_audit_record":self.audit_archive_record,"virtual_audit_binding_record":self.audit_binding_record,
            "whole_audit_materializations":0,
            "retained_compact320_record":self.compact_record,"derived_next18_record":self.nested_record,
            "virtual356_record":self.retained356_record,"virtual356_binding_record":self.retained356_binding_record,
            "whole356_materializations":0,"virtual352_record":self.retained352_record,"virtual352_binding_record":self.retained352_binding_record,
            "nested352_349_authentication":self.nested_route_receipt,"whole352_materializations":0,
            "derived_next18_retirement":retirement,
            "audit_complete_byte_authority_validated":self.audit_authenticated,
            "original_audit_outcome":self.observed_audit,
            "original_remaining3_outcome":self.observed_remaining3,
            "accepted_next18_input_materialization":self.accepted_input_record,
            "accepted_next18_object":self.spec["accepted_next18"]["object_record"],
            "accepted_next18_root":self.spec["accepted_next18"]["root_admission_record"],
            "accepted_next18_peer":self.spec["accepted_next18"]["independent_review_record"],
            "audit_objects_installed_into_full34":0,"remaining3_objects_installed_into_full34":0,"accepted_dependency_native_runs":0,
            "compact_input_byte_authority_validated":self.parent_validated,
            "native_scope":self.spec["component"]["unchanged_scope"],
            "canonical_ledger_written":False,"provider_requests_by_component":0,
            "historical_archive_endpoint_requests":0,
            "elapsed_seconds":time.monotonic()-self.started},self.out)


def export_original_component_bindings(spec, out):
    """Export only two present original host bindings, separately from all native raw frames."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-full34-host-original-component-bindings-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json",
                                   "receipts/materialized-component-binding.json"]
            and cfg["receipt"] == "receipts/component-bindings-export.json"
            and cfg["prefix"] == "FULL34_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 8600000000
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
    """Retain whole current366, its selected complete history, compact320 and all genuine new full34 originals."""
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
    relocation = {"input": False, "child": False, "accepted27": False}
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
            require(observed["schema"] == "p196-a0-full34-recovery366-request-event-v1"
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
            ("child", "child_work_directory", "child_directory"),
            ("accepted27", "accepted_next18_input_directory", "accepted_next18_input_output")):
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
                    spec["paths"]["archive"], spec["paths"]["partial"], spec["paths"]["derived_next18_archive"]) else spec["limits"]["nonarchive_bytes"]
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
    derived_record = files.get(spec["paths"]["derived_next18_archive"])
    if derived_record is not None:
        known = spec["accepted_next18"]["carrier"]["archive_record"]
        if {k:derived_record[k] for k in ("bytes","sha256")} != known:
            # Failed extraction is retained as diagnostic bytes, never treated as accepted parent custody.
            unverified[spec["paths"]["derived_next18_archive"]] = {
                "classification":"UNVERIFIED_DERIVED349_DIAGNOSTIC_BYTES",
                "record":derived_record,"retained_in_output":True}
    result = {
        "schema":"p196-a0-full34-recovery366-complete-custody-v1",
        "status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts":counts,"request_counts_known":counts is not None,
        "current366_parent_artifact":art,
        "retained_audit_carrier":spec["retained_audit"]["artifact"],
        "retained_audit_member_in_current366":spec["parent"]["nested_audit_member"],
        "whole_audit_materializations":0,
        "whole_current366_member":spec["paths"]["archive"] if verified else None,
        "whole_current366_verified":verified,
        "retained_compact320_member":spec["paths"]["compact_archive"] if compact_verified else None,
        "retained_compact320_record":compact_record,"retained_compact320_verified":compact_verified,
        "historical_compact320_artifact":spec["compact_parent"]["artifact"],
        "accepted_next18_carrier":spec["accepted_next18"]["carrier"],
        "accepted_next18_nested_original_members":spec["derived_archive"]["original_members"],
        "retained356_carrier":spec["retained356"]["artifact"],"whole356_materializations":0,
        "retained352_carrier":spec["retained352"]["artifact"],"whole352_materializations":0,
        "observed_nested352_349_authentication":files.get("receipts/nested352-349-authentication.json"),
        "derived_next18_record_if_still_retained":derived_record,
        "observed_derived_retirement":files.get(spec["derived_archive"]["provenance_receipt"]),
        "observed_current366_validation":files.get("receipts/current366-parent-validation.json"),
        "observed_audit_validation":files.get("receipts/post-audit-primary-authentication.json"),
        "observed_retained356_validation":files.get("receipts/retained356-primary-authentication.json"),
        "observed_accepted349_input":files.get("receipts/accepted349-input-materialization.json"),
        "observed_original_component_bindings_export":files.get(spec["host_binding_export"]["receipt"]),
        "audit_objects_installed_into_full34":0,"remaining3_objects_installed_into_full34":0,"accepted_dependency_native_runs":0,
        "historical_archive_endpoint_requests":0,"recursive349_extractions":0,
        "relocated_once":relocation,"fallback_upload_paths":fallback,"files":files,"copied_files":len(files),
        "unverified_diagnostic_files":unverified,"custody_errors":errors,
        "collector_provider_requests":0,"collector_native_processes":0,
        "native_acceptance_claimed_by_collector":False,
        "observed_parent_validation":files.get("child/evidence/full34-parent27-validation.json"),
        "observed_full34_acceptance":files.get("child/evidence/full34-acceptance.json"),
        "observed_attempt":files.get("child/evidence/attempt-result.json"),
        "selected_scope":spec["component"]["unchanged_scope"],
        "expanded_runtime_upload_required":False,
        "exact_runtime_zip_retained":files.get("input/runtime-cache/exact-r95.zip")}
    rec = new_json(binding_path,result,out)
    print("FULL34_RECOVERY366_CUSTODY "+json.dumps({
        "status":result["status"],"binding_record":rec,"files":len(files),
        "unverified_files":len(unverified),"custody_errors":len(errors),
        "whole_current366_verified":verified,"retained_compact320_verified":compact_verified,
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
        print("FULL34_RECOVERY366_SOURCE " + json.dumps({
            "status": source["status"], "source_commit": source["source_commit"],
            "selected_files": len(source["source_records"]), "provider_requests": 0,
            "new_modules": 2, "full_endpoints": 2, "explicit_arguments": 34}, sort_keys=True), flush=True)
        return 0
    host = Full34Host(spec, raw, workspace, tmp, source, component, scope, scope_raw)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("FULL34_RECOVERY366_HOST_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
    require(failure is None, "Current full34 host failed; whole current parent and raw evidence remain retained")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
