#!/usr/bin/env python3
"""DATA ONLY: recover the originally admitted AZeroTwelfthGrowingRayExclusion bytes once."""
from pathlib import Path
import ast
import base64
import contextlib
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
SPEC_GIT = "cfc7d7581a9dc48986d5e6d9ddd80f12d8147b7c"
REPOSITORY = "taco-jpg/p196-algorithm"
TRANSPORT = {"bytes":80530,"computed_git_blob":"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5","sha256":"1d0908a8bb77914fab811c0dc7954345f9b13844c4b0d734df4f7c4896b2f12f"}
GATE = {"bytes":47799,"computed_git_blob":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","sha256":"bc9ebea157b0263c56fbfacca2f4853e898ee469d3cf07aa11d98a98ddc46a4e"}
EXPORTER = {"bytes":7128,"computed_git_blob":"690777b2d99c3ea6284581dbe5f4f1c423d58e91","sha256":"2554ea900f5dba20e27b8a5f60ce6cc734545da98344c0b0fb92a72c4bc757a6"}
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

h = verified_module(HERE/"helpers/custody_transport.py", TRANSPORT, "a0_original5971_data_transport")
g = verified_module(HERE/"helpers/standalone_gate.py", GATE, "a0_original5971_data_file_utilities")
x = verified_module(HERE/"helpers/raw_stage_export.py", EXPORTER, "a0_original5971_data_raw_export")
require, identity, projected = h.require, h.identity, h.projected
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json, read_json = h.file_record, h.new_bytes, h.new_json, h.read_json
expected_record, failure_record, NoRedirect = h.expected_record, h.failure_record, h.NoRedirect
def complete_record(record, label):
    require(type(record) is dict and set(record) == {"bytes", "sha256", "computed_git_blob"}
            and type(record["bytes"]) is int and record["bytes"] >= 0
            and type(record["sha256"]) is str and re.fullmatch("[0-9a-f]{64}", record["sha256"])
            and type(record["computed_git_blob"]) is str
            and re.fullmatch("[0-9a-f]{40}", record["computed_git_blob"]),
            "Unbound or incomplete byte record: " + label)
    return record

def original_json(raw, label):
    def unique(pairs):
        value = {}
        for key, item in pairs:
            require(key not in value, "Duplicate key in " + label)
            value[key] = item
        return value
    value = json.loads(raw.decode("utf-8", errors="strict"), object_pairs_hook=unique)
    require(type(value) is dict, "Expected original object: " + label)
    return value

def saved_source(spec, workspace, role):
    row = spec["fixed_files"][role]
    actual,raw = file_record(workspace/safe_relative(row["path"]),row["record"]["bytes"],True)
    expected_record(actual,row["record"],role)
    return original_json(raw,role),raw

def load_spec():
    spec,raw,record = read_json(HERE/"data-spec.json",1024*1024)
    require(record["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-a0-original5971-data-spec-v1"
            and spec["state"] == "SOURCE_BOUND_DATA_ONLY_PARENT_AND_ADMISSION_FIXED"
            and spec["repository"] == REPOSITORY,"Wrong exact DATA-only specification")
    require(spec["mode"] == "RECOVER_ORIGINAL_ADMITTED_BYTES_NO_NATIVE"
            and spec["project_files"] == 2 and spec["expected_raw_files"] == 3
            and spec["native_processes"] == spec["runtime_installations"] ==
                spec["project_object_rebuilds"] == spec["physical_inner_archive_copies"] == 0
            and spec["whole_wrapper_copies"] == 1
            and all(value is None for value in spec["future"].values()),"DATA-only scope changed")
    t = spec["target"]
    require(t["module"] == "P196.Direct196Overflow.AZeroTwelfthGrowingRayExclusion"
            and t["source_path"] == "P196/Direct196Overflow/AZeroTwelfthGrowingRayExclusion.lean"
            and t["object_path"] == "P196/Direct196Overflow/AZeroTwelfthGrowingRayExclusion.olean"
            and t["source"]["computed_git_blob"] == "83c8c006dca051780069838832fac7f66665802c"
            and t["object"]["computed_git_blob"] == "5971e1670cb7a1e8888dd87c8b5ba624f4aa3b53"
            and t["source"]["bytes"] == 4326 and t["object"]["bytes"] == 421984,
            "Only the exact admitted A0 source/object pair is authorized")
    for k in ("source","object"):
        complete_record(t[k],"target "+k)
    p = spec["parent"]
    require(p["artifact"] == {
        "id":18006536331,"name":"a0-consumer25-exact39-52185264720-1","bytes":1310728541,
        "sha256":"e20d8e93fe12a7b007d346fbed7aa94781cea38470d6fde97337ce991bc6b79a"}
        and p["payload_files"] == 406 and p["regular_files"] == 407
        and p["primary_binding_record"]["computed_git_blob"] == "58f71458e0d5861f12b18ca4012f0c4b07252aad"
        and p["primary_binding_record"]["bytes"] == 107365,
        "Wrong separately declared first A0 DATA intake")
    complete_record(p["primary_binding_record"],"Original A0 binding")
    policy = spec["primary_intake"]
    require(policy["allowed_upload_roots"] == ["","p196-a0-consumer25-future177-runtime-evidence/"]
            and policy["binding_member"] == "artifact-bindings.json"
            and policy["expected_regular_files"] == 407 and policy["expected_payload_files"] == 406
            and policy["allowed_zip_compression"] == [0,8]
            and policy["complete_namespace_bijection_required"] is True
            and policy["suffix_or_basename_fallback"] is False
            and policy["whole_original_sha_required_before_zip_open"] is True
            and policy["all_payload_bytes_verified_before_pair_export"] is True
            and policy["physical_inner_zip_copies"] == policy["nested_zip_extractions"] == 0
            and policy["selected_members"] == {k:"child/context/"+t[k+"_path"] for k in ("source","object")},
            "Wrong exact whole-primary namespace or selected paths")
    lim = spec["limits"]
    require(lim == {
        "prepare_wall_seconds":1800,"download_wall_seconds":600,"http_seconds":60,"chunk_bytes":1048576,
        "parent_max_archive_bytes":2147483648,"parent_expanded_bytes":5368709120,"parent_zip_entries":4096,
        "small_json_bytes":16777216,"minimum_free_bytes_before_intake":3221225472,
        "address_space_bytes":2147483648,"collection_wall_seconds":120,"collection_file_limit":256,
        "collection_total_bytes":2147483648,"nonarchive_bytes":16777216},
        "Finite DATA-only bounds changed")
    require(0 < p["artifact"]["bytes"] <= lim["parent_max_archive_bytes"]
            and spec["raw_export"] == {
        "small_input_bytes":1048576,"raw_export_wall_seconds":60,
        "raw_export_stream_max_bytes":1048576,"raw_export_max_files":3,
        "raw_export_chunk_bytes":12288,"console_max_bytes":2097152,
        "receipt_max_bytes":131072,"aggregate_raw_bytes":557382},
        "Exact bounded three-file export contract changed")
    budget = spec["output_budget"]
    require(budget["payload_upper_bound_bytes"] == p["artifact"]["bytes"]+lim["nonarchive_bytes"]
            and budget["archive_envelope_upper_bound_bytes"] ==
                budget["payload_upper_bound_bytes"]+budget["output_binding_upper_bound_bytes"]+
                budget["zip_envelope_allowance_bytes"]
            and budget["payload_upper_bound_bytes"] <= lim["collection_total_bytes"]
            and budget["archive_envelope_upper_bound_bytes"] < budget["maximum_archive_bytes"] == 2147483648,
            "Finite output envelope is inconsistent")
    return spec,raw

def validate_authorities(spec,workspace):
    producer_spec,_ = saved_source(spec,workspace,"producer_spec")
    admission,admission_raw = saved_source(spec,workspace,"admission")
    projection,projection_raw = saved_source(spec,workspace,"projection")
    peer,_ = saved_source(spec,workspace,"independent_admission")
    custody,_ = saved_source(spec,workspace,"outer_custody")
    p,prod,t = spec["parent"],spec["producer"],spec["target"]
    execution = {k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt","terminal_outcome")}
    require(execution == {
        "source_commit":"932d0b895dee90dacce4bcde534234b811170319",
        "base_commit":"f23aaacaea6bde65cc1266ce43a97f7c4d557179",
        "run_id":52185264720,"job_id":161371977426,"attempt":1,"terminal_outcome":"SUCCESS"},
        "Wrong historical A0 execution")
    require(admission["schema"] == "p196-root179-a0-consumer25-two-endpoint-adoption-v1"
            and admission["status"] == "ROOT_ADMITTED_TWO_FULL_ENDPOINTS_AFTER_GENUINE_NATIVE_AND_INDEPENDENT_REVIEW"
            and admission["execution"] == execution and admission["endpoint_arguments"] == [13,12]
            and admission["official_replay_same_object"] is True
            and admission["accepted_dependency_native_calls"] == admission["compiler_version_processes"] == 0,
            "Wrong exact historical two-endpoint A0 admission")
    require(peer["schema"] == "p196-a0-consumer25-independent-final-admission-v1"
            and peer["status"] == "INDEPENDENT_ADMITTED_A0_CONSUMER25_TWO_FULL_ENDPOINTS"
            and peer["execution"] == execution and peer["actual_checks"] == 9605
            and peer["decision"]["full_argument_counts"] == [13,12]
            and peer["official_replay_same_object"] is True,
            "Wrong original independent A0 admission")
    expected_record(admission["independent_admission"],spec["fixed_files"]["independent_admission"]["record"],
                    "Root-bound independent admission")
    expected_record(admission["reusable_context"],spec["fixed_files"]["projection"]["record"],
                    "Root-bound complete reusable context")
    expected_record(peer["reusable_context_record"],spec["fixed_files"]["projection"]["record"],
                    "Peer-bound complete reusable context")
    require(projection["schema"] == "p196-a0-consumer25-independent-reusable-context-v1"
            and projection["status"] == "SCOPED_INDEPENDENT_ACCEPTED_CONTEXT40_OBJECTS81_FILES_WORKER_AUTHENTICATED"
            and projection["execution"] == execution
            and projection["reusable_counts"] == admission["reusable_counts"] == {"objects":40,"files":81}
            and len(projection["reusable_context"]) == len(projection["complete_original_final_epoch"]) == 81
            and set(projection["reusable_context"]) == set(projection["complete_original_final_epoch"])
            and sum(name.endswith(".olean") for name in projection["reusable_context"]) == 40,
            "Wrong complete accepted A0 context")
    for key in ("source","object"):
        admitted = admission["source" if key == "source" else "selected_object"]
        expected_record(admitted,t[key],"Root-admitted "+key)
        expected_record(peer["selected_"+key],t[key],"Peer-admitted "+key)
        expected_record(projection["selected_"+key],t[key],"Reusable selected "+key)
        relative = t[key+"_path"]
        expected_record(projected(projection["reusable_context"][relative]),t[key],"Accepted original "+relative)
        expected_record(projected(projection["complete_original_final_epoch"][relative]),t[key],
                        "Complete original epoch "+relative)
    require(projection["current_output_artifact"] == peer["current_output_artifact"] == p["artifact"],
            "Historical context and peer must bind the same original output")
    expected_record(projection["current_complete_binding_record"],p["primary_binding_record"],"Context output binding")
    expected_record(peer["current_complete_binding_record"],p["primary_binding_record"],"Peer output binding")
    selected = spec["fixed_files"]["selected_source"]
    _,source_raw = file_record(workspace/safe_relative(selected["path"]),t["source"]["bytes"],True)
    expected_record(identity(source_raw),t["source"],"Literal selected source")
    require(custody["schema"] == "p196-a0-consumer25-runtime408-actual-host-review-v1"
            and custody["status"] == "MATCHED_CURRENT_A0_CONSUMER25_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION"
            and custody["execution"] == execution and custody["complete_custody"] is True
            and custody["current_primary_artifact"] == p["artifact"]
            and custody["source_counts"] == {"supplied":48,"preflight":51,"runtime":52}
            and custody["native_raw_count"] == 24 and custody["separate_original_count"] == 2
            and custody["observed_request_counts"] ==
                {"current_job_metadata_requests":1,"parent_archive_endpoint_requests":1,"parent_storage_transfers":1},
            "Wrong saved original output custody authority")
    expected_record(custody["current_complete_binding_record"],p["primary_binding_record"],"Original output binding")
    for role,key in (("producer_source","host_source"),("producer_spec","host_spec"),("producer_workflow","host_workflow")):
        expected_record(custody["selected"][key],spec["fixed_files"][role]["record"],"Exact producer "+role)
    require(prod["host"] == spec["fixed_files"]["producer_source"]["record"]
            and prod["spec"] == spec["fixed_files"]["producer_spec"]["record"]
            and prod["workflow_record"] == spec["fixed_files"]["producer_workflow"]["record"]
            and prod["workflow_descriptor"] == producer_spec["workflow"]
            and prod["paths"] == producer_spec["paths"]
            and prod["source_records"] == {
                **{row["path"]:projected(row) for row in producer_spec["source_files"]},
                producer_spec["workflow"]["controller_path"]:prod["host"],
                producer_spec["workflow"]["spec_path"]:prod["spec"],
                producer_spec["workflow"]["inactive_path"]:prod["workflow_record"]}
            and prod["source_records"] == custody["selected_source_records"]
            and len(prod["source_records"]) == prod["source_preflight_count"] == 51,
            "Exact original producer source closure differs")
    require(prod["context_prefix"] == "child/context/" and prod["native_evidence_prefix"] == "child/evidence/"
            and prod["source_snapshot_prefix"] == "source/"
            and prod["source_snapshot_projection"] == "PRESERVE_REPOSITORY_RELATIVE_PATH",
            "The genuine producer preserves repository-relative source snapshot paths")
    return {"admission":admission,"projection":projection,"independent_admission":peer,"outer_custody":custody,
            "producer_spec":producer_spec,"admission_raw":admission_raw,"projection_raw":projection_raw}

def root_document(pin,label,encoded):
    require(type(pin) is str and re.fullmatch("[0-9a-f]{40}",pin),"Unbound Root "+label)
    require(type(encoded) is str and 0 < len(encoded) <= 21848 and encoded.isascii(),
            "Unbound or oversized inline Root "+label)
    try:
        raw = base64.b64decode(encoded,validate=True)
    except Exception:
        raise RuntimeError("Malformed inline Root "+label) from None
    require(0 < len(raw) <= 16384 and base64.b64encode(raw).decode("ascii") == encoded,
            "Noncanonical or oversized inline Root "+label)
    record = identity(raw)
    require(record["computed_git_blob"] == pin,"Wrong exact Root "+label+" bytes")
    def unique(pairs):
        value = {}
        for key,item in pairs:
            require(key not in value,"Duplicate key in inline Root "+label)
            value[key] = item
        return value
    def exact_integer(token):
        require(len(token) <= 17 and re.fullmatch(r"(?:0|-?[1-9][0-9]*)",token),
                "Noncanonical integer in inline Root "+label)
        value = int(token)
        require(abs(value) <= 9007199254740991,"Unsafe integer in inline Root "+label)
        return value
    def reject_numeric(token):
        raise RuntimeError("Fractional, exponent or non-finite number in inline Root "+label)
    value = json.loads(raw.decode("utf-8",errors="strict"),object_pairs_hook=unique,
                       parse_int=exact_integer,parse_float=reject_numeric,parse_constant=reject_numeric)
    require(type(value) is dict,"Expected inline Root object: "+label)
    return value,record

def source_preflight(spec,raw):
    workspace = root_directory(os.environ["GITHUB_WORKSPACE"])
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace/safe_relative(w["packet_directory"]),"Wrong DATA-only source directory")
    source = h.current_environment(spec)
    require(source["source_commit"] != spec["parent"]["source_commit"],"Parent/current execution conflation")
    activation,_,activation_record = read_json(workspace/safe_relative(w["activation_path"]),65536)
    fields = {"schema","state","repository","branch","workflow_name","job_key","job_name",
              "workflow_path","workflow_git_blob","spec_git_blob","controller_git_blob",
              "parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance",
              "root_document_bodies"}
    require(set(activation) == fields
            and activation["schema"] == "p196-a0-original5971-data-activation-v1"
            and activation["state"] == "ROOT_BOUND_SINGLE_DATA_ONLY_A0_5971_EXTRACTION",
            "Inactive DATA-only extraction; no requests authorized")
    for key in ("base_commit","root_host_review","fresh_carrier_clearance"):
        require(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}",activation[key]),
                "Unbound exact clean base, source review or first-intake clearance")
    delivery = activation["root_document_bodies"]
    require(type(delivery) is dict and set(delivery) == {"root_host_review","fresh_carrier_clearance"},
            "Exactly two inline Root document bodies are required")
    values = {"repository":spec["repository"],"branch":spec["branch"],"workflow_name":w["name"],
              "job_key":w["job_key"],"job_name":w["job_name"],"workflow_path":w["active_path"],
              "spec_git_blob":SPEC_GIT,"parent_artifact_id":spec["parent"]["artifact"]["id"]}
    require(all(activation[k] == v for k,v in values.items()),"Wrong DATA-only activation")
    own,own_raw = file_record(HERE/"a0_original_data.py",256*1024,True)
    require(own["computed_git_blob"] == activation["controller_git_blob"],"Changed selected data controller")
    ast.parse(own_raw.decode("utf-8"),filename="a0_original_data.py")
    wr,inactive = file_record(workspace/safe_relative(w["inactive_path"]),256*1024,True)
    ar,active = file_record(workspace/safe_relative(w["active_path"]),256*1024,True)
    require(wr == ar and active == inactive and wr["computed_git_blob"] == activation["workflow_git_blob"],
            "Active DATA workflow differs from the reviewed inactive source")
    require(h.git(workspace,["rev-list","--parents","-n","1","HEAD"]).decode().strip().split() ==
            [source["source_commit"],activation["base_commit"]],"Wrong exact clean base")
    delta = h.git(workspace,["diff","--name-status","-z",activation["base_commit"],source["source_commit"]]).decode().split("\0")
    require(delta[-1] == "" and len(delta) == 5
            and {delta[j+1]:delta[j] for j in (0,2)} == {w["active_path"]:"A",w["activation_path"]:"M"},
            "Exactly two new DATA-only activation paths may change")
    require(h.git(workspace,["status","--porcelain=v1","--untracked-files=all"]) == b"","Dirty DATA-only checkout")
    inactive_value = dict(activation)
    inactive_value.update(state="INACTIVE_SOURCE_ONLY",base_commit=None,root_host_review=None,
                          fresh_carrier_clearance=None,root_document_bodies=None)
    require(json.loads(h.git(workspace,["show",activation["base_commit"]+":"+w["activation_path"]])) == inactive_value,
            "Clean base lacks the exact inactive DATA-only activation")
    records = {w["controller_path"]:own,w["spec_path"]:identity(raw),w["inactive_path"]:wr}
    for row in spec["source_files"]:
        relative = safe_relative(row["path"])
        record,body = file_record(workspace/relative,row["bytes"],True)
        expected_record(record,projected(row),row["path"])
        require(row["path"] not in records,"Duplicate source role")
        if relative.suffix == ".py":
            ast.parse(body.decode("utf-8"),filename=str(relative))
        records[row["path"]] = record
    require(len(records) == spec["source_preflight_count"],"Incomplete source closure")
    for name,record in records.items():
        expected_record(identity(h.git(workspace,["show",activation["base_commit"]+":"+name])),
                        record,"Clean-base original "+name)
    authorities = validate_authorities(spec,workspace)
    review,review_record = root_document(activation["root_host_review"],"DATA-only source review",
                                         delivery["root_host_review"])
    clearance,clearance_record = root_document(activation["fresh_carrier_clearance"],"separate DATA first intake",
                                               delivery["fresh_carrier_clearance"])
    require(review["schema"] == "p196-root179-a0-original5971-data-source-approval-v1"
            and review["status"] == "ROOT_APPROVED_SINGLE_DATA_ONLY_EXTRACTION"
            and review["selected"] == {"controller":own,"spec":identity(raw),"workflow":wr}
            and review["target"] == spec["target"] and review["native_processes"] == 0,
            "Root source approval does not bind this exact data scope")
    require(clearance["schema"] == "p196-root179-a0-original5971-data-first-intake-clearance-v1"
            and clearance["status"] == "FRESH_ORIGINAL_A0_METADATA_CONFIRMED_DATA_INTAKE_UNREQUESTED"
            and clearance["base_commit"] == activation["base_commit"]
            and clearance["parent_artifact"] == spec["parent"]["artifact"]
            and clearance["data_intake_requests"] == 0 and clearance["archive_body_held"] is False
            and clearance["no_closed_log_or_native_replay"] is True,
            "A separately declared first DATA-only intake is required")
    free = shutil.disk_usage(tmp).free
    require(free >= spec["limits"]["minimum_free_bytes_before_intake"],"Insufficient actual free space before DATA intake")
    source.update(base_commit=activation["base_commit"],root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  schema="p196-a0-original5971-data-source-gate-v1",status="EXACT_DATA_ONLY_SOURCE_GATE_PASSED",
                  source_records=records,activation_record=activation_record,root_source_review_record=review_record,
                  first_data_intake_clearance_record=clearance_record,provider_requests_before_source_gate=0,
                  observed_free_bytes_before_intake=free,
                  minimum_free_bytes_before_intake=spec["limits"]["minimum_free_bytes_before_intake"],
                  native_processes=0,runtime_installations=0,project_object_rebuilds=0)
    return workspace,tmp,source,authorities

class A0Original5971Data(h.RemainingFourHost):
    """The transport superclass contributes only read-only ZIP/hash helpers."""
    def __init__(self,spec,raw,workspace,tmp,source,authorities):
        self.spec,self.raw,self.workspace,self.tmp,self.source = spec,raw,workspace,tmp,source
        self.authorities = authorities
        self.producer_spec = authorities["producer_spec"]
        self.started = time.monotonic()
        self.out = tmp/spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(),"Once-only DATA output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","metadata","receipts","source","parentA0","selected"):
            (self.out/name).mkdir(mode=0o700)
        self.counts = {"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,"parent_storage_transfers":0}
        self.event_number = 0
        self.job_id = None
        self.archive_record = None
        self.selected_upload_root = None
        self.parent_inventory_records = {}
        self.current_primary_binding_record = None
        self.parent_selected_records = {}
        self.current_parent_authenticated = False
        self.selected_project_records = {}
        self.failure = None
        self.raw_export_failure = None
        new_json(self.out/"receipts/data-intake.once.json",{
            "schema":"p196-a0-original5971-data-once-only-intent-v1",
            **source,"parent_artifact":spec["parent"]["artifact"],
            "provider_wrapper_requests_allowed":1,"provider_storage_transfers_allowed":1,
            "inner_zip_copies_allowed":0,"native_processes_allowed":0},self.out)
        new_json(self.out/"receipts/source-preflight.json",source,self.out)
        for relative,pin in source["source_records"].items():
            actual,body = file_record(workspace/safe_relative(relative),pin["bytes"],True)
            expected_record(actual,pin,relative)
            new_bytes(self.out/"source"/relative.replace("/","__"),body,self.out,readonly=True)
        self.event("DATA_ONLY_SOURCE_AND_ADMISSION_BOUND_NO_REQUEST_YET")

    def remaining(self):
        left = self.spec["limits"]["prepare_wall_seconds"]-(time.monotonic()-self.started)
        require(left > 0,"DATA-only extraction finite wall budget exhausted")
        return left

    def event(self,state,**extra):
        self.event_number += 1
        return new_json(self.out/("receipts/request-event-"+str(self.event_number).zfill(3)+".json"),{
            **self.source,"schema":"p196-a0-original5971-data-request-event-v1",
            "event":self.event_number,"state":state,**self.counts,
            "historical_archive_endpoint_requests":0,"historical_archive_extractions":0,
            "native_processes":0,"runtime_installations":0,**extra},self.out)

    def current_job(self, token):
        c = self.spec["current_job_metadata"]
        url = c["endpoint_template"].format(run_id=self.source["run_id"])
        require(self.counts["current_job_metadata_requests"] == 0, "Current metadata already requested")
        self.counts["current_job_metadata_requests"] = 1
        self.event("CURRENT_JOB_REQUEST_STARTED")
        partial = self.out / "metadata/current-jobs.original.partial.json"
        fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        response = None
        begin = time.monotonic()
        try:
            response = urllib.request.build_opener(NoRedirect()).open(
                urllib.request.Request(url, headers=self.auth_headers(token)),
                timeout=min(c["timeout_seconds"], self.remaining()))
            require(response.status == 200 and response.geturl() == url, "Wrong current jobs response")
            total = 0
            with os.fdopen(fd, "wb", closefd=False) as out:
                while True:
                    self.remaining()
                    require(time.monotonic() - begin < c["timeout_seconds"], "Current jobs deadline")
                    block = response.read(65536)
                    if not block:
                        break
                    total += len(block)
                    require(total <= c["maximum_bytes"], "Oversized current jobs response")
                    out.write(block)
                out.flush()
                os.fsync(out.fileno())
        finally:
            if response is not None:
                response.close()
            os.close(fd)
        final = self.out / c["raw_receipt_member"]
        partial.chmod(0o444)
        partial.rename(final)
        data, _, rec = read_json(final, c["maximum_bytes"])
        require(type(data) is dict and type(data.get("total_count")) is int
                and data["total_count"] == 1 and type(data.get("jobs")) is list
                and len(data["jobs"]) == 1, "Wrong current job count")
        job = data["jobs"][0]
        require(type(job.get("id")) is int and job["id"] > 0
                and type(job.get("run_id")) is int and job["run_id"] == self.source["run_id"],
                "Wrong numeric current run/job")
        fields = {"head_sha": self.source["source_commit"], "name": self.spec["workflow"]["job_name"],
                  "workflow_name": self.spec["workflow"]["name"], "head_branch": self.spec["branch"],
                  "status": "in_progress"}
        require(all(job.get(k) == v for k, v in fields.items())
                and job.get("url") == "https://api.github.com/repos/" + REPOSITORY +
                    "/actions/jobs/" + str(job["id"]), "Wrong current job/source/workflow")
        self.job_id = job["id"]
        new_json(self.out / "receipts/current-job-binding.json",
                 {**self.source, "schema": "p196-a0-original5971-data-current-job-binding-v1",
                  "job_id": self.job_id, "raw_metadata_record": rec}, self.out)
        self.event("CURRENT_JOB_AUTHENTICATED")

    def response_parent(self, token):
        require(self.job_id is not None, "Current job must be bound before original acquisition")
        require(self.counts["parent_archive_endpoint_requests"] == 0, "Original A0 primary already requested")
        url = "https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/" + \
              str(self.spec["parent"]["artifact"]["id"]) + "/zip"
        self.counts["parent_archive_endpoint_requests"] = 1
        self.event("ORIGINAL_A0_PRIMARY_DATA_DIRECT_REQUEST_STARTED")
        location = None
        try:
            response = urllib.request.build_opener(NoRedirect()).open(
                urllib.request.Request(url, headers=self.auth_headers(token)),
                timeout=min(self.spec["limits"]["http_seconds"], self.remaining()))
        except urllib.error.HTTPError as error:
            try:
                require(error.code == 302, "Original A0 primary endpoint did not return one exact redirect")
                location = error.headers.get("Location")
            finally:
                error.close()
        else:
            response.close()
            raise RuntimeError("Original A0 primary endpoint unexpectedly returned a direct body")
        require(type(location) is str, "Missing original A0 primary redirect")
        parts = urllib.parse.urlsplit(location)
        require(parts.scheme == "https" and parts.hostname is not None
                and parts.username is None and parts.password is None and parts.port in (None, 443)
                and (parts.hostname.endswith(".blob.core.windows.net")
                     or parts.hostname.endswith(".githubusercontent.com")
                     or parts.hostname.endswith(".amazonaws.com")), "Unsafe storage redirect")
        require(self.counts["parent_storage_transfers"] == 0, "Storage transfer already attempted")
        self.counts["parent_storage_transfers"] = 1
        self.event("ORIGINAL_A0_PRIMARY_DATA_STORAGE_TRANSFER_STARTED")
        # Neither the signed URL nor the bearer token is recorded; storage gets no bearer.
        response = urllib.request.build_opener(NoRedirect()).open(
            urllib.request.Request(location, headers={"User-Agent": "p196-a0-original5971-data"}),
            timeout=min(self.spec["limits"]["http_seconds"], self.remaining()))
        if response.status != 200:
            response.close()
            raise RuntimeError("Original A0 primary storage transfer failed")
        return response

    def acquire(self, token):
        art = self.spec["parent"]["artifact"]
        partial = self.out / self.spec["paths"]["partial"]
        final = self.out / self.spec["paths"]["archive"]
        require(not partial.exists() and not final.exists(), "Prior original A0 primary custody exists")
        fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        response = None
        total = 0
        digest = hashlib.sha256()
        begin = time.monotonic()
        try:
            response = self.response_parent(token)
            length = response.headers.get("Content-Length")
            require(length is None or (re.fullmatch("[0-9]+", length) and int(length) == art["bytes"]),
                    "Wrong original A0 primary Content-Length")
            with os.fdopen(fd, "wb", closefd=False) as out:
                while True:
                    self.remaining()
                    require(time.monotonic() - begin < self.spec["limits"]["download_wall_seconds"],
                            "Original A0 primary download deadline")
                    block = response.read(self.spec["limits"]["chunk_bytes"])
                    if not block:
                        break
                    total += len(block)
                    require(total <= art["bytes"], "Original A0 primary exceeds exact bytes")
                    out.write(block)
                    digest.update(block)
                out.flush()
                os.fsync(out.fileno())
        finally:
            if response is not None:
                response.close()
            os.close(fd)
        require(total == art["bytes"] and digest.hexdigest() == art["sha256"], "Wrong complete original A0 primary ZIP")
        partial.chmod(0o444)
        partial.rename(final)
        self.archive_record = file_record(final, art["bytes"], tick=self.remaining)
        require(self.archive_record["bytes"] == art["bytes"]
                and self.archive_record["sha256"] == art["sha256"], "Original A0 primary changed after transfer")
        self.event("WHOLE_ORIGINAL_A0_PRIMARY_DATA_AUTHENTICATED")
        return final

    def bounded_json(self,archive,info,expected,maximum,label):
        complete_record(projected(expected),label)
        require(info.file_size == expected["bytes"] <= maximum,"Bounded original JSON size differs: "+label)
        blocks,total = [],0
        with archive.open(info,"r") as source:
            while True:
                self.remaining()
                block = source.read(min(self.spec["limits"]["chunk_bytes"],maximum+1-total))
                if not block:
                    break
                total += len(block)
                require(total <= expected["bytes"],"Original JSON exceeds pinned bytes")
                blocks.append(block)
        raw = b"".join(blocks)
        expected_record(identity(raw),projected(expected),label)
        return original_json(raw,label),raw

    def wrapper_members(self,archive):
        policy = self.spec["primary_intake"]
        physical = self.zip_members(archive,self.spec["limits"]["parent_zip_entries"],
                                     self.spec["limits"]["parent_expanded_bytes"])
        require(len(physical) == policy["expected_regular_files"],"Wrong complete original A0 regular-file count")
        for info in archive.infolist():
            require(info.compress_type in policy["allowed_zip_compression"]
                    and info.header_offset >= 0 and len(info.filename.encode("utf-8")) <= 1024,
                    "Unsupported compression or unbounded original ZIP name/header")
        candidates = []
        for prefix in policy["allowed_upload_roots"]:
            binding_name = prefix+policy["binding_member"]
            if binding_name not in physical or any(not name.startswith(prefix) for name in physical):
                continue
            logical = {name[len(prefix):]:info for name,info in physical.items()}
            if any(not name for name in logical):
                continue
            directories = set()
            for name in physical:
                directories.update(p.as_posix() for p in safe_relative(name).parents if str(p) != ".")
            if any(info.is_dir() and info.filename.rstrip("/") not in directories for info in archive.infolist()):
                continue
            candidates.append((prefix,logical))
        require(len(candidates) == 1,"Original A0 requires one complete namespace mapping; no suffix fallback")
        prefix,members = candidates[0]
        self.selected_upload_root = prefix
        new_json(self.out/"receipts/primary-upload-root.json",{
            "schema":"p196-a0-original5971-data-exact-primary-upload-root-v1",
            "selected_prefix":prefix,"allowed_prefixes":policy["allowed_upload_roots"],
            "logical_to_physical":{name:info.filename for name,info in members.items()},
            "regular_files":len(members),"unlisted_members_allowed":False,"native_acceptance":False},self.out)
        return members

    def authenticate_primary(self,path):
        p,prod = self.spec["parent"],self.spec["producer"]
        target,policy = self.spec["target"],self.spec["primary_intake"]
        require(self.archive_record is not None and self.archive_record["bytes"] == p["artifact"]["bytes"]
                and self.archive_record["sha256"] == p["artifact"]["sha256"],
                "Whole original archive must be authenticated before ZIP inspection")
        with zipfile.ZipFile(path,"r") as archive:
            members = self.wrapper_members(archive)
            binding,binding_raw = self.bounded_json(archive,members[policy["binding_member"]],
                p["primary_binding_record"],p["primary_binding_record"]["bytes"],"Original A0 complete binding")
            self.current_primary_binding_record = new_bytes(self.out/self.spec["paths"]["current_primary_binding"],
                                                             binding_raw,self.out,readonly=True)
            files = binding["files"]
            require(type(files) is dict and len(files) == binding["payload_files"] == p["payload_files"] == 406
                    and set(members) == set(files)|{policy["binding_member"]}
                    and policy["binding_member"] not in files,
                    "Original binding and complete ZIP inventory must form a bijection")
            for name,record in files.items():
                safe_relative(name)
                require(len(name.encode("utf-8")) <= 1024,"Unbounded original logical member")
                complete_record(record,"Original A0 payload "+name)
            payload = sum(record["bytes"] for record in files.values())
            require(payload == binding["payload_bytes"]
                    and payload+p["primary_binding_record"]["bytes"] <= self.spec["limits"]["parent_expanded_bytes"],
                    "Original A0 expanded inventory differs from its finite binding")
            require(binding["schema"] == prod["collection_schema"]
                    and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and binding["source_commit"] == p["source_commit"]
                    and binding["run_id"] == str(p["run_id"]) and binding["attempt"] == str(p["attempt"])
                    and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                    and binding["fallback_upload_paths"] == []
                    and binding["observed_request_counts"] ==
                        {"current_job_metadata_requests":1,"parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                    and binding["relocated"] == {"input":True,"child":True}
                    and binding["whole_current_runtime_artifact_verified"] is True
                    and binding["exact_runtime_archive_verified"] is True
                    and binding["runtime_parent_artifact"] == self.producer_spec["parent"]["artifact"]
                    and binding["runtime_parent_authority_record"] == self.producer_spec["parent"]["authority_record"]
                    and binding["runtime_only_parent_objects_installed"] == 0
                    and binding["data_context_source_object_pairs"] == 39
                    and binding["accepted_sidecars_are_separate_custody"] is True
                    and binding["raw_native_success_count"] == 24 and binding["separate_host_originals"] == 2
                    and binding["collector_native_calls"] == binding["collector_provider_requests"] == 0
                    and binding["native_acceptance_claimed"] is binding["new_global_resolution"] is False
                    and binding["optional_companion_created"] is False
                    and binding["expanded_runtime_upload_required"] is binding["current_primary_zip_created_by_host"] is False,
                    "Original A0 collector schema or complete custody outcome differs")
            expected_record(binding["host_result_record"],files[prod["host_result_member"]],"Original host result pin")
            expected_record(files[prod["paths"]["runtime_zip"]],self.producer_spec["runtime_archive_record"],
                            "Preserved R95 ZIP is authenticated as a leaf only")
            expected_sources = {prod["source_snapshot_prefix"]+name:record
                                for name,record in prod["source_records"].items()}
            require({name for name in files if name.startswith(prod["source_snapshot_prefix"])} == set(expected_sources),
                    "Original producer source namespace is incomplete or contains extra files")
            for name,record in expected_sources.items():
                expected_record(files[name],record,"Exact selected original producer "+name)
            projection = self.authorities["projection"]
            context = {prod["context_prefix"]+name:projected(record)
                       for name,record in projection["reusable_context"].items()}
            require({name for name in files if name.startswith(prod["context_prefix"])} == set(context)
                    and len(context) == 81,"Original accepted40/81 context membership differs")
            for name,record in context.items():
                expected_record(files[name],record,"Original accepted context leaf "+name)
            for name,record in self.authorities["admission"]["original_native_records"].items():
                expected_record(files[prod["native_evidence_prefix"]+name],record,"Historical native original "+name)
            for name,record in self.authorities["admission"]["separate_original_records"].items():
                expected_record(files[name],record,"Historical separate original "+name)
            selections = {policy["selected_members"][key]:("selected/"+target[key+"_path"],target[key])
                          for key in ("source","object")}
            for name,(_,record) in selections.items():
                expected_record(files[name],record,"Exact admitted selected payload "+name)
            # Every listed leaf is streamed and hashed; only the admitted source and object are materialized.
            checked = {}
            for name in sorted(files):
                destination = self.out/selections[name][0] if name in selections else None
                checked[name] = self.stream_member(archive,members[name],files[name],destination)
                if name in selections:
                    relative = selections[name][0]
                    self.selected_project_records[relative] = checked[name]
            require(set(checked) == set(files) and len(self.selected_project_records) == 2,
                    "Incomplete original inventory or admitted pair")
            originals = {}
            for role,member in (("source-preflight",prod["source_preflight_member"]),
                                ("host-result",prod["host_result_member"]),("current-jobs",prod["current_jobs_member"])):
                value,raw = self.bounded_json(archive,members[member],files[member],
                                               self.spec["limits"]["small_json_bytes"],"Original "+role)
                self.parent_selected_records[member] = new_bytes(
                    self.out/("parentA0/"+role+".original.json"),raw,self.out,readonly=True)
                originals[role] = value
            self.validate_primary_originals(originals,files)
            for key in ("source","object"):
                relative = "selected/"+target[key+"_path"]
                expected_record(file_record(self.out/safe_relative(relative),target[key]["bytes"],tick=self.remaining),
                                target[key],"Retained exact admitted "+key)
            expected_record(file_record(path,p["artifact"]["bytes"],tick=self.remaining),self.archive_record,
                            "Whole original A0 custody after streaming")
            self.current_parent_authenticated = True
            self.parent_inventory_records = checked
            new_json(self.out/"receipts/complete-primary-authentication.json",{
                "schema":"p196-a0-original5971-data-complete-primary-authentication-v1",
                "parent_artifact":p["artifact"],"whole_archive_record":self.archive_record,
                "original_binding_record":self.current_primary_binding_record,
                "upload_root":self.selected_upload_root,"payload_files":len(checked),"regular_files":len(members),
                "payload_bytes":payload,"all_payload_identities_authenticated":True,
                "selected_project_records":self.selected_project_records,
                "original_authority_records":{key:self.spec["fixed_files"][key]["record"]
                    for key in ("admission","independent_admission","projection","outer_custody")},
                "parent_original_records":self.parent_selected_records,
                "historical_archive_extractions":0,"physical_inner_archive_copies":0,
                "runtime_installations":0,"native_processes":0,"new_mathematical_credit":0},self.out)
            self.event("COMPLETE_ORIGINAL_A0_INVENTORY_AND_ADMITTED_PAIR_AUTHENTICATED")

    def validate_primary_originals(self,originals,files):
        p,prod = self.spec["parent"],self.spec["producer"]
        five = {k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")}
        pre,host,jobs = originals["source-preflight"],originals["host-result"],originals["current-jobs"]
        require(pre["schema"] == prod["source_preflight_schema"] and pre["status"] == "EXACT_SOURCE_GATE_PASSED"
                and all(pre[k] == p[k] for k in ("source_commit","base_commit","run_id","attempt"))
                and pre["repository"] == self.spec["repository"] and pre["branch"] == self.spec["branch"]
                and pre["workflow_name"] == prod["workflow_descriptor"]["name"]
                and pre["job_key"] == prod["workflow_descriptor"]["job_key"]
                and pre["source_records"] == prod["source_records"]
                and pre["accepted_dependency_native_calls"] == pre["compiler_version_calls"] == 0,
                "Original producer preflight differs from the fixed source/execution")
        require(host["schema"] == prod["host_result_schema"] and all(host[k] == value for k,value in five.items())
                and host["failure"] is host["native_failure"] is None
                and host["component_started"] is host["component_closed"] is True
                and host["parent_runtime_authenticated"] is host["direct117_authenticated"] is True
                and host["request_counts"] ==
                    {"current_job_metadata_requests":1,"parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                and host["accepted_dependency_native_calls"] == host["compiler_version_calls"] ==
                    host["historical_endpoint_requests"] == host["provider_requests_by_component"] == 0,
                "Original completed host execution does not match the admitted A0 pair")
        expected_record(host["component_binding_record"],files[prod["paths"]["component_binding"]],
                        "Original component binding")
        expected_record(host["host_input_validation_record"],files[prod["paths"]["host_input_validation"]],
                        "Original host input validation")
        require(type(jobs.get("total_count")) is int and jobs["total_count"] == 1
                and type(jobs.get("jobs")) is list and len(jobs["jobs"]) == 1,"Original job count differs")
        job = jobs["jobs"][0]
        require(type(job.get("id")) is int and job["id"] == p["job_id"]
                and type(job.get("run_id")) is int and job["run_id"] == p["run_id"]
                and job["head_sha"] == p["source_commit"] and job["head_branch"] == self.spec["branch"]
                and job["name"] == prod["workflow_descriptor"]["job_name"]
                and job["workflow_name"] == prod["workflow_descriptor"]["name"]
                and job["status"] == "in_progress"
                and job["url"] == "https://api.github.com/repos/"+REPOSITORY+"/actions/jobs/"+str(p["job_id"]),
                "Exact original current-job metadata does not bind the historical run/job")

    def finish(self,failure):
        self.failure = failure
        for relative in (self.spec["paths"]["partial"],self.spec["paths"]["archive"]):
            path = self.out/relative
            if path.exists() and not path.is_symlink():
                path.chmod(0o444)
        ok = failure is None and self.current_parent_authenticated
        t,p = self.spec["target"],self.spec["parent"]
        projection = self.authorities["projection"]
        receipt = {
            "schema":"p196-a0-original5971-data-extraction-v1",
            "status":"AUTHENTICATED_ORIGINAL_ADMITTED_SOURCE_AND_OLEAN_DATA_ONLY" if ok else "FAILED_NO_COMPLETE_ORIGINAL_PAIR_EXPORT",
            "current_execution":{**{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},"job_id":self.job_id},
            "parent_execution":{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt","terminal_outcome")},
            "target":t,"original_wrapper_artifact":p["artifact"],"whole_wrapper_record":self.archive_record,
            "primary_binding_record":self.current_primary_binding_record,"selected_upload_root":self.selected_upload_root,
            "object_admission_record":self.spec["fixed_files"]["admission"]["record"],
            "object_admission_peer_record":self.spec["fixed_files"]["independent_admission"]["record"],
            "accepted_projection_record":self.spec["fixed_files"]["projection"]["record"],
            "original_outer_custody_record":self.spec["fixed_files"]["outer_custody"]["record"],
            "original_final_stage_record":projection["original_final_stage_record"],
            "original_selected_epoch_records":{t[k+"_path"]:projection["complete_original_final_epoch"][t[k+"_path"]] for k in ("source","object")},
            "accepted_selected_byte_records":{t[k+"_path"]:projected(projection["reusable_context"][t[k+"_path"]]) for k in ("source","object")},
            "recovered_project_records":self.selected_project_records if ok else {},
            "parent_original_records":self.parent_selected_records,
            "whole_wrapper_authenticated":self.archive_record is not None,
            "full_primary_and_all_leaf_identities_authenticated":self.current_parent_authenticated,
            "complete_pair_authenticated_before_export":ok,
            "expected_original_payload_files":406,"expected_original_regular_files":407,
            "request_counts":dict(self.counts),
            "request_counts_qualification":"Entry intents are recorded before each call; a failed or interrupted call is never claimed as a completed transfer.",
            "whole_wrapper_copies":int((self.out/self.spec["paths"]["archive"]).exists() or (self.out/self.spec["paths"]["partial"]).exists()),
            "physical_inner_archive_copies":0,"historical_archive_extractions":0,
            "runtime_installations":0,"other_project_files_written":0,"project_object_rebuilds":0,
            "native_processes":0,"provider_log_requests":0,"historical_archive_endpoint_requests":0,
            "new_mathematical_credit":0,"ilean_requested":False,"ilean_synthesized":False,
            "original_epoch_qualification":"Complete published original tagged epoch fields are retained; restored physical file epochs are not substituted.",
            "failure":failure,"partial_files_are_diagnostic_only":not ok}
        raw = h.json_bytes(receipt)
        require(len(raw) <= self.spec["raw_export"]["receipt_max_bytes"],"DATA receipt exceeds finite export cap")
        self.data_receipt_record = new_bytes(self.out/"receipts/data-extraction.json",raw,self.out,readonly=True)
        members = (["selected/"+t["source_path"],"selected/"+t["object_path"]] if ok else [])+["receipts/data-extraction.json"]
        aggregate = sum(file_record(self.out/safe_relative(name),self.spec["raw_export"]["small_input_bytes"])["bytes"]
                        for name in members)
        require(aggregate <= self.spec["raw_export"]["aggregate_raw_bytes"],"Aggregate DATA raw-export cap exceeded")
        exporter = x.RawStageExporter(g,self.out,self.spec["raw_export"])
        console = BoundedConsole(sys.stdout,self.spec["raw_export"]["console_max_bytes"])
        try:
            with contextlib.redirect_stdout(console):
                for member in members:
                    require(exporter.required(member) is not None,"Exact existing DATA original is missing")
        except Exception as error:
            self.raw_export_failure = failure_record(error)
        report = {
            "schema":"p196-a0-original5971-data-export-report-v1","expected_members":members,
            "complete_records":exporter.completed,"complete_count":len(exporter.completed),
            "all_expected_files_complete":len(exporter.completed) == len(members) and self.raw_export_failure is None,
            "aggregate_raw_bytes":aggregate,"console_bytes":console.bytes,"console_max_bytes":console.maximum,
            "chunk_bytes":self.spec["raw_export"]["raw_export_chunk_bytes"],
            "export_elapsed_seconds":exporter.spent,"failure":self.raw_export_failure,
            "full_raw_files_remain_in_artifact":True,"native_processes":0,"new_mathematical_credit":0}
        report_record = new_json(self.out/"receipts/data-export-report.json",report,self.out)
        print("A0_ORIGINAL5971_DATA_EXPORT "+json.dumps({
            "schema":report["schema"],"current_source_commit":self.source["source_commit"],
            "run_id":self.source["run_id"],"job_id":self.job_id,"attempt":self.source["attempt"],
            "record":report_record,"data_receipt_record":self.data_receipt_record,
            "complete_count":report["complete_count"],"all_expected_files_complete":report["all_expected_files_complete"],
            "complete_pair_authenticated":ok,"failure":self.raw_export_failure,
            "native_processes":0,"new_mathematical_credit":0},sort_keys=True,separators=(",",":")),flush=True)
        return ok and report["all_expected_files_complete"]

class BoundedConsole:
    def __init__(self,output,maximum):
        self.output,self.maximum,self.bytes = output,maximum,0
    def write(self,text):
        size = len(text.encode("utf-8"))
        require(self.bytes+size <= self.maximum,"Bounded DATA console export exceeded its cap")
        result = self.output.write(text)
        self.bytes += size
        return result
    def flush(self):
        self.output.flush()

def collect(spec):
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = tmp/spec["paths"]["output_directory"]
    require(out.exists() and not out.is_symlink(),"No DATA evidence exists; no receipt is synthesized")
    root_directory(str(out))
    environment = h.current_environment(spec)
    source,_,_ = read_json(out/"receipts/source-preflight.json",1048576)
    require(all(source[k] == environment[k] for k in environment),"Collector source/execution differs")
    new_json(out/"receipts/collection.once.json",{
        "schema":"p196-a0-original5971-data-collection-once-v1",
        "source_commit":environment["source_commit"],"run_id":environment["run_id"],
        "attempt":environment["attempt"],"provider_requests":0,"native_processes":0},out)
    started = time.monotonic()
    def tick():
        require(time.monotonic()-started < spec["limits"]["collection_wall_seconds"],
                "Finite DATA collection deadline exhausted")
    files,errors,total,nonarchive = {},[],0,0
    for directory,dirs,names in os.walk(out,topdown=True,followlinks=False):
        tick()
        for name in dirs:
            path = Path(directory)/name
            require(not path.is_symlink() and stat.S_ISDIR(path.lstat().st_mode),"Unsafe evidence directory")
        for name in sorted(names):
            tick()
            path = Path(directory)/name
            relative = path.relative_to(out).as_posix()
            require(relative != spec["paths"]["binding"],"Prior DATA collection already exists")
            safe_relative(relative)
            try:
                require(len(files) < spec["limits"]["collection_file_limit"],"DATA output file cap")
                record = file_record(path,spec["limits"]["collection_total_bytes"],tick=tick)
                total += record["bytes"]
                if relative not in (spec["paths"]["archive"],spec["paths"]["partial"]):
                    nonarchive += record["bytes"]
                require(total <= spec["limits"]["collection_total_bytes"]
                        and nonarchive <= spec["limits"]["nonarchive_bytes"],"DATA output finite byte envelope exceeded")
                files[relative] = record
                path.chmod(0o444)
            except Exception as error:
                errors.append({"member":relative,"failure":failure_record(error)})
    require(not ((spec["paths"]["archive"] in files) and (spec["paths"]["partial"] in files)),
            "Duplicate whole-wrapper physical custody")
    whole = files.get(spec["paths"]["archive"])
    whole_verified = whole is not None and whole["bytes"] == spec["parent"]["artifact"]["bytes"] \
        and whole["sha256"] == spec["parent"]["artifact"]["sha256"]
    receipt = None
    export = None
    if "receipts/data-extraction.json" in files:
        receipt,_,_ = read_json(out/"receipts/data-extraction.json",spec["raw_export"]["receipt_max_bytes"])
    if "receipts/data-export-report.json" in files:
        export,_,_ = read_json(out/"receipts/data-export-report.json",262144)
    request_counts = receipt["request_counts"] if receipt is not None else None
    status = "COMPLETE_DATA_CUSTODY_INVENTORY" if not errors else "INCOMPLETE_DATA_CUSTODY_INVENTORY"
    binding = {
        "schema":"p196-a0-original5971-data-complete-custody-v1","status":status,
        "source_commit":environment["source_commit"],"base_commit":source["base_commit"],
        "run_id":str(environment["run_id"]),"attempt":str(environment["attempt"]),
        "parent_artifact":spec["parent"]["artifact"],"whole_wrapper_member":spec["paths"]["archive"],
        "whole_wrapper_record":whole,"whole_wrapper_authenticated":whole_verified,
        "files":files,"payload_files":len(files),"total_payload_bytes":total,
        "nonarchive_bytes":nonarchive,"custody_errors":errors,
        "request_counts":request_counts,"request_counts_known":request_counts is not None,
        "data_receipt_record":files.get("receipts/data-extraction.json"),
        "data_export_report_record":files.get("receipts/data-export-report.json"),
        "data_pair_authenticated":receipt is not None and receipt["complete_pair_authenticated_before_export"] is True,
        "three_original_raw_exports_complete":export is not None and export["all_expected_files_complete"] is True
            and export["complete_count"] == 3,
        "physical_inner_archive_copies":0,"runtime_installations":0,"native_processes":0,
        "project_object_rebuilds":0,"ilean_synthesized":False,"new_mathematical_credit":0,
        "current_output_artifact":None,"current_output_metadata_pending":True}
    raw = h.json_bytes(binding)
    require(len(raw) <= 1048576,"DATA output inventory exceeds bound")
    record = new_bytes(out/spec["paths"]["binding"],raw,out,readonly=True)
    print("A0_ORIGINAL5971_DATA_CUSTODY "+json.dumps({
        "schema":binding["schema"],"status":status,"source_commit":environment["source_commit"],
        "run_id":str(environment["run_id"]),"attempt":str(environment["attempt"]),
        "binding_record":record,"payload_files":len(files),"regular_files":len(files)+1,
        "payload_bytes":total,"whole_wrapper_authenticated":whole_verified,
        "data_pair_authenticated":binding["data_pair_authenticated"],
        "three_original_raw_exports_complete":binding["three_original_raw_exports_complete"],
        "custody_errors":len(errors),"request_counts":request_counts,
        "native_processes":0,"physical_inner_archive_copies":0,"new_mathematical_credit":0},
        sort_keys=True,separators=(",",":")),flush=True)
    return 0 if not errors else 1

def main():
    # The bearer is not inherited by read-only Git subprocesses or storage redirects.
    token = os.environ.pop("GH_TOKEN","")
    require(len(sys.argv) == 2 and sys.argv[1] in ("preflight","run","collect"),"Unknown DATA-only command")
    spec,raw = load_spec()
    if sys.argv[1] == "collect":
        token = None
        return collect(spec)
    workspace,tmp,source,authorities = source_preflight(spec,raw)
    print("A0_ORIGINAL5971_DATA_SOURCE "+json.dumps({
        "schema":source["schema"],"status":source["status"],"source_commit":source["source_commit"],
        "base_commit":source["base_commit"],"run_id":source["run_id"],"attempt":source["attempt"],
        "source_files":len(source["source_records"]),"selected_project_files":2,
        "provider_requests_before_source_gate":0,"native_processes":0,
        "observed_free_bytes_before_intake":source["observed_free_bytes_before_intake"],
        "minimum_free_bytes_before_intake":source["minimum_free_bytes_before_intake"]},
        sort_keys=True,separators=(",",":")),flush=True)
    if sys.argv[1] == "preflight":
        token = None
        return 0
    host = A0Original5971Data(spec,raw,workspace,tmp,source,authorities)
    failure = None
    try:
        require(type(token) is str and len(token) >= 20,"Missing scoped actions-read credential")
        host.current_job(token)
        path = host.acquire(token)
        token = None
        host.authenticate_primary(path)
    except Exception as error:
        failure = failure_record(error)
    finally:
        token = None
    try:
        success = host.finish(failure)
    except Exception as error:
        success = False
        close_failure = failure_record(error)
        new_json(host.out/"receipts/data-close-failure.json",{
            "schema":"p196-a0-original5971-data-close-failure-v1","failure":close_failure,
            "earlier_failure":failure,"native_processes":0,"missing_bytes_synthesized":False},host.out)
        if failure is None:
            failure = close_failure
    if not success:
        print("A0_ORIGINAL5971_DATA_FAILURE "+json.dumps({
            "schema":"p196-a0-original5971-data-failure-v1","source_commit":source["source_commit"],
            "run_id":source["run_id"],"job_id":host.job_id,"attempt":source["attempt"],
            "failure":failure,"raw_export_failure":host.raw_export_failure,
            "complete_pair_authenticated":host.current_parent_authenticated,
            "native_processes":0,"new_mathematical_credit":0},
            sort_keys=True,separators=(",",":")),flush=True)
    return 0 if success else 1

if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as error:
        print("A0_ORIGINAL5971_DATA_EARLY_FAILURE "+json.dumps({
            "schema":"p196-a0-original5971-data-early-failure-v1","failure":failure_record(error),
            "no_missing_receipts_synthesized":True,"native_processes":0},
            sort_keys=True,separators=(",",":")),flush=True)
        raise SystemExit(1)
