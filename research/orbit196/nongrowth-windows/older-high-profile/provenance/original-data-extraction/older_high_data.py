#!/usr/bin/env python3
"""DATA ONLY: recover the originally admitted OlderHighAdjacentBounds bytes once."""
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
SPEC_GIT = "dc0db8244c75f69925eca7dbc6ccc1b0e8034561"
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

h = verified_module(HERE/"helpers/custody_transport.py", TRANSPORT, "older_high_data_transport")
g = verified_module(HERE/"helpers/standalone_gate.py", GATE, "older_high_data_file_utilities")
x = verified_module(HERE/"helpers/raw_stage_export.py", EXPORTER, "older_high_data_raw_export")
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
            and spec["schema"] == "p196-older-high-original-data-spec-v1"
            and spec["state"] == "SOURCE_BOUND_DATA_ONLY_PARENT_AND_ADMISSION_FIXED"
            and spec["repository"] == REPOSITORY,"Wrong exact DATA-only specification")
    require(spec["mode"] == "RECOVER_ORIGINAL_ADMITTED_BYTES_NO_NATIVE"
            and spec["project_files"] == 2 and spec["expected_raw_files"] == 3
            and spec["native_processes"] == spec["runtime_installations"] ==
                spec["project_object_rebuilds"] == spec["physical_inner_archive_copies"] == 0
            and spec["whole_wrapper_copies"] == 1,"DATA-only scope changed")
    t = spec["target"]
    require(t["module"] == "P196.Direct196Nongrowth.OlderHighAdjacentBounds"
            and t["source_path"] == "P196/Direct196Nongrowth/OlderHighAdjacentBounds.lean"
            and t["object_path"] == "P196/Direct196Nongrowth/OlderHighAdjacentBounds.olean"
            and t["source"]["computed_git_blob"] == "5ece5e18fa0915dd847742c3da3a0b09e4c48e0a"
            and t["object"]["computed_git_blob"] == "7e968c811e683c33ea26a4c5d7c9d07e1a401acb"
            and t["source"]["bytes"] == 8444 and t["object"]["bytes"] == 1197056,
            "Only the exact admitted source/object pair is authorized")
    for k in ("source","object"):
        complete_record(t[k],"target "+k)
    require(spec["parent"]["artifact"]["id"] == 18004760272
            and spec["parent"]["artifact"]["bytes"] == 634719345
            and spec["parent"]["artifact"]["sha256"] ==
                "fd4dbcb1814da695263cb95f59b4f74372d76a8896c28eb246d10902e124ec89",
            "Wrong separately declared first DATA intake")
    lim = spec["limits"]
    require(lim["prepare_wall_seconds"] == 1800 and lim["download_wall_seconds"] == 600
            and lim["collection_wall_seconds"] == 120 and lim["address_space_bytes"] == 2147483648
            and lim["collection_total_bytes"] == 1073741824
            and lim["collection_file_limit"] == 256 and lim["nonarchive_bytes"] == 16777216,
            "Finite DATA-only bounds changed")
    require(spec["raw_export"] == {
        "small_input_bytes":2097152,"raw_export_wall_seconds":60,
        "raw_export_stream_max_bytes":2097152,"raw_export_max_files":3,
        "raw_export_chunk_bytes":12288,"console_max_bytes":2097152,
        "receipt_max_bytes":131072,"aggregate_raw_bytes":1336572},
        "Exact bounded three-file export contract changed")
    require(spec["output_budget"]["payload_upper_bound_bytes"] <= lim["collection_total_bytes"]
            and spec["output_budget"]["archive_envelope_upper_bound_bytes"] < 1073741824,
            "Finite output envelope is inconsistent")
    return spec,raw

def validate_authorities(spec,workspace):
    parent_spec,_ = saved_source(spec,workspace,"parent_spec")
    producer_spec,_ = saved_source(spec,workspace,"producer_spec")
    compact_authority,_ = saved_source(spec,workspace,"compact_authority")
    admission,admission_raw = saved_source(spec,workspace,"admission")
    projection,projection_raw = saved_source(spec,workspace,"projection")
    require(spec["parent"] == parent_spec["parent"]
            and spec["producer"] == parent_spec["producer"]
            and spec["compact_intake"] == parent_spec["compact_intake"]
            and producer_spec["reusable_compact"] == spec["producer"]["compact"],
            "Exact previously reviewed compact/producer contract changed")
    p,prod = spec["parent"],spec["producer"]
    require(compact_authority["schema"] == "p196-root179-foundation177-reusable-compact-runtime-authority-v1"
            and compact_authority["status"] == "ROOT_OBSERVED_USABLE_FOUNDATION177_COMPACT_RUNTIME_ONLY"
            and compact_authority["execution"] ==
                {k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion")}
            and {k:compact_authority["compact_artifact"][k] for k in ("id","bytes","sha256")} == p["artifact"],
            "Original compact custody authority differs")
    for k in ("creation_record","inner_archive_record","compact_binding_record",
              "primary_binding_record","runtime_retirement_record"):
        expected_record(compact_authority[k],p[k],"Root compact observation "+k)
    require(admission["schema"] == "p196-root179-foundation177-three-module-prefix-admission-v1"
            and admission["status"] == "ROOT_SCOPED_NATIVE_PREFIX_ADMITTED_SEVEN_FULL_ENDPOINTS"
            and admission["original_terminal_conclusion"] == "failure"
            and admission["execution"] == {k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")}
            and projection["schema"] == "p196-actual408-completed-prefix-context-projection-v1"
            and projection["execution"] == admission["execution"],
            "Admitted object must be from the exact failed batch's completed prefix")
    expected_record(admission["accepted_context_projection_record"],
                    spec["fixed_files"]["projection"]["record"],"Root-adopted complete context projection")
    t = spec["target"]
    admitted = admission["accepted_modules"][t["module"]]
    require(admitted["completed_stages"] == ["01-compile","02-replay","03-audit"]
            and len(admitted["endpoints"]) == 5 and admitted["full_explicit_arguments"] == 69,
            "Wrong existing full admission")
    for k in ("source","object"):
        expected_record(admitted[k],t[k],"Admitted "+k)
        relative = t[k+"_path"]
        expected_record(projected(projection["accepted_context"][relative]),t[k],"Accepted original "+relative)
        expected_record(projected(projection["original_stage09_context"][relative]),t[k],"Original epoch "+relative)
    require(projection["original_files"] == 17 and projection["accepted_files"] == 11
            and len(projection["original_stage09_context"]) == 17 and len(projection["accepted_context"]) == 11
            and projection["original_context_mutated"] is False
            and not any(name.endswith(".ilean") for name in projection["original_stage09_context"])
            and not any(name.endswith(".ilean") for name in projection["accepted_context"]),
            "No observed .ilean may be reconstructed")
    selected_source = spec["fixed_files"]["selected_source"]
    _,source_raw = file_record(workspace/safe_relative(selected_source["path"]),t["source"]["bytes"],True)
    expected_record(identity(source_raw),t["source"],"Literal selected source")
    require(prod["source_records"] == {
        **{row["path"]:projected(row) for row in producer_spec["source_files"]},
        producer_spec["workflow"]["controller_path"]:prod["host"],
        producer_spec["workflow"]["spec_path"]:prod["spec"],
        producer_spec["workflow"]["inactive_path"]:prod["workflow_record"]},
        "Exact original producer source closure differs")
    return {"compact_authority":compact_authority,"admission":admission,"projection":projection,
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
            and activation["schema"] == "p196-older-high-original-data-activation-v1"
            and activation["state"] == "ROOT_BOUND_SINGLE_DATA_ONLY_OLDER_HIGH_EXTRACTION",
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
    own,own_raw = file_record(HERE/"older_high_data.py",256*1024,True)
    require(own["computed_git_blob"] == activation["controller_git_blob"],"Changed selected data controller")
    ast.parse(own_raw.decode("utf-8"),filename="older_high_data.py")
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
    require(review["schema"] == "p196-root179-older-high-data-source-approval-v1"
            and review["status"] == "ROOT_APPROVED_SINGLE_DATA_ONLY_EXTRACTION"
            and review["selected"] == {"controller":own,"spec":identity(raw),"workflow":wr}
            and review["target"] == spec["target"] and review["native_processes"] == 0,
            "Root source approval does not bind this exact data scope")
    require(clearance["schema"] == "p196-root179-older-high-data-first-intake-clearance-v1"
            and clearance["status"] == "FRESH_ORIGINAL_COMPACT_METADATA_CONFIRMED_DATA_INTAKE_UNREQUESTED"
            and clearance["base_commit"] == activation["base_commit"]
            and clearance["parent_artifact"] == spec["parent"]["artifact"]
            and clearance["data_intake_requests"] == 0 and clearance["archive_body_held"] is False
            and clearance["no_closed_log_or_native_replay"] is True,
            "A separately declared first DATA-only intake is required")
    free = shutil.disk_usage(tmp).free
    require(free >= spec["limits"]["minimum_free_bytes_before_intake"],"Insufficient actual free space before DATA intake")
    source.update(base_commit=activation["base_commit"],root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  schema="p196-older-high-original-data-source-gate-v1",status="EXACT_DATA_ONLY_SOURCE_GATE_PASSED",
                  source_records=records,activation_record=activation_record,root_source_review_record=review_record,
                  first_data_intake_clearance_record=clearance_record,provider_requests_before_source_gate=0,
                  observed_free_bytes_before_intake=free,
                  minimum_free_bytes_before_intake=spec["limits"]["minimum_free_bytes_before_intake"],
                  native_processes=0,runtime_installations=0,project_object_rebuilds=0)
    return workspace,tmp,source,authorities

class OlderHighOriginalData(h.RemainingFourHost):
    """The transport superclass contributes only read-only ZIP/hash helpers."""
    def __init__(self,spec,raw,workspace,tmp,source,authorities):
        self.spec,self.raw,self.workspace,self.tmp,self.source = spec,raw,workspace,tmp,source
        self.authorities = authorities
        self.authority = authorities["compact_authority"]
        self.producer_spec = authorities["producer_spec"]
        self.started = time.monotonic()
        self.out = tmp/spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(),"Once-only DATA output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","metadata","receipts","source","parent408","selected"):
            (self.out/name).mkdir(mode=0o700)
        self.counts = {"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,"parent_storage_transfers":0}
        self.event_number = 0
        self.job_id = None
        self.archive_record = None
        self.creation_record = None
        self.inner_archive_record = None
        self.compact_binding_record = None
        self.current_primary_binding_record = None
        self.parent_selected_records = {}
        self.current_parent_authenticated = False
        self.selected_project_records = {}
        self.failure = None
        self.raw_export_failure = None
        new_json(self.out/"receipts/data-intake.once.json",{
            "schema":"p196-older-high-data-once-only-intent-v1",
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
            **self.source,"schema":"p196-older-high-original-data-request-event-v1",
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
                 {**self.source, "schema": "p196-older-high-data-current-job-binding-v1",
                  "job_id": self.job_id, "raw_metadata_record": rec}, self.out)
        self.event("CURRENT_JOB_AUTHENTICATED")

    def response_parent(self, token):
        require(self.job_id is not None, "Current job must be bound before original acquisition")
        require(self.counts["parent_archive_endpoint_requests"] == 0, "Original compact already requested")
        url = "https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/" + \
              str(self.spec["parent"]["artifact"]["id"]) + "/zip"
        self.counts["parent_archive_endpoint_requests"] = 1
        self.event("ORIGINAL_COMPACT_DATA_DIRECT_REQUEST_STARTED")
        location = None
        try:
            response = urllib.request.build_opener(NoRedirect()).open(
                urllib.request.Request(url, headers=self.auth_headers(token)),
                timeout=min(self.spec["limits"]["http_seconds"], self.remaining()))
        except urllib.error.HTTPError as error:
            try:
                require(error.code == 302, "Original compact endpoint did not return one exact redirect")
                location = error.headers.get("Location")
            finally:
                error.close()
        else:
            response.close()
            raise RuntimeError("Original compact endpoint unexpectedly returned a direct body")
        require(type(location) is str, "Missing original compact redirect")
        parts = urllib.parse.urlsplit(location)
        require(parts.scheme == "https" and parts.hostname is not None
                and parts.username is None and parts.password is None and parts.port in (None, 443)
                and (parts.hostname.endswith(".blob.core.windows.net")
                     or parts.hostname.endswith(".githubusercontent.com")
                     or parts.hostname.endswith(".amazonaws.com")), "Unsafe storage redirect")
        require(self.counts["parent_storage_transfers"] == 0, "Storage transfer already attempted")
        self.counts["parent_storage_transfers"] = 1
        self.event("ORIGINAL_COMPACT_DATA_STORAGE_TRANSFER_STARTED")
        # Neither the signed URL nor the bearer token is recorded; storage gets no bearer.
        response = urllib.request.build_opener(NoRedirect()).open(
            urllib.request.Request(location, headers={"User-Agent": "p196-older-high-original-data"}),
            timeout=min(self.spec["limits"]["http_seconds"], self.remaining()))
        if response.status != 200:
            response.close()
            raise RuntimeError("Original compact storage transfer failed")
        return response

    def acquire(self, token):
        art = self.spec["parent"]["artifact"]
        partial = self.out / self.spec["paths"]["partial"]
        final = self.out / self.spec["paths"]["archive"]
        require(not partial.exists() and not final.exists(), "Prior original compact custody exists")
        fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        response = None
        total = 0
        digest = hashlib.sha256()
        begin = time.monotonic()
        try:
            response = self.response_parent(token)
            length = response.headers.get("Content-Length")
            require(length is None or (re.fullmatch("[0-9]+", length) and int(length) == art["bytes"]),
                    "Wrong original compact Content-Length")
            with os.fdopen(fd, "wb", closefd=False) as out:
                while True:
                    self.remaining()
                    require(time.monotonic() - begin < self.spec["limits"]["download_wall_seconds"],
                            "Original compact download deadline")
                    block = response.read(self.spec["limits"]["chunk_bytes"])
                    if not block:
                        break
                    total += len(block)
                    require(total <= art["bytes"], "Original compact exceeds exact bytes")
                    out.write(block)
                    digest.update(block)
                out.flush()
                os.fsync(out.fileno())
        finally:
            if response is not None:
                response.close()
            os.close(fd)
        require(total == art["bytes"] and digest.hexdigest() == art["sha256"], "Wrong complete original compact ZIP")
        partial.chmod(0o444)
        partial.rename(final)
        self.archive_record = file_record(final, art["bytes"], tick=self.remaining)
        require(self.archive_record["bytes"] == art["bytes"]
                and self.archive_record["sha256"] == art["sha256"], "Original compact changed after transfer")
        self.event("WHOLE_ORIGINAL_COMPACT_DATA_AUTHENTICATED")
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
        policy = self.spec["compact_intake"]
        physical = self.zip_members(archive,self.spec["limits"]["parent_zip_entries"],
                                     self.spec["limits"]["parent_expanded_bytes"])
        candidates = []
        for prefix in policy["allowed_upload_roots"]:
            names = {prefix+name for name in policy["wrapper_regular_members"]}
            if set(physical) != names:
                continue
            directories = set()
            for name in names:
                directories.update(p.as_posix() for p in safe_relative(name).parents if str(p) != ".")
            if any(info.is_dir() and info.filename.rstrip("/") not in directories for info in archive.infolist()):
                continue
            candidates.append((prefix,{name:physical[prefix+name] for name in policy["wrapper_regular_members"]}))
        require(len(candidates) == 1,"Uploaded compact requires one exact two-file root mapping")
        prefix,members = candidates[0]
        new_json(self.out/"receipts/compact-wrapper-root.json",{
            "schema":"p196-older-high-data-exact-compact-upload-root-v1",
            "selected_prefix":prefix,"allowed_prefixes":policy["allowed_upload_roots"],
            "logical_to_physical":{name:info.filename for name,info in members.items()},
            "regular_files":2,"unlisted_members_allowed":False,"native_acceptance":False},self.out)
        return members


    def authenticate_reusable177(self,path):
        p,prod = self.spec["parent"],self.spec["producer"]
        cfg = prod["compact"]
        target = self.spec["target"]
        with zipfile.ZipFile(path,"r") as outer:
            members = self.wrapper_members(outer)
            creation,creation_raw = self.bounded_json(outer,members[cfg["creation_file"]],
                p["creation_record"],cfg["max_creation_bytes"],"Original compact creation")
            self.creation_record = new_bytes(self.out/self.spec["paths"]["current_creation"],
                                               creation_raw,self.out,readonly=True)
            require(creation["schema"] == cfg["creation_schema"]
                    and creation["status"] == "CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA"
                    and creation["primary_upload_outcome"] == "success"
                    and creation["source_commit"] == p["source_commit"]
                    and creation["run_id"] == str(p["run_id"]) and creation["attempt"] == str(p["attempt"])
                    and creation["created"] is creation["usable_compact"] is True
                    and creation["archive_file"] == cfg["archive_file"] and creation["archive_prefix"] == cfg["archive_prefix"]
                    and creation["archive_record"] == p["inner_archive_record"]
                    and creation["compact_binding_record"] == p["compact_binding_record"]
                    and creation["primary_binding_record"] == p["primary_binding_record"]
                    and creation["runtime_retirement_record"] == p["runtime_retirement_record"]
                    and creation["zip_roundtrip_all_member_bytes_verified"] is True
                    and creation["whole_parent_preserved_in_primary"] is True
                    and creation["primary_mutated"] is creation["native_verdict_changed"] is False
                    and creation["current_primary_artifact"] is creation["compact_artifact"] is None
                    and creation["current_artifact_metadata_binding_pending"] is True
                    and creation["creation_only_upload_allowed"] is True
                    and creation["completed_prefix_requires_separate_root_and_peer_admission"] is True
                    and creation["failure"] is None
                    and all(creation[k] == 0 for k in ("whole_parent_members_selected","new_mathematical_credit",
                        "provider_requests","native_processes","historical_archive_extractions","missing_bytes_synthesized")),
                    "Creation-only, failed or omitted compacts cannot supply the admitted object")
            marker = self.authority["compact_marker_observation"]
            for key in ("schema","status","source_commit","run_id","attempt","archive_record",
                        "compact_binding_record","primary_binding_record","created","usable_compact","selected_files",
                        "selected_payload_bytes","selected_completed_prefix_modules","runtime_retirement_record",
                        "creation_only_upload_allowed","current_artifact_metadata_binding_pending",
                        "whole_parent_members_selected","native_verdict_changed","new_mathematical_credit","failure"):
                require(creation[key] == marker[key],"Creation/Root original marker differs: "+key)
            self.inner_archive_record = self.stream_member(outer,members[cfg["archive_file"]],p["inner_archive_record"])
            require(members[cfg["archive_file"]].compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),
                    "Unsupported wrapper compression")
            with outer.open(members[cfg["archive_file"]],"r") as stream:
                view = h.TimedSeekReader(stream,p["inner_archive_record"]["bytes"],self.remaining)
                with zipfile.ZipFile(view,"r") as inner:
                    physical = self.zip_members(inner,self.spec["compact_intake"]["inner_entries"],
                                                cfg["max_payload_bytes"]+cfg["max_manifest_bytes"])
                    require(all(info.compress_type == zipfile.ZIP_STORED for info in physical.values()),
                            "The exact inner writer stores each leaf")
                    binding_name = cfg["archive_prefix"]+cfg["binding_member"]
                    require(binding_name in physical,"Missing exact compact binding")
                    binding,binding_raw = self.bounded_json(inner,physical[binding_name],
                        p["compact_binding_record"],cfg["max_manifest_bytes"],"Original compact binding")
                    self.compact_binding_record = new_bytes(self.out/self.spec["paths"]["current_compact_binding"],
                                                             binding_raw,self.out,readonly=True)
                    files = binding["files"]
                    require(type(files) is dict and 0 < len(files) <= cfg["max_selected_files"]
                            and binding["selected_files"] == len(files)
                            and set(physical) == {cfg["archive_prefix"]+name for name in files}|{binding_name},
                            "Exact compact file/member bijection is required")
                    for name,record in files.items():
                        safe_relative(name)
                        require(len(name.encode("utf-8")) <= 1024,"Oversized logical member name")
                        complete_record(record,"Compact member "+name)
                    for info in inner.infolist():
                        require(info.filename.startswith(cfg["archive_prefix"])
                                or info.is_dir() and info.filename.rstrip("/") == cfg["archive_prefix"].rstrip("/"),
                                "Inner member escaped the exact root")
                    payload = sum(row["bytes"] for row in files.values())
                    require(payload == binding["selected_payload_bytes"] == creation["selected_payload_bytes"]
                            and len(files) == creation["selected_files"] and payload <= cfg["max_payload_bytes"],
                            "Complete inner counts or payload bytes differ")
                    selected = {
                        cfg["primary_binding_member"]:self.spec["paths"]["current_primary_binding"],
                        "receipts/source-preflight.json":"parent408/source-preflight.original.json",
                        self.producer_spec["runtime_retirement"]["receipt"]:"parent408/runtime-retirement.original.json",
                        "metadata/current-jobs.original.json":"parent408/current-jobs.original.json"}
                    for role in ("source","object"):
                        relative = target[role+"_path"]
                        member = prod["current_context_prefix"]+relative
                        require(member in files,"Admitted original context leaf is absent")
                        expected_record(files[member],target[role],"Exact admitted compact "+role)
                        selected[member] = "selected/"+relative
                    object_member = prod["current_context_prefix"]+target["object_path"]
                    require(object_member in binding["accepted_object_members"]
                            and target["module"] in binding["worker_completed_prefix_modules"],
                            "Compact does not identify the admitted object as completed-prefix custody")
                    expected_record(projected(binding["accepted_object_members"][object_member]),
                                    target["object"],"Original compact admitted object membership")
                    require(prod["current_context_prefix"]+target["object_path"][:-6]+".ilean" not in files,
                            "No unobserved selected-module .ilean is allowed")
                    require(set(selected) <= set(files),"Missing exact original provenance")
                    expected_record(files[cfg["primary_binding_member"]],p["primary_binding_record"],"Primary binding")
                    expected_record(files[self.producer_spec["runtime_retirement"]["receipt"]],
                                    p["runtime_retirement_record"],"Runtime retirement provenance only")
                    # Hash every inner leaf; write only the two admitted project leaves and four metadata originals.
                    for name,record in sorted(files.items()):
                        destination = self.out/safe_relative(selected[name]) if name in selected else None
                        actual = self.stream_member(inner,physical[cfg["archive_prefix"]+name],record,destination)
                        if destination is not None:
                            self.parent_selected_records[selected[name]] = actual
                    self.validate_compact_originals(binding,creation,files)
        self.current_primary_binding_record = self.parent_selected_records[self.spec["paths"]["current_primary_binding"]]
        self.selected_project_records = {target[role+"_path"]:self.parent_selected_records["selected/"+target[role+"_path"]]
                                         for role in ("source","object")}
        for role in ("source","object"):
            relative = target[role+"_path"]
            expected_record(self.selected_project_records[relative],target[role],"Recovered admitted "+role)
            expected_record(file_record(self.out/"selected"/safe_relative(relative),target[role]["bytes"],
                                        tick=self.remaining),target[role],"Selected original after full authentication")
        expected_record(file_record(path,p["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"Whole wrapper after all inner checks")
        self.current_parent_authenticated = True
        self.event("WHOLE_WRAPPER_VIRTUAL_INNER_AND_ADMITTED_PAIR_AUTHENTICATED",
                   selected_project_records=self.selected_project_records)

    def validate_compact_originals(self,binding,creation,files):
        p,prod = self.spec["parent"],self.spec["producer"]
        cfg = prod["compact"]
        require(binding["schema"] == cfg["binding_schema"]
                and binding["status"] == "EXACT_SELECTED_REUSABLE_CUSTODY_NOT_NEW_ADMISSION"
                and binding["source_commit"] == p["source_commit"] and binding["base_commit"] == p["base_commit"]
                and binding["run_id"] == str(p["run_id"]) and binding["attempt"] == str(p["attempt"])
                and binding["primary_binding_record"] == p["primary_binding_record"]
                and binding["primary_binding_member"] == cfg["primary_binding_member"]
                and binding["runtime_archive_member"] == prod["current_runtime_member"]
                and binding["runtime_archive_record"] == self.producer_spec["runtime_archive_record"]
                and binding["runtime_manifest_sha256"] == self.producer_spec["runtime"]["manifest_sha256"]
                and binding["runtime_regular_file_count"] == 4672
                and binding["runtime_retirement_record"] == p["runtime_retirement_record"]
                and binding["native_controller_record"] == prod["native_controller"]
                and binding["native_scope_record"] == prod["native_scope"]
                and binding["native_counts"] == prod["native_counts"]
                and binding["current_parent_artifact"] == self.producer_spec["parent"]["artifact"]
                and binding["current_parent_root_adoption_record"] == self.producer_spec["parent"]["runtime_authority_record"]
                and binding["current_parent_independent_review_record"] == self.producer_spec["parent"]["independent_review_record"],
                "Compact binding differs from the exact executed producer")
        require(binding["historical_contexts_are_separate_custody_only"] is True
                and binding["whole_parent_preserved_in_primary"] is True
                and binding["primary_upload_step_success_observed"] is True
                and binding["current_primary_artifact"] is binding["compact_artifact"] is None
                and binding["current_artifact_metadata_binding_pending"] is True
                and binding["primary_mutated"] is binding["partial_prefix_is_batch_success"] is False
                and binding["completed_prefix_requires_separate_root_and_peer_admission"] is True
                and all(binding[k] == 0 for k in ("whole_parent_members_selected","provider_requests",
                    "native_processes","historical_archive_extractions","missing_bytes_synthesized","new_mathematical_credit")),
                "Compact custody cannot imply new mathematical or historical-archive authentication")
        require(binding["worker_completed_prefix_modules"] == creation["selected_completed_prefix_modules"]
                and binding["excluded_unaccepted_object_records"] == creation["excluded_unaccepted_object_records"]
                and binding["accepted403_context"] == self.producer_spec["parent_context_custody"]["accepted403"]
                and binding["accepted399_context"] == self.producer_spec["parent_context_custody"]["accepted399"],
                "Compact retained worker or historical custody observation changed")
        for name,record in binding["accepted_object_members"].items():
            require(name in files,"Worker object not present in compact")
            expected_record(files[name],record,"Worker object custody only")
        require(not set(binding["excluded_unaccepted_object_records"]) & set(files),
                "Unaccepted object was not excluded from compact")
        def saved(member,expected):
            actual,raw = file_record(self.out/safe_relative(member),expected["bytes"],True,tick=self.remaining)
            expected_record(actual,expected,"Original parent "+member)
            return original_json(raw,member)
        primary = saved(self.spec["paths"]["current_primary_binding"],p["primary_binding_record"])
        require(primary["schema"] == prod["primary_schema"] and primary["status"] == "COMPLETE_OUTPUT_INVENTORY"
                and primary["source_commit"] == p["source_commit"]
                and primary["run_id"] == str(p["run_id"]) and primary["attempt"] == str(p["attempt"])
                and not primary["custody_errors"] and not primary["unverified_diagnostic_files"]
                and not primary["fallback_upload_paths"]
                and primary["whole_current403_verified"] is True
                and primary["exact_runtime_archive_verified"] is True
                and primary["whole_current403_member"] == self.producer_spec["paths"]["archive"]
                and primary["current403_parent_artifact"] == self.producer_spec["parent"]["artifact"]
                and primary["request_counts"] == {"current_job_metadata_requests":1,
                    "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                and primary["request_counts_known"] is True
                and primary["foundation_input_objects_supplied"] == 1
                and primary["foundation_input_files_supplied"] == 2
                and primary["direct_input_file_count"] == 3
                and primary["other_parent_project_objects_installed"] == 0,
                "Original primary custody does not match the compact producer")
        primary_files = primary["files"]
        require(type(primary_files) is dict,"Missing original primary inventory")
        for name,record in files.items():
            if name == cfg["primary_binding_member"]:
                continue
            require(name in primary_files,"Compact selected a leaf absent from the original primary inventory")
            expected_record(record,projected(primary_files[name]),"Compact/primary byte join "+name)
        source_member = "receipts/source-preflight.json"
        source = saved("parent408/source-preflight.original.json",files[source_member])
        expected_record(files[source_member],binding["source_preflight_record"],"Original parent source receipt")
        require(source["schema"] == "p196-foundation177-relaxed-witness-current403-source-gate-v1"
                and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and source["source_commit"] == p["source_commit"] and source["base_commit"] == p["base_commit"]
                and source["run_id"] == p["run_id"] and source["attempt"] == p["attempt"]
                and source["source_records"] == prod["source_records"],
                "Complete exact47 parent source closure differs")
        for relative,record in prod["source_records"].items():
            member = "source/"+relative.replace("/","__")
            require(member in files,"Missing exact executed parent source byte")
            expected_record(files[member],record,"Original parent source "+relative)
        jobs = saved("parent408/current-jobs.original.json",files["metadata/current-jobs.original.json"])
        require(jobs["total_count"] == 1 and type(jobs["jobs"]) is list and len(jobs["jobs"]) == 1,
                "Original parent job metadata is incomplete")
        job = jobs["jobs"][0]
        require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"]
                and job["head_sha"] == p["source_commit"] and job["status"] == "in_progress"
                and job["name"] == prod["workflow"]["job_name"]
                and job["workflow_name"] == prod["workflow"]["name"],
                "Original parent job does not match Root terminal identity")
        retired = saved("parent408/runtime-retirement.original.json",p["runtime_retirement_record"])
        require(retired["schema"] == self.producer_spec["runtime_retirement"]["schema"]
                and retired["status"] == "VERIFIED_RUNTIME_EXPANSION_RETIRED_ORIGINAL_ZIP_PRESERVED"
                and retired["source_commit"] == p["source_commit"]
                and retired["run_id"] == str(p["run_id"]) and retired["attempt"] == str(p["attempt"])
                and retired["retired"] is True and retired["expanded_regular_files"] == 4672
                and retired["runtime_zip_record"] == self.producer_spec["runtime_archive_record"]
                and retired["whole_current403_removed"] is False
                and retired["native_outputs_removed"] is retired["original_evidence_removed"] is False,
                "Original verified runtime retirement differs")
        envelope = binding["selected_payload_bytes"]+p["compact_binding_record"]["bytes"]+(len(files)+1)*2304+65536
        require(creation["projected_zip_envelope_bytes"] == envelope <= cfg["max_archive_bytes"]
                and type(creation["observed_free_bytes_before"]) is int
                and type(creation["required_free_bytes"]) is int
                and creation["required_free_bytes"] == max(cfg["minimum_free_bytes"],envelope+1073741824)
                and creation["observed_free_bytes_before"] >= creation["required_free_bytes"],
                "Original compact creation size or free-space observation differs")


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
            "schema":"p196-older-high-original-data-extraction-v1",
            "status":"AUTHENTICATED_ORIGINAL_ADMITTED_SOURCE_AND_OLEAN_DATA_ONLY" if ok else "FAILED_NO_COMPLETE_ORIGINAL_PAIR_EXPORT",
            "current_execution":{**{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},"job_id":self.job_id},
            "parent_execution":{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion")},
            "target":t,"original_wrapper_artifact":p["artifact"],"whole_wrapper_record":self.archive_record,
            "inner_archive_record":self.inner_archive_record,"creation_record":self.creation_record,
            "compact_binding_record":self.compact_binding_record,"primary_binding_record":self.current_primary_binding_record,
            "object_admission_record":self.spec["fixed_files"]["admission"]["record"],
            "object_admission_peer_record":self.authorities["admission"]["independent_review_record"],
            "accepted_projection_record":self.spec["fixed_files"]["projection"]["record"],
            "original_stage09_record":projection["original_stage09_record"],
            "original_selected_epoch_records":{t[k+"_path"]:projection["original_stage09_context"][t[k+"_path"]] for k in ("source","object")},
            "accepted_selected_byte_records":{t[k+"_path"]:projected(projection["accepted_context"][t[k+"_path"]]) for k in ("source","object")},
            "recovered_project_records":self.selected_project_records if ok else {},
            "parent_original_records":self.parent_selected_records,
            "whole_wrapper_authenticated":self.archive_record is not None,
            "full_inner_and_all_leaf_identities_authenticated":self.current_parent_authenticated,
            "complete_pair_authenticated_before_export":ok,
            "request_counts":dict(self.counts),"request_counts_qualification":"Entry intents are recorded before each call; a failed or interrupted call is never claimed as a completed transfer.",
            "whole_wrapper_copies":int((self.out/self.spec["paths"]["archive"]).exists() or (self.out/self.spec["paths"]["partial"]).exists()),
            "physical_inner_archive_copies":0,"runtime_installations":0,"other_project_files_written":0,"project_object_rebuilds":0,
            "native_processes":0,"provider_log_requests":0,"historical_archive_endpoint_requests":0,
            "new_mathematical_credit":0,"ilean_observed":False,"ilean_synthesized":False,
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
            "schema":"p196-older-high-original-data-export-report-v1","expected_members":members,
            "complete_records":exporter.completed,"complete_count":len(exporter.completed),
            "all_expected_files_complete":len(exporter.completed) == len(members) and self.raw_export_failure is None,
            "aggregate_raw_bytes":aggregate,"console_bytes":console.bytes,"console_max_bytes":console.maximum,
            "chunk_bytes":self.spec["raw_export"]["raw_export_chunk_bytes"],
            "export_elapsed_seconds":exporter.spent,"failure":self.raw_export_failure,
            "full_raw_files_remain_in_artifact":True,"native_processes":0,"new_mathematical_credit":0}
        report_record = new_json(self.out/"receipts/data-export-report.json",report,self.out)
        print("OLDER_HIGH_DATA_EXPORT "+json.dumps({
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
        "schema":"p196-older-high-data-collection-once-v1",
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
        "schema":"p196-older-high-original-data-complete-custody-v1","status":status,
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
    print("OLDER_HIGH_DATA_CUSTODY "+json.dumps({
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
    print("OLDER_HIGH_DATA_SOURCE "+json.dumps({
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
    host = OlderHighOriginalData(spec,raw,workspace,tmp,source,authorities)
    failure = None
    try:
        require(type(token) is str and len(token) >= 20,"Missing scoped actions-read credential")
        host.current_job(token)
        path = host.acquire(token)
        token = None
        host.authenticate_reusable177(path)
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
            "schema":"p196-older-high-data-close-failure-v1","failure":close_failure,
            "earlier_failure":failure,"native_processes":0,"missing_bytes_synthesized":False},host.out)
        if failure is None:
            failure = close_failure
    if not success:
        print("OLDER_HIGH_DATA_FAILURE "+json.dumps({
            "schema":"p196-older-high-data-failure-v1","source_commit":source["source_commit"],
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
        print("OLDER_HIGH_DATA_EARLY_FAILURE "+json.dumps({
            "schema":"p196-older-high-data-early-failure-v1","failure":failure_record(error),
            "no_missing_receipts_synthesized":True,"native_processes":0},
            sort_keys=True,separators=(",",":")),flush=True)
        raise SystemExit(1)
