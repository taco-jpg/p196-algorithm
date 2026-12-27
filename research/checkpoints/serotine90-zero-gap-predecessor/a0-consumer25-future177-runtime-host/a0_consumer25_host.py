#!/usr/bin/env python3
"""One future Foundation177 reusable runtime carrier; exact39 DATA; one A0 full25 consumer."""
from pathlib import Path
from types import SimpleNamespace
import ast
import base64
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat
import sys
import time
import zipfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
SPEC_GIT = "2fb19c7f721f3754a990e1ed5ab1f4d4fe39f479"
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


h = verified_module(HERE/"helpers/custody_transport.py", TRANSPORT, "a0_exact39_custody_transport")
r95 = verified_module(HERE/"helpers/runtime_bootstrap.py", RUNTIME_HELPER, "a0_exact39_runtime_bootstrap")
require, identity = h.require, h.identity
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json = h.file_record, h.new_bytes, h.new_json
failure_record = h.failure_record
read_json, expected_record = h.read_json, h.expected_record


def pin(value):
    require(type(value) is dict, "Missing byte identity")
    git = value.get("computed_git_blob", value.get("git_blob"))
    require(type(value.get("bytes")) is int and value["bytes"] >= 0
            and type(value.get("sha256")) is str and re.fullmatch("[0-9a-f]{64}", value["sha256"])
            and type(git) is str and re.fullmatch("[0-9a-f]{40}", git),
            "Incomplete byte identity")
    require("computed_git_blob" not in value or "git_blob" not in value
            or value["computed_git_blob"] == value["git_blob"], "Conflicting Git aliases")
    return {"bytes": value["bytes"], "sha256": value["sha256"], "computed_git_blob": git}


projected = pin


def native_pin(value):
    p = pin(value)
    return {"bytes": p["bytes"], "sha256": p["sha256"], "git_blob": p["computed_git_blob"]}


def match(actual, expected, label):
    require(pin(actual) == pin(expected), "Byte identity differs: " + label)
    return pin(actual)


def original_json(raw, label):
    def unique(pairs):
        value = {}
        for key, item in pairs:
            require(key not in value, "Duplicate JSON key: " + label)
            value[key] = item
        return value
    def bad_constant(value):
        raise RuntimeError("Nonfinite JSON constant: " + label)
    value = json.loads(raw.decode("utf-8", errors="strict"),
                       object_pairs_hook=unique, parse_constant=bad_constant)
    require(type(value) is dict, "Expected original JSON object: " + label)
    return value


def read_original(path, expected, maximum):
    record, raw = file_record(path, maximum, True)
    match(record, expected, str(path))
    return original_json(raw, str(path)), raw, pin(record)


def original_wrapper(value, label, maximum):
    require(type(value) is dict and set(value) == {"record", "body"}
            and type(value["body"]) is str, "Missing complete original wrapper: " + label)
    raw = value["body"].encode("utf-8")
    require(len(raw) <= maximum, "Original wrapper exceeds bound: " + label)
    match(identity(raw), value["record"], label)
    return raw


def marker_json(raw, prefix):
    text = raw.decode("utf-8", errors="strict")
    lines = text.splitlines()
    require(len(lines) == 1, "Marker original must contain exactly one complete line")
    line = lines[0]
    timestamp = re.match(r"^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:.]+Z ", line)
    if timestamp:
        line = line[timestamp.end():]
    require(line.startswith(prefix + " "), "Wrong exact marker prefix")
    return original_json(line[len(prefix)+1:].encode("utf-8"), prefix)


def execution(parent):
    return {key: parent[key] for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt")}


def exact_files(root, limit=8192):
    result = set()
    require(root.is_dir() and not root.is_symlink(), "Missing owned regular directory")
    for directory, dirs, names in os.walk(root, followlinks=False):
        for name in dirs + names:
            path = Path(directory)/name
            mode = path.lstat()
            require(not path.is_symlink() and (stat.S_ISDIR(mode.st_mode) or stat.S_ISREG(mode.st_mode)),
                    "Link or special file in owned data tree")
            if stat.S_ISREG(mode.st_mode):
                require(mode.st_nlink == 1, "Hardlinked file in owned data tree")
                result.add(path.relative_to(root).as_posix())
                require(len(result) <= limit, "Owned data file count exceeds bound")
    return result


def load_spec():
    record, raw = file_record(HERE/"host-spec.json", 2*1024*1024, True)
    require(record["computed_git_blob"] == SPEC_GIT, "Wrong exact host specification")
    s = original_json(raw, "host specification")
    require(s["schema"] == "p196-a0-consumer25-future177-runtime-compact-host-spec-v1"
            and s["repository"] == "taco-jpg/p196-algorithm", "Wrong host schema/repository")
    require(s["state"] in ("INACTIVE_SOURCE_ONLY_FUTURE177_RUNTIME_COMPACT_UNBOUND",
                           "ROOT_BOUND_FUTURE177_RUNTIME_COMPACT_FOR_A0_CONSUMER25"),
            "Unexpected source binding state")
    c = s["component"]
    require(c["native_scope"] == {"modules":1,"endpoints":2,"arguments":25,"full_arities":[13,12],
                "stages":3,"accepted_dependency_native_calls":0,"compiler_version_calls":0}
            and c["native_raw_success_count"] == 24
            and c["native_accepted_objects"] == 39 and c["native_initial_files"] == 80
            and c["native_final_objects"] == 40 and c["native_final_files"] == 81,
            "Changed exact A0 native scope")
    require(s["data"]["prevalidation_count"] == 116 and s["data"]["direct_count"] == 117
            and s["data"]["context_files"] == 78 and s["data"]["sidecar_files"] == 38
            and len(s["data"]["parts"]) == 23
            and len(s["data"]["exact_prevalidation_files"]) == 116,
            "Changed exact local DATA contract")
    require(s["runtime"]["regular_file_count"] == 4672
            and len(s["runtime"]["required_original_core"]) == 3
            and s["runtime"]["provider_requests"] == 0, "Changed fixed R95 contract")
    require(c["native_limits"]["aggregate_active_seconds"] == 180
            and c["native_limits"]["sampled_rss_bytes"] == 3*1024**3
            and c["native_limits"]["virtual_memory_bytes"] == 8*1024**3
            and c["native_limits"]["cleanup_wall_seconds"] == 5,
            "Changed original active/RSS/AS/cleanup limits")
    require(s["output"]["primary_only"] is True
            and s["output"]["new177_objects_installed"] == 0
            and s["parent"]["current_native_credit_from177"] == 0, "Broadened carrier use")
    rows = s["source_files"]
    require(len(rows) == s["source_file_count"]
            and len({row["path"] for row in rows}) == len(rows)
            and s["source_preflight_count"] == len(rows)+3, "Source closure count differs")
    for row in rows:
        safe_relative(row["path"])
        pin(row)
    return s, raw


def require_parent(s):
    require(s["implementation_complete"] is True
            and s["state"] == "ROOT_BOUND_FUTURE177_RUNTIME_COMPACT_FOR_A0_CONSUMER25",
            "Inactive: exact future reusable runtime and current source authority remain unbound")
    p = s["parent"]
    for key in ("source_commit", "base_commit"):
        require(type(p[key]) is str and re.fullmatch("[0-9a-f]{40}", p[key]), "Unbound parent " + key)
    for key in ("run_id", "job_id", "primary_payload_files"):
        require(type(p[key]) is int and p[key] > 0, "Unbound parent " + key)
    require(p["attempt"] == 1 and p["archive_requests_before_current_host"] == 0,
            "Parent attempt or original acquisition reservation differs")
    artifact = p["artifact"]
    require(type(artifact) is dict and type(artifact.get("id")) is int and artifact["id"] > 0
            and type(artifact.get("bytes")) is int
            and 0 < artifact["bytes"] <= s["limits"]["parent_max_archive_bytes"]
            and type(artifact.get("sha256")) is str and re.fullmatch("[0-9a-f]{64}",artifact["sha256"])
            and artifact.get("expired") is False
            and artifact.get("name") == "foundation177-relaxed-witness-reusable-"
                    + str(p["run_id"]) + "-" + str(p["attempt"]),
            "No genuine complete usable runtime artifact binding")
    for key in ("creation_record","inner_archive_record","compact_binding_record","primary_binding_record",
                "runtime_retirement_record","runtime_adoption_record","independent_runtime_review_record",
                "authority_record"):
        require(pin(p[key])["bytes"] > 0, "Unbound exact parent record: " + key)
    rows = {row["path"]:pin(row) for row in s["source_files"]}
    require(p["authority_file"] in rows and rows[p["authority_file"]] == pin(p["authority_record"]),
            "Parent authority path is not closed in the selected source map")
    require(not s["pending_source_files"], "Unbound pending source row")
    return p


def validate_parent_authority(s, raw):
    p, cfg = s["parent"], s["parent_authority_contract"]
    a = original_json(raw, "genuine runtime-only parent authority")
    required = {"schema","state","repository","execution","producer","artifact","creation_record",
                "inner_archive_record","compact_binding_record","primary_binding_record",
                "primary_payload_files","runtime_retirement_record","runtime_archive_record",
                "root_runtime_custody_review_record","independent_runtime_custody_review_record",
                "archive_requests_before_current_host","originals","native_acceptance_claimed",
                "accepted_project_objects_installed"}
    require(set(a) == required and a["schema"] == cfg["schema"] and a["state"] == cfg["state"]
            and a["repository"] == s["repository"] and a["execution"] == execution(p)
            and a["artifact"] == p["artifact"] and a["primary_payload_files"] == p["primary_payload_files"],
            "Runtime-only authority source/execution/artifact differs")
    require(a["producer"] == {k:s["producer"][k] for k in ("host","spec","workflow","api")},
            "Runtime-only authority selects a different compact producer")
    for key in ("creation_record","inner_archive_record","compact_binding_record",
                "primary_binding_record","runtime_retirement_record"):
        match(a[key],p[key],"parent authority "+key)
    match(a["runtime_archive_record"],s["runtime_archive_record"],"approved R95 ZIP")
    match(a["root_runtime_custody_review_record"],p["runtime_adoption_record"],"runtime custody Root review")
    match(a["independent_runtime_custody_review_record"],p["independent_runtime_review_record"],
          "runtime custody peer")
    require(a["archive_requests_before_current_host"] == 0 and a["native_acceptance_claimed"] is False
            and a["accepted_project_objects_installed"] == 0
            and set(a["originals"]) == set(cfg["required_originals"]),
            "Runtime custody cannot grant parent proof credit or imply missing originals")
    originals = {key:original_wrapper(value,key,s["limits"]["root_authority_bytes"])
                 for key,value in a["originals"].items()}
    jobs = original_json(originals["jobs"],"original parent terminal jobs")
    require(jobs.get("total_count") == 1 and type(jobs.get("jobs")) is list and len(jobs["jobs"]) == 1,
            "Parent job metadata cardinality differs")
    job = jobs["jobs"][0]
    require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"]
            and job["head_sha"] == p["source_commit"] and job["status"] == "completed"
            and job["workflow_name"] == s["producer"]["workflow_descriptor"]["name"]
            and job["name"] == s["producer"]["workflow_descriptor"]["job_name"],
            "Parent original job/source/workflow differs")
    metadata = original_json(originals["artifacts"],"original parent artifact metadata")
    rows = metadata.get("artifacts") if "artifacts" in metadata else [metadata]
    require(type(rows) is list, "Parent original artifact list missing")
    found = [x for x in rows if x.get("id") == p["artifact"]["id"]]
    require(len(found) == 1, "Parent reusable artifact is absent or duplicate")
    artifact = found[0]
    require(artifact["name"] == p["artifact"]["name"]
            and artifact["size_in_bytes"] == p["artifact"]["bytes"] and artifact["expired"] is False
            and artifact["digest"] == "sha256:"+p["artifact"]["sha256"]
            and artifact["workflow_run"]["id"] == p["run_id"]
            and artifact["workflow_run"]["head_sha"] == p["source_commit"],
            "Parent original artifact does not bind exact runtime-only carrier")
    custody = marker_json(originals["primary_custody_marker"],"FOUNDATION177_CUSTODY")
    compact = marker_json(originals["compact_marker"],s["producer"]["compact_policy"]["marker"])
    match(custody["binding_record"],p["primary_binding_record"],"primary custody marker binding")
    require(custody["status"] == "COMPLETE_OUTPUT_INVENTORY"
            and custody["files"] == p["primary_payload_files"]
            and custody["unverified_files"] == 0 and custody["custody_errors"] == 0
            and custody["whole_current403_verified"] is True
            and custody["exact_runtime_archive_verified"] is True
            and not custody["fallback_upload_paths"], "Parent primary custody is incomplete")
    require(compact["status"] == "CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA"
            and compact["created"] is True and compact["usable_compact"] is True
            and compact["failure"] is None and compact["native_verdict_changed"] is False
            and compact["new_mathematical_credit"] == 0, "No usable complete reusable compact was observed")
    for observed, expected in (("creation_record","creation_record"),("archive_record","inner_archive_record"),
                              ("compact_binding_record","compact_binding_record"),
                              ("primary_binding_record","primary_binding_record"),
                              ("runtime_retirement_record","runtime_retirement_record")):
        match(compact[observed],p[expected],"original compact marker "+observed)
    return a


def source_preflight(s, raw):
    require_parent(s)
    workspace, tmp = root_directory(os.environ["GITHUB_WORKSPACE"]), root_directory(os.environ["RUNNER_TEMP"])
    w, c = s["workflow"], s["component"]
    require(HERE == workspace/safe_relative(w["packet_directory"]), "Wrong fixed host source directory")
    source = h.current_environment(s)
    require(source["source_commit"] != s["parent"]["source_commit"], "Parent/current source conflation")
    activation_record, activation_raw = file_record(workspace/safe_relative(w["activation_path"]),65536,True)
    activation = original_json(activation_raw,"current exact activation")
    keys = {"schema","state","repository","branch","workflow_name","job_key","job_name","workflow_path",
            "workflow_git_blob","spec_git_blob","controller_git_blob","parent_artifact_id",
            "base_commit","root_host_review","fresh_carrier_clearance"}
    require(set(activation) == keys and activation["schema"] == "p196-a0-consumer25-runtime-compact-activation-v1"
            and activation["state"] == "ROOT_BOUND_EXACT39_RUNTIME_FOR_A0_CONSUMER25",
            "Inactive or wrong current activation")
    for key in ("base_commit","root_host_review","fresh_carrier_clearance"):
        require(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}",activation[key]),
                "Unbound current source/adoption/clearance")
    values = {"repository":s["repository"],"branch":s["branch"],"workflow_name":w["name"],
              "job_key":w["job_key"],"job_name":w["job_name"],"workflow_path":w["active_path"],
              "spec_git_blob":SPEC_GIT,"parent_artifact_id":s["parent"]["artifact"]["id"]}
    require(all(activation[k] == v for k,v in values.items()),"Current activation fields differ")
    own, own_raw = file_record(HERE/"a0_consumer25_host.py",256*1024,True)
    wr, inactive = file_record(workspace/safe_relative(w["inactive_path"]),256*1024,True)
    ar, active = file_record(workspace/safe_relative(w["active_path"]),256*1024,True)
    require(own["computed_git_blob"] == activation["controller_git_blob"]
            and wr == ar and inactive == active and wr["computed_git_blob"] == activation["workflow_git_blob"],
            "Selected host/workflow bytes differ")
    require(h.git(workspace,["rev-list","--parents","-n","1","HEAD"]).decode().strip().split() ==
                [source["source_commit"],activation["base_commit"]], "Wrong single clean activation parent")
    delta = h.git(workspace,["diff","--name-status","-z",activation["base_commit"],source["source_commit"]]).decode().split("\0")
    require(delta[-1] == "" and len(delta) == 5
            and {delta[j+1]:delta[j] for j in (0,2)} == {w["active_path"]:"A",w["activation_path"]:"M"},
            "Activation must change exactly two authorized paths")
    require(h.git(workspace,["status","--porcelain=v1","--untracked-files=all"]) == b"", "Dirty selected checkout")
    base_activation = dict(activation)
    base_activation.update(state="INACTIVE_SOURCE_ONLY",base_commit=None,root_host_review=None,fresh_carrier_clearance=None)
    require(original_json(h.git(workspace,["show",activation["base_commit"]+":"+w["activation_path"]]),
                          "base inactive activation") == base_activation, "Wrong inactive base activation")
    records = {w["controller_path"]:pin(own),w["spec_path"]:pin(identity(raw)),w["inactive_path"]:pin(wr)}
    for row in s["source_files"]:
        require(row["path"] not in records,"Duplicate selected source role")
        record, body = file_record(workspace/safe_relative(row["path"]),s["limits"]["source_file_max_bytes"],True)
        match(record,row,row["path"])
        records[row["path"]] = pin(record)
    require(len(records) == s["source_preflight_count"],"Incomplete exact source closure")
    for name,record in records.items():
        match(identity(h.git(workspace,["show",activation["base_commit"]+":"+name],
                             maximum=s["limits"]["source_file_max_bytes"])),record,"base source "+name)
    authority, authority_raw, authority_record = read_original(
        workspace/safe_relative(s["parent"]["authority_file"]),s["parent"]["authority_record"],
        s["limits"]["root_authority_bytes"])
    validate_parent_authority(s,authority_raw)
    producer,_,_ = read_original(workspace/safe_relative(s["producer"]["spec_file"]),
                                s["producer"]["spec"],s["limits"]["small_json_bytes"])
    expected = {row["path"]:pin(row) for row in producer["source_files"]}
    expected.update({producer["workflow"]["controller_path"]:s["producer"]["host"],
                     producer["workflow"]["spec_path"]:s["producer"]["spec"],
                     producer["workflow"]["inactive_path"]:s["producer"]["workflow"]})
    require(expected == s["producer"]["source_records"]
            and producer["workflow"] == s["producer"]["workflow_descriptor"]
            and producer["reusable_compact"] == s["producer"]["compact_policy"],
            "Literal parent writer/source/compact contract differs")
    require(all(producer["runtime"][key] == s["runtime"][key] for key in producer["runtime"])
            and producer["runtime_archive_record"] == s["runtime_archive_record"],
            "Different approved runtime custody")
    api,_,_ = read_original(workspace/safe_relative(c["api_file"]),c["api"],2*1024*1024)
    require(api["schema"] == "p196-a0-consumer25-native-component-interface-v1"
            and api["class_name"] == c["class_name"] and api["binding_keys"] == c["binding_keys"]
            and {k:pin(api["selected"][k]) for k in ("controller","scope","inactive")} ==
                {"controller":c["controller"],"scope":c["scope"],"inactive":c["inactive_binding"]},
            "Wrong exact native API")
    component = verified_module(workspace/safe_relative(c["directory"])/c["module_file"],
                                c["controller"],"a0_exact39_literal_consumer")
    scope, scope_raw = component.load_spec()
    match(identity(scope_raw),c["scope"],"literal native scope")
    require(scope["runtime"] == s["runtime"] and scope["limits"] == c["native_limits"]
            and scope["stage_order"] == c["stage_order"]
            and scope["host_input_validation"] == c["host_validation"],
            "Native runtime, limits, order or host validation contract differs")
    data_map = {"context/"+k:pin(v) for k,v in scope["accepted_context"].items()}
    data_map.update({"sidecars/"+k:pin(v) for k,v in scope["accepted_sidecar_custody"].items()})
    require(data_map == {k:pin(v) for k,v in s["data"]["exact_prevalidation_files"].items()},
            "Exact DATA map differs from frozen native accepted39")
    free = shutil.disk_usage(tmp).free
    require(free >= s["limits"]["minimum_free_bytes_before_intake"],"Insufficient observed free space before intake")
    source.update(schema="p196-a0-consumer25-runtime-compact-source-preflight-v1",
                  status="EXACT_SOURCE_GATE_PASSED",base_commit=activation["base_commit"],
                  root_host_review=activation["root_host_review"],fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  activation_record=pin(activation_record),source_records=records,
                  parent_authority_record=authority_record,observed_free_bytes_before_intake=free,
                  minimum_free_bytes_before_intake=s["limits"]["minimum_free_bytes_before_intake"],
                  accepted_dependency_native_calls=0,compiler_version_calls=0,
                  historical_archive_requests=0,new177_objects_installed=0)
    return workspace,tmp,source,component,scope,scope_raw,authority


class Exact39RuntimeCompactHost(h.RemainingFourHost):
    def __init__(self,s,raw,workspace,tmp,source,component,scope,scope_raw,authority):
        self.spec,self.raw,self.workspace,self.tmp,self.source = s,raw,workspace,tmp,source
        self.component,self.scope,self.scope_raw,self.authority = component,scope,scope_raw,authority
        self.g = component.g
        self.started = time.monotonic()
        self.out = tmp/s["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(),"Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","metadata","receipts","source","runtime-cache","data","parent177"):
            (self.out/name).mkdir(mode=0o700)
        self.inputs = tmp/s["paths"]["inputs_directory"]
        self.runtime = tmp/s["paths"]["runtime_directory"]
        self.counts = {"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,
                       "parent_storage_transfers":0}
        self.event_number = 0
        self.job_id = None
        self.archive_record = None
        self.runtime_archive_record = None
        self.runtime_manifest_record = None
        self.runtime_materialization = None
        self.runtime_inventory = None
        self.creation_record = None
        self.compact_binding_record = None
        self.primary_binding_record = None
        self.runtime_retired = False
        self.parent_authenticated = False
        self.direct_inputs_authenticated = False
        self.input_validation_record = None
        self.component_binding_record = None
        self.binding_export_report = None
        self.component_started = False
        self.component_closed = False
        self.native_failure = None
        self.gate = None
        self.status = "STARTED_NO_NEW_ACCEPTANCE"
        self.custody_files = []
        new_json(self.out/"receipts/source-preflight.json",source,self.out)
        for relative,expected in source["source_records"].items():
            record,body = file_record(workspace/safe_relative(relative),expected["bytes"],True)
            match(record,expected,"selected source "+relative)
            new_bytes(self.out/"source"/safe_relative(relative),body,self.out,readonly=True)
        self.materializer = verified_module(workspace/safe_relative(s["data"]["materializer"]["path"]),
                                           s["data"]["materializer"]["record"],"a0_exact39_literal_data_materializer")
        self.event("SOURCE_AUTHENTICATED_BEFORE_CURRENT_METADATA")

    def remaining(self):
        elapsed = time.monotonic()-self.started
        left = self.spec["limits"]["overall_host_wall_seconds"] - elapsed
        if not self.component_started:
            left = min(left,self.spec["limits"]["prepare_wall_seconds"]-elapsed)
        require(left > 0,"Finite A0 preparation/host wall envelope exhausted")
        return left

    def prepare_remaining(self):
        left = self.spec["limits"]["prepare_wall_seconds"] - (time.monotonic()-self.started)
        require(left > 0,"Finite preparation wall envelope exhausted")
        return min(left,self.remaining())

    def event(self,state,**extra):
        self.remaining()
        self.event_number += 1
        return new_json(self.out/("receipts/request-event-"+str(self.event_number).zfill(3)+".json"),
                        {"schema":"p196-a0-consumer25-runtime-custody-event-v1","state":state,
                         "current_execution":self.current_execution(allow_unbound_job=True),
                         "request_counts":dict(self.counts),**extra},self.out)

    def current_execution(self,allow_unbound_job=False):
        require(allow_unbound_job or (type(self.job_id) is int and self.job_id > 0),"Current job is unbound")
        return {"source_commit":self.source["source_commit"],"base_commit":self.source["base_commit"],
                "run_id":self.source["run_id"],"job_id":self.job_id,"attempt":self.source["attempt"]}

    def safe_zip(self,archive,max_entries,total_limit,allowed):
        members = self.zip_members(archive,max_entries,total_limit)
        for info in archive.infolist():
            require(info.compress_type in allowed,"Unsupported ZIP compression method")
            require(info.header_offset >= 0 and len(info.filename.encode("utf-8")) <= 1024,
                    "ZIP local header or name exceeds bound")
        return members

    def small_member(self,archive,members,name,expected,output=None):
        require(name in members and pin(expected)["bytes"] <= self.spec["limits"]["small_json_bytes"],
                "Missing or unbounded small original member")
        info = members[name]
        require(info.file_size == pin(expected)["bytes"],"Small member declared length differs")
        with archive.open(info,"r") as stream:
            raw = stream.read(pin(expected)["bytes"]+1)
        match(identity(raw),expected,"complete original "+name)
        self.prepare_remaining()
        if output is not None:
            new_bytes(self.out/safe_relative(output),raw,self.out,readonly=True)
        return original_json(raw,name),raw

    def authenticate_parent(self):
        s,p,cfg = self.spec,self.spec["parent"],self.spec["producer"]["compact_policy"]
        outer_path = self.out/s["paths"]["archive"]
        match(file_record(outer_path,p["artifact"]["bytes"],tick=self.prepare_remaining),
              self.archive_record,"whole current runtime artifact before use")
        with zipfile.ZipFile(outer_path,"r") as outer:
            members = self.safe_zip(outer,s["limits"]["parent_zip_entries"],
                                    s["limits"]["parent_expanded_bytes"],(zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED))
            require(set(members) == {cfg["archive_file"],cfg["creation_file"]},
                    "Runtime artifact must contain complete inner ZIP and original creation report")
            creation,creation_raw = self.small_member(outer,members,cfg["creation_file"],
                                                      p["creation_record"],"parent177/compact-creation.original.json")
            require(creation["schema"] == cfg["creation_schema"]
                    and creation["status"] == "CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA"
                    and creation["source_commit"] == p["source_commit"]
                    and creation["run_id"] == str(p["run_id"]) and creation["attempt"] == str(p["attempt"])
                    and creation["created"] is True and creation["usable_compact"] is True
                    and creation["primary_upload_outcome"] == "success"
                    and creation["zip_roundtrip_all_member_bytes_verified"] is True
                    and creation["primary_mutated"] is False
                    and creation["whole_parent_preserved_in_primary"] is True
                    and creation["whole_parent_members_selected"] == 0 and creation["failure"] is None
                    and creation["current_primary_artifact"] is None and creation["compact_artifact"] is None
                    and creation["current_artifact_metadata_binding_pending"] is True
                    and creation["native_verdict_changed"] is False and creation["new_mathematical_credit"] == 0,
                    "Original creation is not a complete runtime compact")
            for key in ("provider_requests","native_processes","historical_archive_extractions","missing_bytes_synthesized"):
                require(creation[key] == 0,"Unexpected operation in original compact creation")
            for observed,expected in (("archive_record","inner_archive_record"),
                                      ("compact_binding_record","compact_binding_record"),
                                      ("primary_binding_record","primary_binding_record"),
                                      ("runtime_retirement_record","runtime_retirement_record")):
                match(creation[observed],p[expected],"original creation "+observed)
            require(creation["archive_file"] == cfg["archive_file"] and creation["archive_prefix"] == cfg["archive_prefix"]
                    and 0 < pin(p["inner_archive_record"])["bytes"] <= cfg["max_archive_bytes"],
                    "Wrong inner archive path or bound")
            self.stream_member(outer,members[cfg["archive_file"]],pin(p["inner_archive_record"]))
            with outer.open(members[cfg["archive_file"]],"r") as stream:
                view = h.TimedSeekReader(stream,pin(p["inner_archive_record"])["bytes"],self.prepare_remaining)
                with zipfile.ZipFile(view,"r") as inner:
                    inner_members = self.safe_zip(inner,s["limits"]["inner_zip_entries"],
                            cfg["max_payload_bytes"]+cfg["max_manifest_bytes"],(zipfile.ZIP_STORED,))
                    prefix = cfg["archive_prefix"]
                    binding_name = prefix+cfg["binding_member"]
                    compact,binding_raw = self.small_member(inner,inner_members,binding_name,
                                         p["compact_binding_record"],"parent177/compact-bindings.original.json")
                    require(compact["schema"] == cfg["binding_schema"]
                            and compact["status"] == "EXACT_SELECTED_REUSABLE_CUSTODY_NOT_NEW_ADMISSION"
                            and compact["source_commit"] == p["source_commit"]
                            and compact["base_commit"] == p["base_commit"]
                            and compact["run_id"] == str(p["run_id"]) and compact["attempt"] == str(p["attempt"]),
                            "Compact execution or schema differs")
                    files = compact["files"]
                    require(type(files) is dict and 0 < len(files) <= cfg["max_selected_files"]
                            and compact["selected_files"] == len(files)
                            and creation["selected_files"] == len(files)
                            and set(inner_members) == {prefix+name for name in files} | {binding_name},
                            "Complete inner ZIP/manifest bijection differs")
                    total = 0
                    for name,expected in files.items():
                        safe_relative(name)
                        total += pin(expected)["bytes"]
                    require(total == compact["selected_payload_bytes"] == creation["selected_payload_bytes"]
                            and total <= cfg["max_payload_bytes"],"Compact byte accounting differs")
                    producer,_ ,_ = read_original(self.workspace/safe_relative(s["producer"]["spec_file"]),
                                                   s["producer"]["spec"],s["limits"]["small_json_bytes"])
                    for key,expected in (("primary_binding_record",p["primary_binding_record"]),
                                         ("runtime_retirement_record",p["runtime_retirement_record"]),
                                         ("runtime_archive_record",s["runtime_archive_record"]),
                                         ("native_controller_record",producer["component"]["controller"]),
                                         ("native_scope_record",producer["component"]["scope"])):
                        match(compact[key],expected,"compact provenance "+key)
                    require(compact["runtime_archive_member"] == s["producer"]["runtime_member"]
                            and compact["runtime_manifest_sha256"] == s["runtime"]["manifest_sha256"]
                            and compact["runtime_regular_file_count"] == 4672
                            and compact["native_counts"] == producer["counts"]
                            and compact["current_parent_artifact"] == producer["parent"]["artifact"]
                            and compact["primary_binding_member"] == cfg["primary_binding_member"],
                            "Compact frozen producer/runtime metadata differs")
                    match(compact["current_parent_root_adoption_record"],producer["parent"]["runtime_authority_record"],
                          "retained producer parent Root authority")
                    match(compact["current_parent_independent_review_record"],producer["parent"]["independent_review_record"],
                          "retained producer parent independent authority")
                    for key in ("historical_contexts_are_separate_custody_only","whole_parent_preserved_in_primary",
                                "primary_upload_step_success_observed","current_artifact_metadata_binding_pending",
                                "completed_prefix_requires_separate_root_and_peer_admission"):
                        require(compact[key] is True,"Missing custody qualification "+key)
                    for key in ("primary_mutated","partial_prefix_is_batch_success"):
                        require(compact[key] is False,"Broadened compact credit")
                    for key in ("whole_parent_members_selected","provider_requests","native_processes",
                                "historical_archive_extractions","missing_bytes_synthesized","new_mathematical_credit"):
                        require(compact[key] == 0,"Unexpected compact operation/credit")
                    require(compact["current_primary_artifact"] is None and compact["compact_artifact"] is None,
                            "Original creation-time metadata fields were rewritten")
                    primary_name = cfg["primary_binding_member"]
                    require(primary_name in files,"Complete original primary binding missing from compact")
                    match(files[primary_name],p["primary_binding_record"],"original primary binding selected identity")
                    primary,primary_raw = self.small_member(inner,inner_members,prefix+primary_name,
                        p["primary_binding_record"],"parent177/primary-artifact-bindings.original.json")
                    require(primary["schema"] == s["producer"]["primary_binding_schema"]
                            and primary["status"] == s["producer"]["primary_binding_status"]
                            and primary["source_commit"] == p["source_commit"]
                            and primary["run_id"] == str(p["run_id"]) and primary["attempt"] == str(p["attempt"])
                            and not primary["custody_errors"] and not primary["unverified_diagnostic_files"]
                            and not primary["fallback_upload_paths"] and primary["whole_current403_verified"] is True
                            and primary["exact_runtime_archive_verified"] is True
                            and primary["foundation_input_objects_supplied"] == 1
                            and primary["foundation_input_files_supplied"] == 2
                            and primary["direct_input_file_count"] == 3
                            and primary["other_parent_project_objects_installed"] == 0
                            and primary["current403_parent_artifact"] == producer["parent"]["artifact"],
                            "Incomplete or different original primary custody")
                    require(type(primary["files"]) is dict and len(primary["files"]) == p["primary_payload_files"],
                            "Primary original inventory cardinality differs")
                    for name,record in files.items():
                        if name != primary_name:
                            require(name in primary["files"],"Selected compact file lacks original primary provenance")
                            match(record,primary["files"][name],"compact-to-primary "+name)
                    source_name = "receipts/source-preflight.json"
                    require(source_name in files,"Original source preflight missing")
                    source,source_raw = self.small_member(inner,inner_members,prefix+source_name,
                        files[source_name],"parent177/source-preflight.original.json")
                    match(identity(source_raw),compact["source_preflight_record"],"compact source-preflight identity")
                    require(source["status"] == "EXACT_SOURCE_GATE_PASSED"
                            and source["source_commit"] == p["source_commit"] and source["base_commit"] == p["base_commit"]
                            and source["run_id"] == p["run_id"] and source["attempt"] == p["attempt"]
                            and source["source_records"] == s["producer"]["source_records"],
                            "Complete literal producer source closure differs")
                    for name,record in s["producer"]["source_records"].items():
                        member = "source/"+name.replace("/","__")
                        require(member in files,"Missing original producer source snapshot")
                        match(files[member],record,"literal producer snapshot "+name)
                    retirement_name = producer["runtime_retirement"]["receipt"]
                    require(retirement_name in files,"Original runtime retirement receipt missing")
                    retirement,retirement_raw = self.small_member(inner,inner_members,prefix+retirement_name,
                         p["runtime_retirement_record"],"parent177/runtime-retirement.original.json")
                    match(files[retirement_name],p["runtime_retirement_record"],"selected retirement")
                    require(retirement["status"] == "VERIFIED_RUNTIME_EXPANSION_RETIRED_ORIGINAL_ZIP_PRESERVED"
                            and retirement["retired"] is True,"Parent runtime was not safely closed and retired")
                    runtime_name = s["producer"]["runtime_member"]
                    require(runtime_name in files,"Approved original R95 ZIP missing")
                    match(files[runtime_name],s["runtime_archive_record"],"selected runtime ZIP")
                    for name,expected in sorted(files.items()):
                        self.prepare_remaining()
                        destination = self.out/s["paths"]["runtime_zip"] if name == runtime_name else None
                        self.stream_member(inner,inner_members[prefix+name],pin(expected),destination)
                    self.runtime_archive_record = file_record(self.out/s["paths"]["runtime_zip"],
                        s["runtime_archive_record"]["bytes"],tick=self.prepare_remaining)
                    match(self.runtime_archive_record,s["runtime_archive_record"],"copied original R95 ZIP")
                    for name,expected in s["producer"]["foundation_context"].items():
                        member = "child/context/"+name
                        require(member in files,"Original reusable Foundation pair missing")
                        match(files[member],expected,"runtime-custody Foundation pair")
                        match(expected,self.scope["accepted_context"][name],"DATA/native Foundation equality")
                    require(compact["accepted403_context"] == producer["parent_context_custody"]["accepted403"]
                            and compact["accepted399_context"] == producer["parent_context_custody"]["accepted399"],
                            "Historical contexts changed in original compact custody")
                    self.parent_selected_map = {name:pin(record) for name,record in files.items()}
                    self.parent_primary_map = {name:pin(record) for name,record in primary["files"].items()}
                    self.compact_binding_record = pin(identity(binding_raw))
                    self.primary_binding_record = pin(identity(primary_raw))
            self.creation_record = pin(identity(creation_raw))
        match(file_record(outer_path,p["artifact"]["bytes"],tick=self.prepare_remaining),
              self.archive_record,"whole runtime artifact after complete inner authentication")
        self.parent_authenticated = True
        new_json(self.out/"receipts/runtime-parent-validation.json",{
            "schema":"p196-a0-consumer25-runtime-parent-validation-v1",
            "status":"WHOLE_WRAPPER_INNER_AND_ALL_MANIFEST_MEMBERS_AUTHENTICATED_RUNTIME_ONLY",
            "current_execution":self.current_execution(),"parent_execution":execution(p),
            "parent_artifact":p["artifact"],"whole_artifact_record":self.archive_record,
            "creation_record":self.creation_record,"inner_archive_record":p["inner_archive_record"],
            "compact_binding_record":self.compact_binding_record,"primary_binding_record":self.primary_binding_record,
            "selected_members":self.parent_selected_map,"selected_member_count":len(self.parent_selected_map),
            "runtime_archive_record":self.runtime_archive_record,"runtime_authority_record":p["authority_record"],
            "inner_archive_materialized":False,"runtime_only_project_objects_installed":0,
            "parent_target_native_acceptance_claimed":False,"provider_request_counts":dict(self.counts),
            "historical_endpoint_requests":0,"native_processes":0},self.out)
        self.event("ALL_RUNTIME_CARRIER_BYTES_AUTHENTICATED_NO_PARENT_PROOF_INSTALL")

    def materialize_runtime(self):
        require(self.parent_authenticated,"Runtime carrier is not completely authenticated")
        s,rt = self.spec,self.spec["runtime"]
        runtime_zip = self.out/s["paths"]["runtime_zip"]
        with zipfile.ZipFile(runtime_zip,"r") as archive:
            members = self.safe_zip(archive,s["limits"]["runtime_zip_members"],
                rt["zip_max_bytes"]+s["limits"]["runtime_manifest_bytes"],(zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED))
            require(rt["manifest_member"] in members and rt["tar_member"] in members,
                    "Exact R95 manifest/tar members missing")
            info = members[rt["manifest_member"]]
            require(info.file_size <= s["limits"]["runtime_manifest_bytes"],"Runtime manifest exceeds bound")
            with archive.open(info,"r") as stream:
                raw = stream.read(s["limits"]["runtime_manifest_bytes"]+1)
            require(len(raw) == info.file_size and hashlib.sha256(raw).hexdigest() == rt["manifest_sha256"],
                    "Whole exact R95 manifest bytes differ")
            manifest = original_json(raw,"authenticated R95 manifest before expansion")
            require(manifest["checker_commit"] == rt["checker_commit"] and type(manifest["files"]) is list,
                    "Wrong R95 inventory/checker")
            rows = [row for row in manifest["files"] if row["type"] == "file"]
            require(len(rows) == 4672 and all(type(row["bytes"]) is int and row["bytes"] >= 0 for row in rows),
                    "Wrong exact runtime regular-file inventory")
            expanded = sum(row["bytes"] for row in rows)
            tar_bytes = members[rt["tar_member"]].file_size
            require(expanded <= s["limits"]["runtime_total_file_bytes"]
                    and tar_bytes <= rt["zip_max_bytes"],"Runtime expansion exceeds fixed finite cap")
        free = shutil.disk_usage(self.tmp).free
        required = expanded+tar_bytes+s["limits"]["nonarchive_bytes"]+s["limits"]["post_manifest_safety_reserve_bytes"]
        require(free >= required,"Observed storage cannot hold exact runtime expansion plus finite native/output reserve")
        new_json(self.out/"receipts/runtime-storage-before-expansion.json",{
            "schema":"p196-a0-consumer25-phased-runtime-storage-v1","observed_free_bytes":free,
            "authenticated_manifest_record":identity(raw),"authenticated_regular_bytes":expanded,
            "authenticated_tar_bytes":tar_bytes,"native_output_reserve_bytes":s["limits"]["nonarchive_bytes"],
            "safety_reserve_bytes":s["limits"]["post_manifest_safety_reserve_bytes"],
            "required_additional_free_bytes":required,"phase":"BEFORE_EXACT_R95_EXPANSION",
            "observations_are_not_fixed_capacity_assumptions":True},self.out)
        adapter = object.__new__(r95.RuntimeBootstrap)
        adapter.spec,adapter.runtime,adapter.scope,adapter.g = s,self.runtime,self.scope,self.g
        adapter.archive_record,adapter.out = self.runtime_archive_record,self.out
        adapter.counts = {"runtime_archive_endpoint_request_attempts":0}
        adapter.remaining,adapter.event = self.prepare_remaining,self.event
        inventory = adapter.extract_runtime(runtime_zip)
        self.runtime_materialization = adapter.runtime_receipt
        records,raw,runtime_record = self.g.runtime_inventory(self.scope,self.runtime,full=True)
        require(hashlib.sha256(raw).hexdigest() == rt["manifest_sha256"],"Approved runtime inventory changed")
        match(runtime_record,inventory["manifest_record"],"complete approved runtime manifest")
        cores = {}
        for core in rt["required_original_core"]:
            match(records[core["relative_path"]],core,"exact original runtime core "+core["role"])
            cores[core["role"]] = native_pin(records[core["relative_path"]])
        self.runtime_manifest_record,self.runtime_cores = native_pin(runtime_record),cores
        self.runtime_inventory = records
        self.event("R95_AND_ORIGINAL_CORE_BYTES_AUTHENTICATED_WITHOUT_NATIVE_CALLS")

    def reassemble_selected38(self):
        s,d = self.spec,self.spec["data"]
        manifest,_,_ = read_original(self.workspace/safe_relative(d["manifest_file"]),d["manifest"],
                                     s["limits"]["small_json_bytes"])
        require(manifest["part_count"] == 23 and manifest["parts"] == d["parts"]
                and manifest["raw_chunk_size"] == 524288
                and manifest["status"] == "ALL_PARTS_PUBLISHED_AND_LITERAL_READ_BACK",
                "Changed exact23 DATA manifest")
        match(manifest["source"],d["selected38_archive"],"selected38 whole DATA identity")
        target = self.out/s["paths"]["selected38_zip"]
        h.safe_parents(target,self.out,create=True)
        fd = os.open(target,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
        total = 0
        sha = hashlib.sha256()
        gh = hashlib.sha1(("blob "+str(d["selected38_archive"]["bytes"])+"\0").encode("ascii"))
        try:
            with os.fdopen(fd,"wb",closefd=False) as stream:
                for index,row in enumerate(d["parts"]):
                    self.prepare_remaining()
                    require(row["index"] == index and row["offset"] == total,"Noncontiguous DATA part")
                    value,_,_ = read_original(self.workspace/safe_relative(d["directory"]+"/"+row["file"]),
                                               row["text"],s["limits"]["source_file_max_bytes"])
                    require(value["index"] == index and value["count"] == 23 and value["offset"] == total
                            and value["raw_bytes"] == row["raw"]["bytes"]
                            and type(value["payload_base64"]) is str,"DATA part header differs")
                    raw = base64.b64decode(value["payload_base64"].encode("ascii"),validate=True)
                    require(base64.b64encode(raw).decode("ascii") == value["payload_base64"],
                            "Noncanonical DATA base64")
                    match(identity(raw),row["raw"],"exact raw DATA part")
                    require(value["raw_sha256"] == row["raw"]["sha256"],"DATA payload SHA header differs")
                    total += len(raw)
                    require(total <= d["selected38_archive"]["bytes"],"DATA reassembly exceeds exact size")
                    stream.write(raw)
                    sha.update(raw)
                    gh.update(raw)
                stream.flush()
                os.fsync(stream.fileno())
        finally:
            os.close(fd)
        match({"bytes":total,"sha256":sha.hexdigest(),"computed_git_blob":gh.hexdigest()},
              d["selected38_archive"],"whole reassembled selected38 DATA")
        target.chmod(0o444)
        match(file_record(target,d["selected38_archive"]["bytes"],tick=self.prepare_remaining),
              d["selected38_archive"],"whole DATA readback")
        return target

    def materialize_exact39(self):
        require(self.parent_authenticated and self.runtime_manifest_record is not None,
                "Exact R95 runtime must precede DATA host authority")
        s,d = self.spec,self.spec["data"]
        selected_zip = self.reassemble_selected38()
        ray_raw_record,ray_raw = file_record(self.workspace/safe_relative(d["ray_transport"]["path"]),
                                            d["ray_transport"]["record"]["bytes"],True,tick=self.prepare_remaining)
        match(ray_raw_record,d["ray_transport"]["record"],"exact accepted ray transport")
        ray_path = self.out/"data/ray-transport.original.json"
        new_bytes(ray_path,ray_raw,self.out,readonly=True)
        source_record,source_raw = file_record(self.workspace/safe_relative(d["ray_source"]["path"]),
                                               d["ray_source"]["record"]["bytes"],True,tick=self.prepare_remaining)
        match(source_record,d["ray_source"]["record"],"literal accepted ray source")
        ray_source = self.out/"data/ray-source.original.lean"
        new_bytes(ray_source,source_raw,self.out,readonly=True)
        args = SimpleNamespace(spec=str(self.workspace/safe_relative(d["materializer_spec"]["path"])),
                               selected38_zip=str(selected_zip),ray_transport=str(ray_path),
                               ray_source=str(ray_source),output=str(self.inputs),
                               receipt=str(self.out/s["paths"]["data_receipt"]))
        require(self.materializer.materialize(args) == 0,"Exact DATA materializer failed")
        record,raw = file_record(self.out/s["paths"]["data_receipt"],s["limits"]["small_json_bytes"],True)
        receipt = original_json(raw,"original exact116 DATA materialization receipt")
        require(receipt["schema"] == "p196-root179-a0-exact39-materialization-receipt-v1"
                and receipt["status"] == "DATA_ONLY_EXACT116_FILES_MATERIALIZED_PENDING_HOST_VALIDATION_AND_RUNTIME"
                and receipt["installed_file_count"] == 116 and receipt["accepted_source_object_pairs"] == 39
                and receipt["sidecars_outside_native_context"] == 38 and receipt["whole_file_readback"] is True
                and receipt["runtime_authentication"] is False and receipt["host_input_validation_created"] is False
                and receipt["native_component_ready"] is False and receipt["native_calls"] == 0
                and receipt["provider_requests"] == 0 and receipt["new_lean_acceptance"] is False,
                "DATA helper receipt does not have the exact non-native116 boundary")
        for observed,expected_record in (("selected38_archive",d["selected38_archive"]),
                                         ("materializer_spec",d["materializer_spec"]["record"]),
                                         ("ray_transport",d["ray_transport"]["record"]),
                                         ("ray_source",d["ray_source"]["record"])):
            match(receipt[observed],expected_record,"exact DATA receipt "+observed)
        expected = {name:pin(value) for name,value in d["exact_prevalidation_files"].items()}
        require(exact_files(self.inputs) == set(expected)
                and {name:pin(value) for name,value in receipt["installed_files"].items()} == expected,
                "Exact116 files/receipt differ")
        observed = {}
        for name,value in expected.items():
            self.prepare_remaining()
            observed[name] = file_record(self.inputs/safe_relative(name),value["bytes"],tick=self.prepare_remaining)
            match(observed[name],value,"exact116 installed "+name)
        self.data_receipt_record = pin(record)
        self.direct_inputs_authenticated = True
        self.custody_files = [
            {"path":str(self.out/s["paths"]["archive"]),"record":native_pin(self.archive_record),"role":"WHOLE_GENUINE_RUNTIME_COMPACT_PROVIDER_ARTIFACT"},
            {"path":str(self.out/s["paths"]["runtime_zip"]),"record":native_pin(self.runtime_archive_record),"role":"EXACT_ORIGINAL_R95_ZIP"},
            {"path":str(selected_zip),"record":native_pin(d["selected38_archive"]),"role":"COMPLETE_SELECTED38_DATA_REASSEMBLY"},
            {"path":str(ray_path),"record":native_pin(d["ray_transport"]["record"]),"role":"COMPLETE_ACCEPTED_RAY_TRANSPORT"},
            {"path":str(self.out/"parent177/compact-creation.original.json"),"record":native_pin(self.creation_record),"role":"GENUINE_COMPACT_CREATION_ORIGINAL"},
            {"path":str(self.out/"parent177/compact-bindings.original.json"),"record":native_pin(self.compact_binding_record),"role":"GENUINE_COMPLETE_COMPACT_BINDING"},
            {"path":str(self.out/"parent177/primary-artifact-bindings.original.json"),"record":native_pin(self.primary_binding_record),"role":"GENUINE_COMPLETE_PRIMARY_BINDING"}]
        authorities = self.scope["authorities"]
        validation = {
            "schema":s["component"]["host_validation"]["schema"],
            "status":s["component"]["host_validation"]["status"],"current_execution":self.current_execution(),
            "root_host_source_review":self.source["root_host_review"],
            "accepted38_manifest_record":native_pin(authorities["accepted38_manifest"]),
            "accepted38_admission_record":native_pin(authorities["accepted38_admission"]),
            "accepted38_publication_record":native_pin(authorities["accepted38_publication_index"]),
            "generic399_admission_record":native_pin(authorities["adoption399"]),
            "accepted_context_identity":{k:native_pin(v) for k,v in self.scope["accepted_context"].items()},
            "accepted_sidecar_identity":{k:native_pin(v) for k,v in self.scope["accepted_sidecar_custody"].items()},
            "runtime_manifest_record":self.runtime_manifest_record,"runtime_core_records":self.runtime_cores,
            "checker_source_commit":s["runtime"]["checker_commit"],"all_direct_inputs_authenticated":True,
            "accepted_source_object_pairs":39,"sidecars_outside_native_context":38,
            "physical_transport_record":native_pin(self.archive_record),"protected_custody_files":self.custody_files,
            "accepted_dependency_native_calls":0,"provider_requests_by_component":0,"current_native_attempts":0,
            "native_acceptance_claimed":False}
        require(set(validation) == set(s["component"]["host_validation"]["required_fields"]),
                "117th host-validation key set differs")
        raw = h.json_bytes(validation)
        self.input_validation_record = new_bytes(self.inputs/"authority/host-input-validation.json",raw,
                                                 self.inputs,readonly=True)
        new_bytes(self.out/s["paths"]["host_input_validation"],raw,self.out,readonly=True)
        require(exact_files(self.inputs) == set(self.scope["direct_input_paths"])
                and len(exact_files(self.inputs)) == 117,"Completed direct117 set differs")
        self.event("GENUINE_CURRENT117_INPUT_AUTHORITY_CREATED_NO_ACCEPTED_NATIVE_WORK")


    def prepare_component_binding(self):
        require(self.parent_authenticated and self.direct_inputs_authenticated
                and self.input_validation_record is not None and self.runtime_manifest_record is not None,
                "All carrier, DATA, R95 and current117th input authority must precede binding")
        s,c = self.spec,self.spec["component"]
        binding = {"schema":c["binding_schema"],"state":c["active_binding_state"],"supplier_mode":c["supplier_mode"],
                   "controller_record":native_pin(c["controller"]),"scope_record":native_pin(c["scope"]),
                   **self.current_execution(),"workflow_name":s["workflow"]["name"],"job_name":s["workflow"]["job_key"],
                   "root_source_review":self.source["root_host_review"],
                   "current_host_source_review":self.source["root_host_review"],
                   "input_root":str(self.inputs),"runtime_root":str(self.runtime),
                   "host_input_validation_record":native_pin(self.input_validation_record),
                   "physical_transport_record":native_pin(self.archive_record),"custody_files":self.custody_files,
                   "provider_requests_by_component":0,"accepted_dependency_native_calls":0,
                   "current_native_prior_attempts":0}
        require(set(binding) == set(c["binding_keys"]),"Exact current native binding key set differs")
        self.component.check_binding(binding,self.scope)
        raw = h.json_bytes(binding)
        self.component_binding_record = new_bytes(self.out/s["paths"]["component_binding"],raw,self.out,readonly=True)
        self.event("EXACT_CURRENT_COMPONENT_BINDING_CREATED")
        return binding,raw

    def execute_component(self):
        binding,raw = self.prepare_component_binding()
        for relative,expected in self.source["source_records"].items():
            match(file_record(self.workspace/safe_relative(relative),expected["bytes"],tick=self.prepare_remaining),
                  expected,"pre-native selected source "+relative)
        self.gate = self.component.A0TwelfthGrowingConsumer25(self.scope,self.scope_raw,binding,raw)
        gate = self.gate
        require(gate.objects == {} and gate.context_fixed == {} and gate.accepted == {},
                "Native must restore only approved exact39 from its direct input")
        self.component_started = True
        self.status = "RUNNING_ONLY_A0_COMPILE_FULLAUDIT_OFFICIAL_REPLAY"
        self.g.write_new(gate.evidence/"binding.root.original.json",raw,True)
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
        require(failure is None,"A0 native triple failed; all original attempted evidence is retained")
        require(len(gate.raw_exporter.completed) == 24
                and set(gate.raw_exporter.completed) == set(self.spec["native_success_members"])
                and not gate.raw_exporter.missing_members and not gate.export_errors,
                "Complete exact24 native originals were not exported")
        self.status = gate.status
        for item in self.custody_files:
            match(file_record(Path(item["path"]),pin(item["record"])["bytes"],tick=self.remaining),
                  item["record"],"immutable original custody after native close")
        self.remaining()

    def run(self):
        token = os.environ.get("GH_TOKEN")
        require(type(token) is str and bool(token),"Current bounded acquisition token is missing")
        self.current_job(token)
        self.acquire(token)
        self.authenticate_parent()
        self.materialize_runtime()
        self.materialize_exact39()
        self.execute_component()

    def close(self,failure):
        new_json(self.out/"receipts/host-result.json",{
            "schema":"p196-a0-consumer25-future177-runtime-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_A0_CONSUMER25_ACCEPTANCE",
            **self.current_execution(allow_unbound_job=True),"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":dict(self.counts),"parent_execution":execution(self.spec["parent"]),
            "parent_artifact":self.spec["parent"]["artifact"],"whole_current_runtime_artifact_record":self.archive_record,
            "parent_runtime_authenticated":self.parent_authenticated,
            "parent_authority_record":self.spec["parent"]["authority_record"],
            "creation_record":self.creation_record,"compact_binding_record":self.compact_binding_record,
            "primary_binding_record":self.primary_binding_record,"runtime_archive_record":self.runtime_archive_record,
            "runtime_manifest_record":self.runtime_manifest_record,"runtime_materialization":self.runtime_materialization,
            "exact116_data_receipt_record":getattr(self,"data_receipt_record",None),
            "direct117_authenticated":self.input_validation_record is not None,
            "host_input_validation_record":self.input_validation_record,
            "component_binding_record":self.component_binding_record,
            "custody_files":self.custody_files,"native_scope":self.spec["component"]["native_scope"],
            "accepted_context_files":78 if self.direct_inputs_authenticated else 0,
            "accepted_sidecar_files":38 if self.direct_inputs_authenticated else 0,
            "project_objects_from177_installed":0,"accepted_dependency_native_calls":0,
            "compiler_version_calls":0,"historical_endpoint_requests":0,"provider_requests_by_component":0,
            "native_acceptance_claimed_by_host":False,"elapsed_seconds":time.monotonic()-self.started},self.out)

def export_original_component_binding(spec, out):
    """Export only present current binding and host-input-validation originals, separately from the literal24 native originals."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-a0-consumer25-host-original-binding-validation-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json","receipts/host-input-validation.original.json"]
            and cfg["receipt"] == "receipts/component-binding-export.json"
            and cfg["prefix"] == "A0_CONSUMER25_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 10000000000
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
              "status": "BOTH_CURRENT_BINDING_AND_HOST_INPUT_VALIDATION_ORIGINALS_EXPORTED" if len(files) == 2 and not errors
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


def retire_verified_runtime_scratch(spec,out,remaining):
    """Release only reproducible R95 expansion after native close, before primary upload."""
    cfg = spec["runtime_retirement"]
    runtime = root_directory(os.environ["RUNNER_TEMP"])/safe_relative(spec["paths"]["runtime_directory"])
    source = {"source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
              "attempt":os.environ.get("GITHUB_RUN_ATTEMPT")}
    base = {"schema":cfg["schema"],**source,"schedule":cfg["schedule"],
            "retained_runtime_zip":spec["paths"]["runtime_zip"],"whole_current_runtime_artifact_removed":False,
            "native_outputs_removed":False,"original_evidence_removed":False,
            "provider_requests":0,"native_processes":0}
    if not runtime.exists() and not runtime.is_symlink():
        return new_json(out/cfg["receipt"],{**base,"status":"NO_EXPANDED_RUNTIME_PRESENT",
            "logical_verified_bytes_removed":0,"retired":False},out)
    root_directory(str(runtime))
    result_path = out/"receipts/host-result.json"
    if not result_path.exists():
        return new_json(out/cfg["receipt"],{**base,"status":"SCRATCH_RETAINED_NO_NATIVE_CLOSE_RECEIPT",
            "logical_verified_bytes_removed":0,"retired":False},out)
    host,_,host_record = read_json(result_path,spec["limits"]["small_json_bytes"])
    if host.get("component_closed") is not True:
        return new_json(out/cfg["receipt"],{**base,"status":"SCRATCH_RETAINED_NATIVE_NOT_CLOSED",
            "host_result_record":host_record,"logical_verified_bytes_removed":0,"retired":False},out)
    require(host["schema"] == "p196-a0-consumer25-future177-runtime-host-result-v1"
            and host["source_commit"] == source["source_commit"]
            and str(host["run_id"]) == source["run_id"] and host["attempt"] == 1
            and host["component_started"] is True,
            "Runtime retirement requires the genuine current closed native attempt")
    zip_record = file_record(out/spec["paths"]["runtime_zip"],spec["runtime"]["zip_max_bytes"],tick=remaining)
    expected_record(zip_record,spec["runtime_archive_record"],"Retained exact R95 before scratch retirement")
    materialization,_,materialization_record = read_json(out/"receipts/runtime-materialization.json",
                                                         spec["limits"]["small_json_bytes"])
    require(materialization["schema"] == "p196-original18-exact-r95-runtime-materialization-v1"
            and materialization["status"] == "COMPLETE_PINNED4672_RUNTIME_MATERIALIZED"
            and materialization["runtime_root"] == str(runtime)
            and materialization["expanded_regular_files"] == 4672
            and materialization["complete_frozen_runtime_validator_executed"] is True
            and materialization["host_runtime_provider_request_attempts"] == 0,
            "Only the exact completed runtime expansion may be retired")
    expected_record(projected(materialization["archive_record"]),zip_record,"Original runtime materialization ZIP")
    manifest,manifest_raw,manifest_record = read_json(out/"receipts/runtime-manifest.original.json",
                                                      spec["limits"]["runtime_manifest_bytes"])
    expected_record(manifest_record,projected(materialization["manifest_record"]),"Retained complete runtime manifest")
    require(manifest_record["sha256"] == spec["runtime"]["manifest_sha256"],"Wrong exact retained manifest")
    mirror = file_record(runtime/spec["runtime"]["manifest_relative_path"],
                         spec["limits"]["runtime_manifest_bytes"],tick=remaining)
    expected_record(mirror,manifest_record,"Expanded runtime manifest before retirement")
    tar_record = file_record(runtime/"runtime.tar.gz",spec["runtime"]["zip_max_bytes"],tick=remaining)
    expected_record(tar_record,projected(materialization["tar_record"]),"Redundant exact tar before retirement")
    expected = {}
    expected_dirs = set()
    total = 0
    for row in manifest["files"]:
        remaining()
        name = row["path"]
        relative = safe_relative(name)
        require(name not in expected and relative.parts[0] == "runtime"
                and row["type"] in ("file","directory","symlink"),"Malformed pinned runtime retirement inventory")
        expected[name] = row
        expected_dirs.update(parent.as_posix() for parent in relative.parents if str(parent) != ".")
        if row["type"] == "directory":
            expected_dirs.add(name)
        elif row["type"] == "file":
            actual = file_record(runtime/relative,row["bytes"],tick=remaining)
            require(actual["bytes"] == row["bytes"] and actual["sha256"] == row["sha256"],
                    "Immutable runtime leaf changed before retirement: "+name)
            total += actual["bytes"]
        else:
            path = runtime/relative
            require(path.is_symlink() and os.readlink(path) == row["target"]
                    and path.resolve(strict=False).is_relative_to(runtime),
                    "Pinned runtime link changed before retirement")
    leaves = {name for name,row in expected.items() if row["type"] != "directory"}
    observed = set()
    for directory,dirs,names in os.walk(runtime,followlinks=False):
        remaining()
        for name in list(dirs):
            path = Path(directory)/name
            rel = path.relative_to(runtime).as_posix()
            if path.is_symlink():
                require(rel in leaves and expected[rel]["type"] == "symlink",
                        "Unexpected runtime directory symlink")
                observed.add(rel)
                dirs.remove(name)
            else:
                require(rel in expected_dirs and path.is_dir(),"Unexpected runtime retirement directory")
        for name in names:
            relative = (Path(directory)/name).relative_to(runtime).as_posix()
            observed.add(relative)
    extra = {spec["runtime"]["manifest_relative_path"],"runtime.tar.gz"}
    require(observed == leaves|extra and sum(row["type"] == "file" for row in expected.values()) == 4672
            and total == materialization["expanded_regular_bytes"] <= spec["limits"]["runtime_total_file_bytes"],
            "Whole runtime expansion differs before bounded retirement")
    free_before = shutil.disk_usage(runtime.parent).free
    logical = total+manifest_record["bytes"]+tar_record["bytes"]
    remaining()
    shutil.rmtree(runtime)
    remaining()
    require(not runtime.exists() and not runtime.is_symlink(),"Expanded runtime was not completely retired")
    expected_record(file_record(out/spec["paths"]["runtime_zip"],spec["runtime"]["zip_max_bytes"],tick=remaining),
                    zip_record,"Retained original R95 after scratch retirement")
    return new_json(out/cfg["receipt"],{**base,"status":"VERIFIED_RUNTIME_EXPANSION_RETIRED_ORIGINAL_ZIP_PRESERVED",
        "retired":True,"host_result_record":host_record,"materialization_record":materialization_record,
        "manifest_record":manifest_record,"runtime_zip_record":zip_record,"tar_record":tar_record,
        "expanded_regular_files":4672,"expanded_regular_bytes":total,
        "logical_verified_bytes_removed":logical,"observed_free_bytes_before":free_before,
        "observed_free_bytes_after":shutil.disk_usage(runtime.parent).free,
        "free_space_delta_is_not_logical_byte_count":True},out)



def collect(s):
    """Preserve whole original runtime custody, DATA, and every present native original on every outcome."""
    started = time.monotonic()
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = tmp/s["paths"]["output_directory"]
    if not out.exists():
        require(not out.is_symlink(),"Redirected collector output root")
        out.mkdir(mode=0o700)
    root_directory(str(out))
    require(not (out/s["paths"]["binding"]).exists()
            and not (out/s["paths"]["binding"]).is_symlink(),"Output collection is single-use")
    def remaining():
        require(time.monotonic()-started < s["limits"]["collection_wall_seconds"],"Finite custody collection deadline")
    errors,unverified,files,fallback = [],{},{},[]
    counts,host,host_record = None,None,None
    moved = {"input":False,"child":False}
    try:
        path = out/"receipts/host-result.json"
        if path.exists():
            host,_,host_record = h.read_json(path,s["limits"]["small_json_bytes"])
            require(host["schema"] == "p196-a0-consumer25-future177-runtime-host-result-v1"
                    and host["source_commit"] == os.environ["GITHUB_SHA"]
                    and str(host["run_id"]) == os.environ["GITHUB_RUN_ID"] and host["attempt"] == 1,
                    "Wrong current original host outcome")
            counts = host["request_counts"]
        else:
            events = sorted((out/"receipts").glob("request-event-*.json"))
            require(len(events) <= 64,"Unbounded original event count")
            if events:
                event,_,_ = h.read_json(events[-1],s["limits"]["small_json_bytes"])
                require(event["schema"] == "p196-a0-consumer25-runtime-custody-event-v1"
                        and event["current_execution"]["source_commit"] == os.environ["GITHUB_SHA"]
                        and str(event["current_execution"]["run_id"]) == os.environ["GITHUB_RUN_ID"],
                        "Wrong current event original")
                counts = event["request_counts"]
        if counts is not None:
            require(set(counts) == {"current_job_metadata_requests","parent_archive_endpoint_requests","parent_storage_transfers"}
                    and all(type(v) is int and v in (0,1) for v in counts.values())
                    and counts["parent_storage_transfers"] <= counts["parent_archive_endpoint_requests"],
                    "Wrong observed current request counters")
    except BaseException as error:
        errors.append({"phase":"current-outcome-and-events",**failure_record(error)})
    try:
        report = export_original_component_binding(s,out)
        if report["export_errors"]:
            errors.append({"phase":"current-two-original-export","errors":report["export_errors"]})
    except BaseException as error:
        errors.append({"phase":"current-two-original-export",**failure_record(error)})
    try:
        retire_verified_runtime_scratch(s,out,remaining)
    except BaseException as error:
        errors.append({"phase":"verified-runtime-retirement",**failure_record(error)})
    for role,directory in (("input",s["paths"]["inputs_directory"]),("child",s["paths"]["child_work_directory"])):
        source,destination = tmp/safe_relative(directory),out/role
        try:
            remaining()
            if source.exists() or source.is_symlink():
                require(not source.is_symlink() and source.is_dir() and not destination.exists()
                        and not destination.is_symlink(),"Unsafe or duplicate owned custody move")
                exact_files(source,s["limits"]["collection_file_limit"])
                source.rename(destination)
                moved[role] = True
                require(not source.exists() and destination.is_dir(),"Owned custody move incomplete")
        except BaseException as error:
            errors.append({"phase":"move-"+role,**failure_record(error)})
            if source.exists():
                fallback.append(str(source))
    total = 0
    try:
        names = exact_files(out,s["limits"]["collection_file_limit"])
        for name in sorted(names):
            remaining()
            path = out/safe_relative(name)
            try:
                rec = file_record(path,s["limits"]["collection_total_bytes"],tick=remaining)
                total += rec["bytes"]
                require(total <= s["limits"]["collection_total_bytes"],"Finite complete custody payload cap exceeded")
                files[name] = pin(rec)
            except BaseException as error:
                unverified[name] = {"unverified_partial":True,**failure_record(error)}
        require(set(files)|set(unverified) == names,"Incomplete output membership accounting")
    except BaseException as error:
        errors.append({"phase":"complete-custody-inventory",**failure_record(error)})
    verified = False
    try:
        if host is not None and host["whole_current_runtime_artifact_record"] is not None:
            record = files[s["paths"]["archive"]]
            match(record,host["whole_current_runtime_artifact_record"],"preserved original current runtime artifact")
            require(record["bytes"] == s["parent"]["artifact"]["bytes"]
                    and record["sha256"] == s["parent"]["artifact"]["sha256"],"Current artifact whole metadata differs")
            verified = True
    except BaseException as error:
        errors.append({"phase":"whole-current-runtime-artifact",**failure_record(error)})
    runtime_verified = False
    try:
        if s["paths"]["runtime_zip"] in files:
            match(files[s["paths"]["runtime_zip"]],s["runtime_archive_record"],"preserved exact R95 ZIP")
            runtime_verified = True
    except BaseException as error:
        errors.append({"phase":"runtime-original",**failure_record(error)})
    result = {"schema":"p196-a0-consumer25-future177-runtime-complete-custody-v1",
              "status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified and not fallback else
                       "PARTIAL_DIAGNOSTIC_CUSTODY_NO_ACCEPTANCE",
              "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
              "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),"files":files,
              "payload_files":len(files),"payload_bytes":sum(value["bytes"] for value in files.values()),
              "custody_errors":errors,"unverified_diagnostic_files":unverified,"fallback_upload_paths":fallback,
              "observed_request_counts":counts,"host_result_record":host_record,"relocated":moved,
              "whole_current_runtime_artifact_verified":verified,"exact_runtime_archive_verified":runtime_verified,
              "runtime_parent_artifact":s["parent"]["artifact"],
              "runtime_parent_authority_record":s["parent"]["authority_record"],
              "runtime_only_parent_objects_installed":0,"data_context_source_object_pairs":39,
              "accepted_sidecars_are_separate_custody":True,
              "raw_native_success_count":24,"separate_host_originals":2,
              "collector_native_calls":0,"collector_provider_requests":0,"native_acceptance_claimed":False,
              "new_global_resolution":False,"optional_companion_created":False,
              "expanded_runtime_upload_required":False,"current_primary_zip_created_by_host":False}
    record = new_json(out/s["paths"]["binding"],result,out)
    print("A0_CONSUMER25_CUSTODY "+json.dumps({
        "status":result["status"],"binding_record":record,"files":len(files),"unverified_files":len(unverified),
        "custody_errors":len(errors),"whole_current_runtime_artifact_verified":verified,
        "exact_runtime_archive_verified":runtime_verified,"request_counts":counts,
        "fallback_upload_paths":fallback,"native_acceptance_claimed":False},
        sort_keys=True,separators=(",",":")),flush=True)
    require(not errors and not unverified and not fallback,"Partial custody; all available originals remain preserved")


def main():
    s,raw = load_spec()
    args = sys.argv[1:]
    require(args in (["preflight"],["run"],["collect"]),"Use preflight, run, or collect")
    if args == ["collect"]:
        collect(s)
        return 0
    workspace,tmp,source,component,scope,scope_raw,authority = source_preflight(s,raw)
    if args == ["preflight"]:
        print("A0_CONSUMER25_SOURCE "+json.dumps({
            "status":source["status"],"source_commit":source["source_commit"],
            "selected_files":len(source["source_records"]),"new_compiles":1,"full_audits":1,"official_replays":1,
            "full_endpoints":2,"explicit_arguments":25,"accepted_pairs":39,"accepted_sidecars":38,
            "direct_inputs":117,"compiler_version_calls":0,"accepted_dependency_native_calls":0,
            "project_objects_from177_installed":0,"provider_requests":0,
            "observed_free_bytes_before_intake":source["observed_free_bytes_before_intake"]},
            sort_keys=True),flush=True)
        return 0
    host = Exact39RuntimeCompactHost(s,raw,workspace,tmp,source,component,scope,scope_raw,authority)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("A0_CONSUMER25_HOST_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
    require(failure is None,"A0 host failed; original custody and all attempted native evidence remain preserved")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
