#!/usr/bin/env python3
"""Same-run source-measurement custody; immutable evidence blobs only, no native acceptance."""
from pathlib import Path
import argparse
import base64
import copy
import hashlib
import importlib.util
import io
import json
import os
import re
import resource
import signal
import sys
import urllib.parse
import zipfile

HELPER_PIN = {"bytes":13351,"sha256":"4c01edc7730aacebcf2004a5c1921d05165654c5f389fa0eb7763aeac27d5617","git_blob":"7a25652c7b04949e34d5268930c4c6a98a8bb0de"}
CONFIG_PIN = {"bytes":9360,"sha256":"dbc56f5ab69aad7c4e07523e69b694d1f71f7de84ec638826f82414d682b4d5c","git_blob":"25a96299e5d74f1903deba4e9352ff14e6458c3d"}

def initial_pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def load_helpers():
    path=Path(__file__).with_name("immutable_custody_helpers.py");raw=path.read_bytes()
    if initial_pin(raw)!=HELPER_PIN:raise ValueError("Whole literal custody helper")
    spec=importlib.util.spec_from_file_location("p196_immutable_custody_helpers",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value

O=load_helpers()
J={"same_run_ZIP_requests":0,"signed_download_requests":0,"original_LOG_requests":0,
   "original_artifact_endpoint_requests":0,"original_native_product_ZIP_requests":0,
   "bridge_immutable_Git_reads":0,"immutable_blob_create_intents":0,"immutable_blob_readbacks":0,
   "remote_ref_writes":0,"native_acceptance":False}
PUBLISHED={}
BY_BLOB={}
EVIDENCE=None
CONFIG=None

def strict(raw):
    def pairs(items):
        value={}
        for key,item in items:
            O.need(key not in value,"No duplicate JSON key");value[key]=item
        return value
    return json.loads(raw,object_pairs_hook=pairs,
                      parse_constant=lambda value:(_ for _ in ()).throw(ValueError(value)))

def source_encoded(value):
    return (json.dumps(value,sort_keys=True,indent=2,ensure_ascii=True,allow_nan=False)+"\n").encode("ascii")

def identity(value):
    return (isinstance(value,dict) and set(value)=={"bytes","sha256","git_blob"}
            and type(value["bytes"]) is int and 0<=value["bytes"]<=2147483648
            and isinstance(value["sha256"],str) and re.fullmatch("[0-9a-f]{64}",value["sha256"])
            and isinstance(value["git_blob"],str) and re.fullmatch("[0-9a-f]{40}",value["git_blob"]))

def provider(environment,cfg):
    result={k:environment.get(k) for k in ("GITHUB_REPOSITORY","GITHUB_REF","GITHUB_SHA",
            "GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_WORKFLOW","GITHUB_JOB","GITHUB_EVENT_NAME")}
    O.need(result["GITHUB_REPOSITORY"]==cfg["repository"] and result["GITHUB_REF"]==cfg["branch"]
           and result["GITHUB_WORKFLOW"]==cfg["workflow"] and result["GITHUB_JOB"]==cfg["custody_job"]
           and result["GITHUB_EVENT_NAME"]=="push"
           and result["GITHUB_RUN_ATTEMPT"]==str(cfg["attempt"])
           and re.fullmatch("[1-9][0-9]*",result["GITHUB_RUN_ID"] or "")
           and re.fullmatch("[0-9a-f]{40}",result["GITHUB_SHA"] or ""),"Exact current custody provider")
    return result

def metadata_binding(run,jobs,artifact,outputs,p,cfg):
    run_id=int(p["GITHUB_RUN_ID"]);attempt=int(p["GITHUB_RUN_ATTEMPT"])
    O.need(run.get("id")==run_id and run.get("run_attempt")==attempt
           and run.get("head_sha")==p["GITHUB_SHA"] and run.get("event")=="push"
           and run.get("head_branch")==cfg["branch"].removeprefix("refs/heads/")
           and run.get("name")==cfg["workflow"] and run.get("path")==cfg["workflow_path"],
           "Exact same-run workflow metadata")
    O.need(run.get("repository",{}).get("id")==cfg["repository_id"]
           and run.get("repository",{}).get("full_name")==cfg["repository"],"Exact workflow repository")
    rows=jobs.get("jobs")
    O.need(type(jobs.get("total_count")) is int and jobs["total_count"]==2
           and isinstance(rows,list) and len(rows)==2
           and {r.get("name") for r in rows}=={cfg["measurement_job"],cfg["custody_job"]},
           "Complete single-page two-job domain")
    for row in rows:
        O.need(type(row.get("id")) is int and row["id"]>0 and row.get("run_id")==run_id
               and row.get("run_attempt")==attempt and row.get("head_sha")==p["GITHUB_SHA"],
               "Both whole jobs bind exact current run/attempt/head")
    source=next(r for r in rows if r["name"]==cfg["measurement_job"])
    O.need(source.get("status")=="completed"
           and source.get("conclusion")==outputs["source_conclusion"]
           and outputs["source_conclusion"] in ("success","failure","cancelled","skipped"),
           "Source job conclusion equals exact needs result")
    O.need(outputs["upload_outcome"]=="success"
           and re.fullmatch("[1-9][0-9]*",outputs["artifact_id"])
           and re.fullmatch("[0-9a-f]{64}",outputs["artifact_digest"]),
           "Exact successful upload outputs")
    expected_name=cfg["artifact_prefix"]+str(run_id)+"-"+str(attempt)
    O.need(outputs["artifact_name"]==expected_name
           and type(artifact.get("id")) is int and artifact["id"]==int(outputs["artifact_id"])
           and artifact.get("name")==expected_name and artifact.get("expired") is False
           and type(artifact.get("size_in_bytes")) is int
           and 0<artifact["size_in_bytes"]<=cfg["limits"]["zip_bytes"]
           and artifact.get("digest")=="sha256:"+outputs["artifact_digest"],
           "Upload id/name/digest joins bounded complete API artifact metadata")
    wr=artifact.get("workflow_run",{})
    O.need(wr.get("id")==run_id and wr.get("head_sha")==p["GITHUB_SHA"]
           and wr.get("repository_id")==cfg["repository_id"]
           and wr.get("head_repository_id")==cfg["repository_id"],"Exact current artifact producer")
    return source

def decode_git_blob(raw,expected):
    data=strict(raw)
    O.need(identity(expected) and data.get("sha")==expected["git_blob"]
           and type(data.get("size")) is int and data["size"]==expected["bytes"]
           and data.get("encoding")=="base64" and isinstance(data.get("content"),str),
           "Complete exact Git blob response")
    text=data["content"].replace("\n","").replace("\r","")
    body=base64.b64decode(text,validate=True)
    O.need(O.pin(body)==expected,"Whole decoded Git blob identity")
    return body

def archive_members(raw,cfg):
    O.MAX_MEMBER=cfg["limits"]["member_bytes"]
    O.MAX_TOTAL=cfg["limits"]["expanded_bytes"]
    O.MAX_MEMBERS=cfg["limits"]["members"]
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        infos=z.infolist()
        O.need(0<len(infos)<=O.MAX_MEMBERS,"Complete bounded archive entry count")
        names=[O.ordinary_member(info) for info in infos]
        O.need(len(names)==len(set(names)),"No duplicate archive entry")
        O.need(all(all(32<=ord(c)<127 for c in n) for n in names),"Plain bounded evidence member paths")
        files={info.filename for info in infos if not info.is_dir()}
        for name in names:
            bits=name.rstrip("/").split("/")
            O.need(not any("/".join(bits[:i]) in files for i in range(1,len(bits))),
                   "No file/directory path collision")
        O.SELECTED=tuple(info.filename for info in infos if not info.is_dir())
    # The original complete CRC/hash decoder is literal; only the declared source-artifact profile is selected.
    return O.decode_archive(raw)

def validate_parts(files,delivery,cfg):
    O.need(delivery.get("schema")=="p196.public-full.source-measurement-delivery.v1"
           and delivery.get("encoding")=="utf-8"
           and delivery.get("part_bytes")==cfg["limits"]["part_bytes"]
           and delivery.get("max_output_bytes")==cfg["limits"]["output_bytes"]
           and delivery.get("max_total_output_bytes")==cfg["limits"]["total_output_bytes"]
           and delivery.get("native_acceptance") is False
           and delivery.get("original_Actions_endpoint_requests")==0
           and delivery.get("remote_ref_writes")==0,"Exact source-only delivery envelope")
    rows=delivery.get("files")
    O.need(isinstance(rows,dict) and set(rows)==set(cfg["whole_output_names"]),"All seven exact whole outputs")
    total=0;part_names=[]
    for name in cfg["whole_output_names"]:
        row=rows[name];expected=row.get("identity")
        O.need(identity(expected) and 0<expected["bytes"]<=cfg["limits"]["output_bytes"]
               and name in files and O.pin(files[name])==expected,"Whole original measurement output")
        chunks=[];at=0
        O.need(isinstance(row.get("parts"),list) and row["parts"],"Complete output parts")
        for item in row["parts"]:
            path=item.get("path")
            O.need(path=="parts/%04d.part"%len(part_names) and path in files and path not in part_names,
                   "Exact distinct global part order")
            raw=files[path]
            O.need(type(item.get("offset")) is int and type(item.get("end")) is int
                   and item["offset"]==at and item["end"]==at+len(raw)
                   and 0<len(raw)<=cfg["limits"]["part_bytes"]
                   and identity(item.get("identity")) and O.pin(raw)==item["identity"],
                   "Exact contiguous whole part identity")
            raw.decode("ascii","strict");chunks.append(raw);part_names.append(path);at=item["end"]
        O.need(at==expected["bytes"] and b"".join(chunks)==files[name],"Whole source output inverse")
        total+=at
    O.need(type(delivery.get("total_bytes")) is int and total==delivery["total_bytes"]
           and total<=cfg["limits"]["total_output_bytes"]
           and type(delivery.get("part_count")) is int and len(part_names)==delivery["part_count"]
           and len(part_names)<=cfg["limits"]["max_parts"]
           and {n for n in files if n.startswith("parts/")}==set(part_names),
           "Complete bounded part domain and total")
    return {"outputs":len(rows),"parts":len(part_names),"whole_output_bytes":total}

def load_planners(cfg):
    root=Path(__file__).resolve().parent.parent/"public-p196-full-domain-measure"
    for name,expected in cfg["measurement_files"].items():
        path=root/name
        O.need(path.is_file() and not path.is_symlink() and O.pin(path.read_bytes())==expected,
               "Whole literal measurement control: "+name)
    spec=importlib.util.spec_from_file_location("public_measurement_literal_schedule",root/"public_schedule.py")
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    return value

def validate_measurement(files,source_job,p,cfg,schedule):
    if source_job["conclusion"]!="success":
        result={"status":"COMPLETE_FAILED_MEASUREMENT_DATA_PRESERVED","source_conclusion":source_job["conclusion"],
                "source_guard_satisfied":False,"native_acceptance":False,
                "qualification":"All supplied ordinary bytes are retained. No missing output or failed source step is promoted."}
        if "delivery-index.json" in files:
            try:result["available_delivery_inverse"]=validate_parts(files,strict(files["delivery-index.json"]),cfg)
            except (ValueError,KeyError,TypeError) as error:
                result["available_delivery_error"]={"type":type(error).__name__,"error":str(error)}
        return result
    required=set(cfg["whole_output_names"])|{"delivery-index.json","source-measurement.json","measured-counts.json",
        "controls-before.json","execution.json","owned-cases.json","shared-owned-cases.json",
        "native-call-index.json","calls.json","calls.lock"}
    O.need(required<=set(files),"Complete successful source/fixture/call evidence")
    delivery=strict(files["delivery-index.json"]);part_result=validate_parts(files,delivery,cfg)
    summary=strict(files["source-measurement.json"]);execution=strict(files["execution.json"])
    O.need(summary.get("schema")=="p196.public-full.source-measurement-result.v1"
           and summary.get("status")=="SOURCE_AND65_CASES_ONLY_NATIVE_UNSELECTED"
           and summary.get("source_only") is True and summary.get("native_execution") is False
           and summary.get("native_selection_created") is False and summary.get("original_product_admission") is None
           and summary.get("Root_native_acceptance") is None and summary.get("original_Actions_endpoint_requests")==0
           and summary.get("remote_ref_writes")==0,"Successful measurement only, without native authority")
    source_provider={**p,"GITHUB_JOB":cfg["measurement_job"]}
    O.need(summary.get("provider")==source_provider and execution.get("provider")==source_provider,
           "Whole source provider equals same current run/attempt/head")
    O.need(summary.get("snapshot")==cfg["snapshot"] and execution.get("snapshot")==cfg["snapshot"]
           and summary.get("counts")==cfg["expected_counts"] and summary.get("fixture_cases")==65,
           "Exact measured target and complete input counts")
    expected_controls={k:v for k,v in cfg["measurement_files"].items()
                       if k not in ("measure_public_domain.py","measurement.json","control_manifest.json")}
    O.need(summary.get("controls")==expected_controls
           and summary.get("measurement_controls")=={k:cfg["measurement_files"][k] for k in ("measure_public_domain.py","measurement.json")}
           and strict(files["controls-before.json"])=={"manifest":cfg["measurement_files"]["control_manifest.json"],
                                                       "files":expected_controls},
           "Every literal original and new measurement control is joined")
    for name,test,count in (("owned-cases.json","test_public_full.py",25),
                            ("shared-owned-cases.json","test_public_schedule.py",40)):
        r=strict(files[name])
        O.need(r.get("status")=="PASSED" and type(r.get("ran")) is int and r["ran"]==count
               and r.get("expected")==count and r.get("methods")==cfg["fixture_methods"][test]
               and r.get("failures")==[] and r.get("errors")==[] and r.get("skipped")==[]
               and r.get("native_execution") is False and r.get("production_authority") is None,
               "Complete literal owned fixture receipt")
    O.need(execution.get("status")=="SOURCE_AND65_CASES_ONLY_NATIVE_UNSELECTED"
           and execution.get("mode")=="source-measurement" and execution.get("source_only") is True
           and execution.get("native_execution") is False and execution.get("Root_acceptance") is None
           and execution.get("final_repository_acceptance") is False
           and execution.get("measurement")==O.pin(files["source-measurement.json"])
           and execution.get("measurement_input")==cfg["measurement_files"]["measurement.json"],
           "Complete source-only execution record")
    phases=execution.get("phases")
    O.need(isinstance(phases,list) and len(phases)==14
           and [r.get("name") for r in phases]==["owned-cases","shared-owned-cases"]+["git"]*12,
           "Only the exact fixture and ordinary Git phase domain")
    for index,row in enumerate(phases,1):
        prefix="phases/%03d-%s/"%(index,row["name"])
        O.need(row.get("receipt")==prefix+"receipt.json" and row.get("status")=="PASSED"
               and prefix+"receipt.json" in files and O.pin(files[prefix+"receipt.json"])==row.get("identity"),
               "Exact whole successful phase receipt")
        receipt=strict(files[prefix+"receipt.json"])
        O.need(receipt.get("status")=="PASSED" and receipt.get("returncode")==0
               and receipt.get("complete_streams") is True and receipt.get("overflow") is False
               and receipt.get("interrupted_signal") is None
               and receipt.get("cleanup",{}).get("killed")==[]
               and receipt.get("cleanup",{}).get("remaining")=={},"Successful complete source phase")
        for stream in ("stdout","stderr"):
            path=prefix+stream+".log";r=receipt.get("streams",{}).get(stream,{})
            O.need(path in files and O.pin(files[path])=={k:r.get(k) for k in ("bytes","sha256","git_blob")},
                   "Whole original phase stream")
    O.need(strict(files["native-call-index.json"])=={"calls":[],"count":0,"stream_bytes":0}
           and strict(files["calls.json"])=={"count":0,"bytes":0,"reserved":0}
           and files["calls.lock"]==b"" and not any(n.startswith("calls/") for n in files),
           "No compiler/checker call or replay ledger")
    before=strict(files["current-inputs-before.json"]);after=strict(files["current-inputs-after.json"])
    entries=before.get("files")
    O.need(isinstance(entries,dict) and before.get("source")==after.get("source")
           and entries==after.get("files") and after.get("unchanged") is True,"Whole before/after source inventory")
    for name,row in entries.items():
        O.need(isinstance(name,str) and isinstance(row,dict) and set(row)=={"mode","identity"}
               and row["mode"]=="100644" and identity(row["identity"]),"Complete typed source row")
    counts={"expected_input_files":len(entries),"expected_lean_files":sum(n.startswith("lean/") for n in entries),
            "expected_modules":sum(n.startswith("lean/P196/") and n.endswith(".lean") for n in entries),
            "expected_registry_fragments":sum(n.startswith("lean/registry.d/") and n.endswith(".json") for n in entries)}
    O.need(counts==cfg["expected_counts"],"Actual whole input counts")
    observed=strict(files["measured-counts.json"])
    O.need(observed.get("expected")==counts and observed.get("observed")==counts
           and observed.get("snapshot")==cfg["snapshot"] and observed.get("count_match") is True
           and observed.get("native_acceptance") is False,"Original complete count observation")
    graph=strict(files["current-graph-and-weights.json"]);domain=strict(files["current-source-domain.json"])
    modules={n[5:-5].replace("/","."):row["identity"]["sha256"] for n,row in entries.items()
             if n.startswith("lean/P196/") and n.endswith(".lean")}
    weights={n:entries["lean/"+n.replace(".","/")+".lean"]["identity"]["bytes"] for n in modules}
    O.need(graph.get("snapshot")==cfg["snapshot"] and set(graph.get("graph",{}))==set(modules)
           and graph.get("weights")==weights and domain.get("modules_sha256")==dict(sorted(modules.items()))
           and domain.get("snapshot")==cfg["snapshot"] and domain.get("counts")==counts
           and domain.get("native_acceptance") is False and domain.get("inherited_replay_keys")==0,
           "Complete current source graph/module/weight domain")
    four=schedule.P.plan(set(modules),graph["graph"],weights)
    shared=schedule.plan(set(modules),graph["graph"],weights)
    O.need(source_encoded(four)==files["current-four-plan.json"]
           and source_encoded(shared)==files["current-shared-plan.json"],
           "Literal complete planner outputs reproduce exactly from retained graph and weights")
    registry=strict(files["current-registry.json"])
    O.need({n for project in registry["projects"].values() for n in project["modules"]}==set(modules)
           and set(registry["allowed_axioms"])=={"Classical.choice","propext","Quot.sound"},
           "Complete literal registry module and allowed-axiom domain")
    registry_sha=hashlib.sha256(json.dumps(registry,sort_keys=True).encode()).hexdigest()
    tree_sha=hashlib.sha256(json.dumps({"modules":dict(sorted(modules.items())),"registry":registry_sha,
                                      "toolchain":"leanprover/lean4:v4.19.0"},sort_keys=True).encode()).hexdigest()
    O.need(graph.get("registry_sha256")==domain.get("registry_sha256")==registry_sha
           and graph.get("source_tree_sha256")==domain.get("source_tree_sha256")==tree_sha,
           "Whole merged registry and complete source-tree identities")
    O.need(before.get("source")=={"snapshot":cfg["snapshot"],"input_inventory":O.pin(source_encoded(entries)),
           "source_tree_sha256":tree_sha,"module_count":len(modules)},"Exact measured current source key")
    O.need(summary.get("files")=={n:O.pin(files[n]) for n in cfg["whole_output_names"]}
           and summary.get("delivery")==O.pin(files["delivery-index.json"])
           and summary.get("common_modules")==shared["common_modules"]
           and summary.get("exclusive_modules")==shared["exclusive_modules"]
           and summary.get("common_batches")==32 and summary.get("total_batches")==36
           and summary.get("graph_sha256")==shared["graph_sha256"]
           and summary.get("fresh_compilation_required")==len(modules)
           and summary.get("fresh_official_replays_required")==len(modules)
           and summary.get("literal_audits_required")==5,"Complete summary joins, with all native work still required")
    return {"status":"COMPLETE_SOURCE_MEASUREMENT_PRESERVED_NATIVE_UNSELECTED","source_conclusion":"success",
            "source_guard_satisfied":True,"counts":counts,"parts":part_result,
            "common_modules":shared["common_modules"],"exclusive_modules":shared["exclusive_modules"],
            "native_acceptance":False,"fresh_compilation_required":len(modules),
            "fresh_official_replays_required":len(modules),"literal_audits_required":5}

def persist_journal():
    O.journal()

def get_exact_git_blob(expected,bridge=False):
    O.need(identity(expected),"Exact finite Git read identity")
    if bridge:J["bridge_immutable_Git_reads"]+=1
    else:J["immutable_blob_readbacks"]+=1
    persist_journal()
    raw,location=O.request(O.API+"/git/blobs/"+expected["git_blob"],
                           2*expected["bytes"]+131072,auth=True)
    O.need(location is None,"No Git blob redirect")
    return decode_git_blob(raw,expected)

def post_verified(role,raw,binary=False):
    expected=O.pin(raw)
    if expected["git_blob"] in BY_BLOB:
        prior=BY_BLOB[expected["git_blob"]]
        O.need(prior["identity"]==expected,"Exact whole-byte immutable alias")
        PUBLISHED[role]={"identity":expected,"whole_readback":True,"same_blob_as":prior["role"]}
        return expected
    O.need(J["immutable_blob_create_intents"]<CONFIG["limits"]["max_blob_writes"],"Finite immutable write budget")
    J["immutable_blob_create_intents"]+=1
    J["pending_immutable_write"]={"role":role,"identity":expected,"state":"INTENT_NO_RETRY"}
    persist_journal()
    acknowledged=O.post_blob(role,raw,binary=binary)
    O.need(acknowledged==expected,"Whole immutable acknowledgement")
    J["pending_immutable_write"]["state"]="ACKNOWLEDGED_READBACK_PENDING"
    persist_journal()
    O.need(get_exact_git_blob(expected)==raw,"Whole immutable Git readback")
    PUBLISHED[role]={"identity":expected,"whole_readback":True}
    BY_BLOB[expected["git_blob"]]={"identity":expected,"role":role}
    J["pending_immutable_write"]=None
    persist_journal()
    return expected

def retain_archive(raw):
    whole=post_verified("archive/original.zip",raw,binary=True)
    parts=[]
    for start in range(0,len(raw),196608):
        block=raw[start:start+196608];encoded=base64.b64encode(block)+b"\n"
        name="archive/base64/%04d.txt"%len(parts)
        saved=post_verified(name,encoded)
        O.need(base64.b64decode(encoded[:-1],validate=True)==block,"Whole raw archive part inverse")
        parts.append({"offset":start,"end":start+len(block),"raw_identity":O.pin(block),
                      "base64_identity":saved,"role":name})
    O.need(sum(p["raw_identity"]["bytes"] for p in parts)==len(raw),"Complete original archive part span")
    envelope={"schema":"p196.public-full.same-run-archive-envelope.v1","binary":whole,
              "encoding":"base64; each UTF-8 part has one terminal LF","parts":parts,
              "native_acceptance":False}
    return post_verified("archive/envelope.json",O.encoded(envelope))

def validate_custody_cases(raw,cfg):
    row=strict(raw)
    names=sorted(re.findall(r"^    def (test[^ (]+)\(self\):",
                           Path(__file__).with_name("test_publish_measurement.py").read_text("utf-8"),re.M))
    O.need(row.get("schema")=="p196.public-full.custody-owned-cases.v1"
           and row.get("status")=="PASSED" and row.get("ran")==row.get("expected")==12
           and type(row.get("ran")) is int and row.get("methods")==names and len(names)==12
           and row.get("failures")==[] and row.get("errors")==[] and row.get("skipped")==[]
           and row.get("publisher_source")==O.pin(Path(__file__).read_bytes())
           and row.get("test_source")==cfg["custody_test_source"]
           and row.get("native_execution") is False and row.get("endpoint_requests")==0,
           "Exact current twelve local custody cases before any endpoint")
    return row

def main():
    global EVIDENCE,CONFIG
    parser=argparse.ArgumentParser()
    parser.add_argument("--evidence",required=True);parser.add_argument("--cases",required=True)
    args=parser.parse_args()
    config_path=Path(__file__).with_name("custody.json")
    raw_config=config_path.read_bytes()
    O.need(O.pin(raw_config)==CONFIG_PIN,"Complete fixed custody input")
    CONFIG=strict(raw_config)
    O.need(CONFIG.get("schema")=="p196.public-full.same-run-measurement-custody-input.v1"
           and CONFIG.get("native_acceptance") is False
           and CONFIG.get("original_native_product_ZIP_requests")==0
           and CONFIG.get("original_artifact_endpoint_requests")==0 and CONFIG.get("remote_ref_writes")==0,
           "Explicit immutable evidence scope")
    limit=CONFIG["limits"]
    resource.setrlimit(resource.RLIMIT_CPU,(limit["cpu_seconds"],limit["cpu_seconds"]))
    resource.setrlimit(resource.RLIMIT_AS,(limit["address_space_bytes"],limit["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_STACK,(limit["stack_bytes"],limit["stack_bytes"]))
    resource.setrlimit(resource.RLIMIT_FSIZE,(limit["local_file_bytes"],limit["local_file_bytes"]))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    def deadline(signum,frame):raise TimeoutError("Finite immutable custody wall")
    signal.signal(signal.SIGALRM,deadline);signal.alarm(limit["wall_seconds"])
    p=provider(os.environ,CONFIG)
    expected_self={Path(__file__).name:O.pin(Path(__file__).read_bytes()),
                   "custody.json":CONFIG_PIN,"immutable_custody_helpers.py":HELPER_PIN,
                   "test_publish_measurement.py":CONFIG["custody_test_source"]}
    for name,want in expected_self.items():
        path=Path(__file__).with_name(name)
        O.need(path.is_file() and not path.is_symlink() and O.pin(path.read_bytes())==want,"Whole current custody control")
    planners=load_planners(CONFIG)
    cases_path=Path(args.cases).resolve()
    O.need(cases_path.is_file() and not cases_path.is_symlink() and cases_path.stat().st_size<=1048576,
           "Whole bounded local case receipt")
    cases_raw=cases_path.read_bytes();cases=validate_custody_cases(cases_raw,CONFIG)
    temporary=Path(os.environ["RUNNER_TEMP"]).resolve()
    EVIDENCE=Path(args.evidence).resolve()
    O.need(EVIDENCE.is_relative_to(temporary) and EVIDENCE!=temporary and not EVIDENCE.exists(),
           "Fresh external owned custody evidence")
    EVIDENCE.mkdir(mode=0o700,parents=False)
    O.EVIDENCE=EVIDENCE;O.JOURNAL=J;O.CREATED={}
    persist_journal()
    O.save("owned-cases.json",cases_raw)
    outputs={"artifact_id":os.environ.get("P196_ARTIFACT_ID",""),
             "artifact_digest":os.environ.get("P196_ARTIFACT_DIGEST",""),
             "artifact_name":os.environ.get("P196_ARTIFACT_NAME",""),
             "upload_outcome":os.environ.get("P196_UPLOAD_OUTCOME",""),
             "source_conclusion":os.environ.get("P196_SOURCE_JOB_RESULT","")}
    O.need(re.fullmatch("[1-9][0-9]*",outputs["artifact_id"])
           and re.fullmatch("[0-9a-f]{64}",outputs["artifact_digest"]),
           "Complete finite upload output selectors")
    run,run_raw=O.api_json("/actions/runs/"+p["GITHUB_RUN_ID"],"same-run")
    jobs,jobs_raw=O.api_json("/actions/runs/"+p["GITHUB_RUN_ID"]+"/attempts/"+p["GITHUB_RUN_ATTEMPT"]+
                           "/jobs?per_page=100&page=1","same-run-jobs")
    artifact,artifact_raw=O.api_json("/actions/artifacts/"+outputs["artifact_id"],"same-run-artifact")
    run=strict(run_raw);jobs=strict(jobs_raw);artifact=strict(artifact_raw)
    source_job=metadata_binding(run,jobs,artifact,outputs,p,CONFIG)
    O.need(J["same_run_ZIP_requests"]==0,"One current artifact request only")
    J["same_run_ZIP_requests"]=1;persist_journal()
    raw,location=O.request(O.API+"/actions/artifacts/"+outputs["artifact_id"]+"/zip",
                          artifact["size_in_bytes"],auth=True,redirect=True)
    if location is not None:
        url=urllib.parse.urlsplit(location)
        O.need(url.scheme=="https" and not url.username and not url.password and isinstance(url.hostname,str)
               and (url.hostname.endswith(".blob.core.windows.net") or url.hostname.endswith(".actions.githubusercontent.com")
                    or url.hostname.endswith(".githubusercontent.com")),"Authorized signed same-run artifact host")
        O.need(J["signed_download_requests"]==0,"One signed storage request only")
        J["signed_download_requests"]=1;J["signed_download_host"]=url.hostname;persist_journal()
        raw,next_location=O.request(location,artifact["size_in_bytes"],auth=False)
        O.need(next_location is None,"No further signed artifact redirect")
    O.need(len(raw)==artifact["size_in_bytes"] and hashlib.sha256(raw).hexdigest()==outputs["artifact_digest"],
           "Whole same-run ZIP size and uploaded digest")
    O.save("original.zip",raw)
    archive_envelope=retain_archive(raw)
    # This bridge reads an already-retained immutable Git object, never an original artifact endpoint.
    bridge_expected=CONFIG["bridge"]["identity"]
    O.need(J["bridge_immutable_Git_reads"]==0,"One exact retained Git bridge read")
    bridge=get_exact_git_blob(bridge_expected,bridge=True)
    bridge_text=base64.b64encode(bridge)+b"\n"
    O.need(base64.b64decode(bridge_text[:-1],validate=True)==bridge,"Complete retained ZIP UTF-8 inverse")
    bridge_pin=post_verified("bridge/retained6545-original.base64.txt",bridge_text)
    bridge_record={"schema":"p196.public-full.retained-Git-binary-bridge.v1","original":bridge_expected,
                   "base64_utf8":bridge_pin,"encoding":"ASCII base64 with one terminal LF",
                   "source_receipt":CONFIG["bridge"]["source_receipt"],"whole_inverse":True,
                   "original_artifact_endpoint_requests":0,"native_acceptance":False}
    post_verified("bridge/receipt.json",O.encoded(bridge_record))
    files,inventory,total=archive_members(raw,CONFIG)
    O.save("complete-member-inventory.json",O.encoded({"members":inventory,"expanded_bytes":total,
                                                     "all_regular_member_CRCs_read":True}))
    for name,body in sorted(files.items()):
        post_verified("measurement/"+name,body)
    for role,body in (("providers/same-run.json",run_raw),("providers/same-run-jobs.json",jobs_raw),
                      ("providers/same-run-artifact.json",artifact_raw),("custody-owned-cases.json",cases_raw),
                      ("complete-member-inventory.json",(EVIDENCE/"complete-member-inventory.json").read_bytes())):
        post_verified(role,body)
    try:
        assessment=validate_measurement(files,source_job,p,CONFIG,planners)
    except (ValueError,KeyError,TypeError,AssertionError) as error:
        assessment={"status":"REJECTED_SOURCE_MEASUREMENT_DATA_RETAINED","source_guard_satisfied":False,
                    "error_type":type(error).__name__,"error":str(error),"native_acceptance":False}
    assessment_pin=post_verified("source-assessment.json",O.encoded(assessment))
    for name,want in expected_self.items():
        O.need(O.pin(Path(__file__).with_name(name).read_bytes())==want,"Custody source unchanged")
    load_planners(CONFIG)
    persist_journal()
    post_verified("request-journal.json",(EVIDENCE/"request-journal.json").read_bytes())
    receipt={"schema":"p196.public-full.same-run-measurement-immutable-custody.v1",
             "status":assessment["status"],"custody_provider":p,"source_job":source_job,
             "source_measurement_input":CONFIG["measurement_files"]["measurement.json"],
             "measurement_source":CONFIG["measurement_source"],"custody_controls":expected_self,
             "uploaded_outputs":outputs,"artifact_metadata":O.pin(artifact_raw),
             "whole_archive":O.pin(raw),"archive_envelope":archive_envelope,
             "complete_members":len(inventory),"expanded_bytes":total,"all_regular_member_CRCs_read":True,
             "source_assessment":assessment_pin,"source_guard_satisfied":assessment["source_guard_satisfied"],
             "retained_Git_binary_bridge":bridge_record,"published":copy.deepcopy(PUBLISHED),"journal":dict(J),
             "native_acceptance":False,"Root_native_acceptance":None,"remote_ref_writes":0,
             "permission_qualification":CONFIG["permission_qualification"]}
    receipt_raw=O.encoded(receipt);O.save("custody.json",receipt_raw)
    receipt_pin=post_verified("custody.json",receipt_raw)
    result={"receipt":receipt_pin,"assessment":assessment_pin,"source_conclusion":source_job["conclusion"],
            "source_guard_satisfied":assessment["source_guard_satisfied"],"whole_archive":O.pin(raw),
            "archive_envelope":archive_envelope,"retained_Git_bridge":bridge_pin,
            "members":len(inventory),"immutable_blob_writes":J["immutable_blob_create_intents"],
            "original_artifact_endpoint_requests":0,"original_native_product_ZIP_requests":0,
            "native_acceptance":False,"remote_ref_writes":0}
    O.need(len(O.encoded(result))<=32768,"Compact custody identity receipt")
    print("P196_FULL_SOURCE_MEASUREMENT_CUSTODY "+json.dumps(result,sort_keys=True,separators=(",",":")),flush=True)
    return 1 if assessment["status"]=="REJECTED_SOURCE_MEASUREMENT_DATA_RETAINED" else 0

if __name__=="__main__":
    try:
        raise SystemExit(main())
    except SystemExit:
        raise
    except BaseException as error:
        if EVIDENCE is not None and EVIDENCE.exists():
            failure={"schema":"p196.public-full.same-run-custody-failure.v1","error_type":type(error).__name__,
                     "journal":dict(J),"published":copy.deepcopy(PUBLISHED),
                     "native_acceptance":False,"remote_ref_writes":0}
            raw=O.encoded(failure);(EVIDENCE/"failure.json").write_bytes(raw)
            # An uncertain write is retained; it is never retried.
            if not isinstance(error,(TimeoutError,KeyboardInterrupt)) and J.get("pending_immutable_write") is None:
                try:
                    failed=post_verified("custody-failure.json",raw)
                    print("P196_FULL_CUSTODY_FAILURE_IDENTITY "+json.dumps(failed,sort_keys=True),flush=True)
                except BaseException:
                    pass
        print("P196_FULL_SOURCE_MEASUREMENT_CUSTODY_FAILED "+type(error).__name__,file=sys.stderr,flush=True)
        raise SystemExit(1)
    finally:
        signal.alarm(0)
