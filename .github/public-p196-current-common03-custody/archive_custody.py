#!/usr/bin/env python3
"""Preserve one exact failed common03 diagnostic archive; no native or product admission."""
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

CONFIG_PIN = {"bytes":18928,"sha256":"aa44fc1b3b7f0a9727beb76b0a90b65c013fb9315479ac73694cbde07cfdbeb4","git_blob":"e176f9a7c7e3a009a4c83d49862d7303db67a31c"}
PRIOR_PUBLISHER_PIN = {"bytes":35246,"sha256":"f3f2d09cf663960cabe74d99da94f327ec6923338f761252d81f3960ddc328f6","git_blob":"1eee6e9f7f3f1d9e0eb26698f653d0842103b4a0"}
PRIOR_HELPER_PIN = {"bytes":13351,"sha256":"4c01edc7730aacebcf2004a5c1921d05165654c5f389fa0eb7763aeac27d5617","git_blob":"7a25652c7b04949e34d5268930c4c6a98a8bb0de"}
RAW_ARCHIVE_PART_BYTES = 196608

def local_pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def load_transport():
    folder=Path(__file__).resolve().parent.parent/"public-p196-full-domain-custody"
    for name,wanted in (("publish_measurement.py",PRIOR_PUBLISHER_PIN),
                        ("immutable_custody_helpers.py",PRIOR_HELPER_PIN)):
        path=folder/name
        if not path.is_file() or path.is_symlink() or local_pin(path.read_bytes())!=wanted:
            raise ValueError("Whole literal custody transport")
    spec=importlib.util.spec_from_file_location("p196_original_diagnostic_transport",folder/"publish_measurement.py")
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    return value

M=load_transport()
O=M.O
CONFIG=None
EVIDENCE=None

def provider(environment,cfg):
    keys=("GITHUB_REPOSITORY","GITHUB_REF","GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT",
          "GITHUB_RUN_NUMBER","GITHUB_WORKFLOW","GITHUB_JOB","GITHUB_EVENT_NAME")
    p={key:environment.get(key) for key in keys}
    O.need(p["GITHUB_REPOSITORY"]==cfg["repository"] and p["GITHUB_REF"]==cfg["branch"]
           and p["GITHUB_WORKFLOW"]==cfg["workflow"] and p["GITHUB_JOB"]==cfg["custody_job"]
           and p["GITHUB_EVENT_NAME"]=="push" and p["GITHUB_RUN_ATTEMPT"]=="1"
           and p["GITHUB_RUN_NUMBER"]=="1"
           and re.fullmatch("[1-9][0-9]*",p["GITHUB_RUN_ID"] or "")
           and re.fullmatch("[0-9a-f]{40}",p["GITHUB_SHA"] or ""),"One first-attempt diagnostic custody provider")
    return p

def original_metadata(run,job,artifact,cfg):
    s=cfg["original"]
    for value in (run.get("id"),run.get("run_attempt"),job.get("id"),job.get("run_id"),
                  job.get("run_attempt"),artifact.get("id"),artifact.get("size_in_bytes")):
        O.need(type(value) is int,"Strict original provider integer")
    O.need(run["id"]==s["run"] and run["run_attempt"]==s["attempt"]
           and run.get("head_sha")==s["head"] and run.get("event")=="push"
           and run.get("head_branch")==cfg["branch"].removeprefix("refs/heads/")
           and run.get("name")==s["workflow"] and run.get("path")==s["workflow_path"],
           "Exact original native run; ongoing later jobs are not reclassified")
    repository=run.get("repository",{})
    O.need(type(repository.get("id")) is int and repository["id"]==cfg["repository_id"]
           and repository.get("full_name")==cfg["repository"],"Exact original repository")
    O.need(job["id"]==s["job"] and job["run_id"]==s["run"]
           and job["run_attempt"]==s["attempt"] and job.get("head_sha")==s["head"]
           and job.get("name")==s["job_name"] and job.get("status")=="completed"
           and job.get("conclusion")=="failure","Exact terminal common03 failure as original data only")
    O.need(artifact["id"]==s["artifact"] and artifact.get("name")==s["name"]
           and artifact.get("expired") is False and artifact["size_in_bytes"]==s["bytes"]
           and artifact.get("digest")=="sha256:"+s["sha256"],"Exact selected diagnostic artifact")
    wr=artifact.get("workflow_run",{})
    O.need(type(wr.get("id")) is int and wr["id"]==s["run"] and wr.get("head_sha")==s["head"]
           and type(wr.get("repository_id")) is int and wr["repository_id"]==cfg["repository_id"]
           and type(wr.get("head_repository_id")) is int and wr["head_repository_id"]==cfg["repository_id"],
           "Whole diagnostic artifact original producer")
    return {"run":s["run"],"attempt":s["attempt"],"job":s["job"],"job_name":s["job_name"],
            "head":s["head"],"original_job_conclusion":"failure","native_acceptance":False}

def once(key):
    O.need(key in M.J["original_requests"] and M.J["original_requests"][key]==0,
           "One selected original request with no retry")
    M.J["original_requests"][key]=1
    if key=="ZIP":M.J["original_artifact_endpoint_requests"]=1
    M.persist_journal()

def fetch_original_metadata(cfg):
    s=cfg["original"];values={};raws={}
    for key,path in (("run","/actions/runs/"+str(s["run"])),
                     ("job","/actions/jobs/"+str(s["job"])),
                     ("artifact","/actions/artifacts/"+str(s["artifact"]))):
        once(key)
        _,raw=O.api_json(path,"original-"+key)
        values[key]=M.strict(raw);raws[key]=raw
    original_metadata(values["run"],values["job"],values["artifact"],cfg)
    return values,raws

def fetch_original_archive(cfg):
    s=cfg["original"]
    once("ZIP")
    raw,location=O.request(O.API+"/actions/artifacts/"+str(s["artifact"])+"/zip",
                          s["bytes"],auth=True,redirect=True)
    if location is not None:
        url=urllib.parse.urlsplit(location)
        O.need(url.scheme=="https" and not url.username and not url.password
               and isinstance(url.hostname,str)
               and (url.hostname.endswith(".blob.core.windows.net")
                    or url.hostname.endswith(".actions.githubusercontent.com")
                    or url.hostname.endswith(".githubusercontent.com")),"Exact signed diagnostic storage host")
        once("storage");M.J["signed_download_requests"]=1
        M.J["signed_download_host"]=url.hostname;M.persist_journal()
        raw,next_location=O.request(location,s["bytes"],auth=False)
        O.need(next_location is None,"No second storage redirect")
    O.need(len(raw)==s["bytes"] and hashlib.sha256(raw).hexdigest()==s["sha256"],
           "Whole original diagnostic ZIP size and digest")
    O.save("original.zip",raw)
    return raw

def publication_budget(cfg,files):
    s=cfg["original"];limit=cfg["limits"]
    O.need(type(files) is int and files==s["regular_files"]
           and 0<files<=limit["members"],"Exact reported diagnostic file domain")
    parts=(s["bytes"]+RAW_ARCHIVE_PART_BYTES-1)//RAW_ARCHIVE_PART_BYTES
    # Binary ZIP, exact base64 parts/envelope, each member, inventory, three providers,
    # three case reports, assessment, journal, receipt; reserve one failure publication.
    success=1+parts+1+files+1+3+3+1+1+1
    O.need(0<s["bytes"]<=limit["zip_bytes"] and parts<=limit["max_parts"]
           and success+1<=limit["max_blob_writes"],"Complete finite immutable publication budget")
    return {"regular_files":files,"archive_parts":parts,"success_blob_writes_upper_bound":success,
            "including_failure_blob_writes_upper_bound":success+1,
            "max_blob_writes":limit["max_blob_writes"]}

def retain_original_archive(raw,cfg):
    whole=M.post_verified("archive/original.zip",raw,binary=True)
    parts=[]
    for offset in range(0,len(raw),RAW_ARCHIVE_PART_BYTES):
        block=raw[offset:offset+RAW_ARCHIVE_PART_BYTES];encoded=base64.b64encode(block)+b"\n"
        role="archive/base64/%04d.txt"%len(parts)
        saved=M.post_verified(role,encoded)
        O.need(base64.b64decode(encoded[:-1],validate=True)==block,"Whole raw archive part inverse")
        parts.append({"offset":offset,"end":offset+len(block),"raw_identity":O.pin(block),
                      "base64_identity":saved,"role":role})
    O.need(sum(row["raw_identity"]["bytes"] for row in parts)==len(raw),"Complete original archive part span")
    envelope={"schema":"p196.public-native-diagnostic.archive-envelope.v1","original":cfg["original"],
              "binary":whole,"encoding":"base64; each UTF-8 part has one terminal LF","parts":parts,
              "complete_raw_binary_inverse":True,"native_acceptance":False}
    return M.post_verified("archive/envelope.json",O.encoded(envelope))

def diagnostic_members(raw,cfg):
    limit=cfg["limits"];O.MAX_MEMBER=limit["member_bytes"]
    O.MAX_TOTAL=limit["expanded_bytes"];O.MAX_MEMBERS=limit["members"]
    files={};inventory=[];total=0
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        infos=z.infolist()
        O.need(0<len(infos)<=O.MAX_MEMBERS,"Bounded complete diagnostic entry domain")
        names=[O.ordinary_member(info) for info in infos]
        O.need(len(names)==len(set(names)),"No duplicate diagnostic entry")
        O.need(all(all(32<=ord(char)<127 for char in name) for name in names),
               "Plain diagnostic member paths")
        regular={info.filename for info in infos if not info.is_dir()}
        O.need(len(regular)==cfg["original"]["regular_files"],"Exact selected original diagnostic file count")
        for name in names:
            bits=name.rstrip("/").split("/")
            O.need(not any("/".join(bits[:i]) in regular for i in range(1,len(bits))),
                   "No diagnostic file/directory collision")
        for info in infos:
            if info.is_dir():
                inventory.append({"path":info.filename,"directory":True,"bytes":0,"crc32":info.CRC})
                continue
            total+=info.file_size
            O.need(total<=limit["expanded_bytes"] and total<=limit["total_output_bytes"],
                   "Unchanged expanded and complete member-output byte bounds")
            chunks=[];size=0
            with z.open(info,"r") as member:
                while True:
                    block=member.read(1048576)
                    if not block:break
                    size+=len(block);O.need(size<=info.file_size,"Exact diagnostic member expansion")
                    chunks.append(block)
            body=b"".join(chunks)
            O.need(size==info.file_size,"Complete diagnostic member CRC and size")
            try:body.decode("utf-8","strict");encoding="utf-8"
            except UnicodeDecodeError:encoding="binary"
            files[info.filename]=body
            inventory.append({"path":info.filename,"directory":False,"identity":O.pin(body),
                              "crc32":info.CRC,"compressed_bytes":info.compress_size,"encoding":encoding})
    O.need(len(files)==cfg["original"]["regular_files"],"Complete decoded file domain")
    return files,inventory,total

def body_json(files,path,expected=None):
    O.need(path in files,"Required original diagnostic member: "+path)
    raw=files[path]
    if expected is not None:O.need(M.identity(expected) and O.pin(raw)==expected,"Whole original member join: "+path)
    value=M.strict(raw)
    O.need(isinstance(value,dict),"Original diagnostic JSON object: "+path)
    return value

def joined_receipt(files,path,expected):
    O.need(M.identity(expected),"Complete original receipt identity is required")
    value=body_json(files,path,expected)
    streams=value.get("streams")
    O.need(isinstance(streams,dict) and set(streams)=={"stdout","stderr"},"Complete original stream domain")
    joined={};total=0
    prefix=path.rsplit("/",1)[0]+"/"
    for name in ("stdout","stderr"):
        row=streams[name];O.need(isinstance(row,dict),"Typed original stream row")
        pin={key:row.get(key) for key in ("bytes","sha256","git_blob")}
        member=prefix+name+".log"
        O.need(M.identity(pin) and member in files and O.pin(files[member])==pin,
               "Whole original child stream: "+member)
        joined[member]=pin;total+=pin["bytes"]
    O.need(type(value.get("returncode")) is int,"Strict original child exit code")
    return value,joined,total

def diagnostic_namespace(files,cfg):
    selected=cfg["diagnostic_namespace"]
    O.need(selected=={"evidence_prefix":"p196-public-evidence/",
                     "side_members":["p196-public-runtime/diagnostic-census.json","public-shared-delivery.json"],
                     "success_only_files_absent":["native-call-index.json","inputs-after.json"]},
           "Exact observed archive namespace and absent success-only records")
    prefix=selected["evidence_prefix"];logical={};side={}
    for path,raw in files.items():
        if path.startswith(prefix):
            name=path[len(prefix):]
            O.need(name and not name.startswith("/") and all(x not in ("",".","..") for x in name.split("/"))
                   and name not in logical,"One exact evidence namespace without collisions")
            logical[name]=raw
        else:
            O.need(path in selected["side_members"] and path not in side,"Only the two retained original side members")
            side[path]=raw
    O.need(set(side)==set(selected["side_members"]),"Complete exact original side-member domain")
    census=M.strict(side["p196-public-runtime/diagnostic-census.json"])
    O.need(isinstance(census,dict) and census.get("schema")=="p196.public-full.complete-diagnostics.v1"
           and type(census.get("file_count")) is int and census["file_count"]==len(logical)
           and type(census.get("total_bytes")) is int
           and census["total_bytes"]==sum(map(len,logical.values()))
           and census.get("native_scope")=="FAILED_OR_INCOMPLETE"
           and census.get("Root_acceptance") is None,"Complete original failed-job diagnostic census")
    declared=census.get("files")
    O.need(isinstance(declared,dict) and set(declared)==set(logical)
           and all(M.identity(pin) and pin==O.pin(logical[name]) for name,pin in declared.items()),
           "Every original evidence member and typed identity matches the whole original census")
    delivery=M.strict(side["public-shared-delivery.json"])
    O.need(isinstance(delivery,dict),"Retained original delivery metadata only")
    return logical,[{"path":name,"identity":O.pin(side[name]),"data_only":True}
                    for name in selected["side_members"]]


def inspect_diagnostics(archive_files,cfg):
    files,side=diagnostic_namespace(archive_files,cfg);s=cfg["original"]
    execution=body_json(files,"execution.json",s["execution"])
    expected_provider={"GITHUB_REPOSITORY":cfg["repository"],"GITHUB_REF":cfg["branch"],
                       "GITHUB_SHA":s["head"],"GITHUB_RUN_ID":str(s["run"]),
                       "GITHUB_RUN_ATTEMPT":str(s["attempt"]),"GITHUB_WORKFLOW":s["workflow"],
                       "GITHUB_JOB":s["job_name"],"GITHUB_EVENT_NAME":"push"}
    O.need(execution.get("schema")=="p196.public-full.execution.v1"
           and execution.get("status")==s["execution_status"]=="FAILED_OR_INCOMPLETE"
           and execution.get("mode")=="compile" and type(execution.get("partition")) is int
           and execution["partition"]==s["partition"]==3
           and execution.get("provider")==expected_provider and execution.get("snapshot")==s["snapshot"],
           "Exact original common03 failed execution identity and provider")
    O.need(execution.get("Root_acceptance") is None and execution.get("final_repository_acceptance") is False
           and execution.get("private_restore") is False and execution.get("protected_cache_selected") is False
           and execution.get("Serotine_ownership_granted") is False and execution.get("remote_ref_writes") is False,
           "Original failure and authority qualifications remain literal")
    O.need(execution.get("final_cleanup")=={"killed":[],"remaining":{}},
           "Original completed cleanup remains bound; no new process is run")
    phases=execution.get("phases")
    O.need(isinstance(phases,list) and type(s["phase_count"]) is int
           and len(phases)==s["phase_count"]==16,"Exact sixteen original phases before failure")
    phase_rows=[];phase_paths=set()
    for number,row in enumerate(phases,1):
        O.need(isinstance(row,dict) and isinstance(row.get("name"),str)
               and re.fullmatch("[A-Za-z0-9_-]+",row["name"]),"Ordinary original phase name")
        path="phases/%03d-%s/receipt.json"%(number,row["name"])
        O.need(row.get("receipt")==path and path not in phase_paths,"Ordered original phase receipt domain")
        receipt,streams,_=joined_receipt(files,path,row.get("identity"));phase_paths.add(path)
        O.need(receipt.get("status")==row.get("status"),"Original phase status equality")
        if number<16:
            O.need(receipt.get("status")=="PASSED" and receipt["returncode"]==0,
                   "All original pre-build phases completed")
        else:
            required=s["failed_phase"];parent=path.rsplit("/",1)[0]+"/"
            O.need(path==required["path"] and O.pin(files[path])==required["identity"]
                   and receipt.get("status")=="FAILED" and receipt["returncode"]==1
                   and streams[parent+"stdout.log"]==required["stdout"]
                   and streams[parent+"stderr.log"]==required["stderr"],
                   "Exact known failed build receipt and whole315247-byte output")
        phase_rows.append({"path":path,"identity":O.pin(files[path]),"status":receipt.get("status"),
                           "returncode":receipt["returncode"],"streams":streams})
    O.need({name for name in files if name.startswith("phases/") and name.endswith("/receipt.json")}==phase_paths,
           "No omitted or additional original phase receipt")
    O.need("driver-error.txt" in files and O.pin(files["driver-error.txt"])==s["driver_error"],
           "Whole original driver traceback preserved")
    for path in cfg["diagnostic_namespace"]["success_only_files_absent"]:
        O.need(path not in files,"Known failed build did not reach success-only producer record: "+path)
    state=body_json(files,"calls.json")
    O.need(type(state.get("count")) is int and 0<=state["count"]<=cfg["limits"]["members"]
           and type(state.get("reserved")) is int and state["reserved"]==0
           and files.get("calls.lock")==b"","Complete original native-call state and released reservation")
    call_rows=[];call_files=set();stream_total=0
    for number in range(1,state["count"]+1):
        path="calls/call-%05d/receipt.json"%number
        O.need(path in files,"Complete ordered retained original call receipt")
        receipt,streams,amount=joined_receipt(files,path,O.pin(files[path]))
        metadata=receipt.get("metadata")
        O.need(isinstance(metadata,dict) and isinstance(metadata.get("kind"),str),
               "Original native-call metadata remains data")
        call_files.add(path);call_files.update(streams);stream_total+=amount
        call_rows.append({"path":path,"identity":O.pin(files[path]),"kind":metadata["kind"],
                          "returncode":receipt["returncode"],"status":receipt.get("status"),"streams":streams,
                          "compilation_module":metadata.get("compilation_module"),
                          "compilation_source_before":metadata.get("compilation_source_before"),
                          "compilation_source_after":metadata.get("compilation_source_after"),
                          "original_arguments":metadata.get("original_arguments"),
                          "native":metadata.get("native"),"object_before":metadata.get("object_before"),
                          "object_after":metadata.get("object_after")})
    O.need({name for name in files if name.startswith("calls/")}==call_files,
           "Complete original call receipt/stream census, not an invented successful index")
    O.need(type(state.get("bytes")) is int and state["bytes"]==stream_total,
           "Complete original native-stream byte accounting")
    fixtures=[]
    for name,test,count in (("owned-cases.json","test_public_full.py",25),
                            ("shared-owned-cases.json","test_public_schedule.py",40)):
        row=body_json(files,name)
        O.need(row.get("status")=="PASSED" and type(row.get("ran")) is int and row["ran"]==count
               and type(row.get("expected")) is int and row["expected"]==count
               and row.get("methods")==cfg["original_fixture_methods"][test]
               and row.get("failures")==[] and row.get("errors")==[] and row.get("skipped")==[]
               and row.get("native_execution") is False and row.get("production_authority") is None,
               "Whole original fixture receipt without native promotion")
        fixtures.append({"path":name,"identity":O.pin(files[name]),"original_cases":count})
    for name in ("controls-before.json","inputs-before.json","source-rules.json"):
        body_json(files,name)
    return {"schema":"p196.public-native-diagnostic.data-inspection.v1",
            "status":"COMPLETE_ORIGINAL_DIAGNOSTIC_DATA_PRESERVED","execution":s["execution"],
            "original_job_conclusion":"failure","original_execution_status":execution["status"],
            "original_snapshot":s["snapshot"],"original_phases":phase_rows,"original_calls":call_rows,
            "original_call_count":len(call_rows),"original_native_stream_bytes":stream_total,
            "original_native_call_index_present":False,"derived_call_census_from_complete_original_receipts":True,
            "original_inputs_after_present":False,"current_source_unchanged_not_inferred":True,
            "original_fixture_reports":fixtures,"original_execution_provider":expected_provider,
            "original_evidence_prefix":cfg["diagnostic_namespace"]["evidence_prefix"],
            "complete_side_members":side,"driver_error":s["driver_error"],
            "current_native_invocations":0,"native_acceptance":False,"Root_native_acceptance":None,
            "official_replay_acceptance":None,"full_product_admission":None,"final_repository_acceptance":False,
            "qualification":"Whole failed original data only. Success-only index/input-after files are absent; the complete original call census is derived without replay or acceptance. No product/cache restore or new native call."}


def verify_controls(cfg):
    root=Path(__file__).resolve().parents[2]
    expected=dict(cfg["prior_controls"])
    package=".github/public-p196-current-common03-custody/"
    expected[package+"archive_custody.py"]=O.pin(Path(__file__).read_bytes())
    expected[package+"custody.json"]=CONFIG_PIN
    expected[package+"test_archive_custody.py"]=cfg["test_source"]
    for name,wanted in expected.items():
        path=root/name
        O.need(path.is_file() and not path.is_symlink() and path.resolve()==path.absolute()
               and M.identity(wanted) and O.pin(path.read_bytes())==wanted,"Whole fixed custody control: "+name)
    return expected

def validate_new_cases(raw,cfg):
    row=M.strict(raw);names=cfg["case_names"]
    O.need(row.get("schema")=="p196.public-native-diagnostic.custody-cases.v1"
           and row.get("status")=="PASSED" and type(row.get("ran")) is int
           and type(row.get("expected")) is int and row["ran"]==row["expected"]==len(names)
           and row.get("methods")==names and row.get("started_ids")==names and row.get("passed_ids")==names
           and row.get("failures")==[] and row.get("errors")==[] and row.get("skipped")==[]
           and row.get("expected_failures")==[] and row.get("unexpected_successes")==[]
           and row.get("custody_source")==O.pin(Path(__file__).read_bytes())
           and row.get("test_source")==cfg["test_source"] and row.get("configuration")==CONFIG_PIN
           and row.get("native_execution") is False and type(row.get("endpoint_requests")) is int
           and row["endpoint_requests"]==0,"Complete exact new custody cases before endpoint access")
    return row

def validate_prior_domain_cases(raw,cfg):
    row=M.strict(raw);names=cfg["prior_domain_case_names"];pins=cfg["prior_domain_source"]
    O.need(row.get("schema")=="p196.public-native-diagnostic.custody-cases.v1"
           and row.get("status")=="PASSED" and type(row.get("ran")) is int
           and type(row.get("expected")) is int and row["ran"]==row["expected"]==len(names)==20
           and row.get("methods")==names and row.get("started_ids")==names and row.get("passed_ids")==names
           and row.get("failures")==[] and row.get("errors")==[] and row.get("skipped")==[]
           and row.get("expected_failures")==[] and row.get("unexpected_successes")==[]
           and row.get("custody_source")==pins["reader"] and row.get("test_source")==pins["tests"]
           and row.get("configuration")==pins["configuration"]
           and row.get("native_execution") is False and type(row.get("endpoint_requests")) is int
           and row["endpoint_requests"]==0,"All twenty literal prior diagnostic cases passed before acquisition")
    return row


def read_case(path):
    path=Path(path).resolve()
    O.need(path.is_file() and not path.is_symlink() and path.stat().st_size<=1048576,"Whole bounded local case receipt")
    return path.read_bytes()

def main():
    global CONFIG,EVIDENCE
    parser=argparse.ArgumentParser()
    parser.add_argument("--evidence",required=True);parser.add_argument("--old-cases",required=True)
    parser.add_argument("--cases",required=True);parser.add_argument("--prior-domain-cases",required=True)
    args=parser.parse_args()
    cfg_raw=Path(__file__).with_name("custody.json").read_bytes()
    O.need(O.pin(cfg_raw)==CONFIG_PIN,"Whole selected original diagnostic contract")
    CONFIG=M.strict(cfg_raw)
    O.need(CONFIG.get("schema")=="p196.public-native-diagnostic.custody-input.v1"
           and CONFIG.get("native_acceptance") is False and CONFIG.get("current_root_DATA") is None
           and CONFIG.get("original_product_selection") is None and CONFIG.get("remote_ref_writes")==0,
           "Explicit original diagnostic bytes only")
    limits=CONFIG["limits"]
    for which,value in ((resource.RLIMIT_CPU,limits["cpu_seconds"]),
                        (resource.RLIMIT_AS,limits["address_space_bytes"]),
                        (resource.RLIMIT_STACK,limits["stack_bytes"]),
                        (resource.RLIMIT_FSIZE,limits["local_file_bytes"]),
                        (resource.RLIMIT_CORE,0)):
        resource.setrlimit(which,(value,value))
    def deadline(signum,frame):raise TimeoutError("Finite original diagnostic custody wall")
    signal.signal(signal.SIGALRM,deadline);signal.alarm(limits["wall_seconds"])
    p=provider(os.environ,CONFIG);controls=verify_controls(CONFIG)
    old_raw=read_case(args.old_cases);new_raw=read_case(args.cases)
    prior_domain_raw=read_case(args.prior_domain_cases)
    old_cfg=M.strict(Path(M.__file__).with_name("custody.json").read_bytes())
    old=M.validate_custody_cases(old_raw,old_cfg);new=validate_new_cases(new_raw,CONFIG)
    prior_domain=validate_prior_domain_cases(prior_domain_raw,CONFIG)
    budget=publication_budget(CONFIG,CONFIG["original"]["regular_files"])
    temporary=Path(os.environ["RUNNER_TEMP"]).resolve()
    EVIDENCE=Path(args.evidence).resolve()
    O.need(EVIDENCE.is_relative_to(temporary) and EVIDENCE!=temporary and not EVIDENCE.exists(),
           "Fresh external diagnostic-custody directory")
    EVIDENCE.mkdir(mode=0o700,parents=False)
    M.EVIDENCE=EVIDENCE;M.CONFIG=CONFIG;M.PUBLISHED={};M.BY_BLOB={}
    M.J={"original_requests":{"run":0,"job":0,"artifact":0,"ZIP":0,"storage":0},
         "same_run_ZIP_requests":0,"signed_download_requests":0,"original_LOG_requests":0,
         "original_artifact_endpoint_requests":0,"original_native_product_ZIP_requests":0,
         "bridge_immutable_Git_reads":0,"immutable_blob_create_intents":0,"immutable_blob_readbacks":0,
         "remote_ref_writes":0,"native_acceptance":False}
    O.EVIDENCE=EVIDENCE;O.JOURNAL=M.J;O.CREATED={}
    M.persist_journal()
    O.save("prior-owned-cases.json",old_raw);O.save("diagnostic-owned-cases.json",new_raw)
    O.save("prior-diagnostic20-cases.json",prior_domain_raw)
    metadata,metadata_raw=fetch_original_metadata(CONFIG)
    raw=fetch_original_archive(CONFIG)
    # Save and immutably preserve the entire acquired ZIP before parsing any original member.
    envelope=retain_original_archive(raw,CONFIG)
    files,inventory,total=diagnostic_members(raw,CONFIG)
    inventory_raw=O.encoded({"members":inventory,"regular_files":len(files),"expanded_bytes":total,
                             "all_regular_member_CRCs_read":True,"native_acceptance":False})
    O.save("complete-member-inventory.json",inventory_raw)
    for row in inventory:
        if row["directory"]:continue
        name=row["path"];body=files[name]
        M.post_verified("members/"+name,body,binary=row["encoding"]=="binary")
    for role,body in [("complete-member-inventory.json",inventory_raw),
                      *[("providers/original-"+key+".json",value) for key,value in metadata_raw.items()],
                      ("prior-owned-cases.json",old_raw),("prior-diagnostic20-cases.json",prior_domain_raw),
                      ("diagnostic-owned-cases.json",new_raw)]:
        M.post_verified(role,body)
    try:
        assessment=inspect_diagnostics(files,CONFIG)
    except (ValueError,KeyError,TypeError,AssertionError) as error:
        assessment={"schema":"p196.public-native-diagnostic.data-inspection.v1",
                    "status":"COMPLETE_ARCHIVE_RETAINED_DIAGNOSTIC_JOIN_REFUSED",
                    "error_type":type(error).__name__,"error":str(error),
                    "native_acceptance":False,"Root_native_acceptance":None,
                    "full_product_admission":None,"current_native_invocations":0}
    assessment_raw=O.encoded(assessment)
    O.need(len(assessment_raw)<=limits["output_bytes"],"Bounded complete original diagnostic assessment")
    O.save("diagnostic-assessment.json",assessment_raw)
    assessment_pin=M.post_verified("diagnostic-assessment.json",assessment_raw)
    O.need(verify_controls(CONFIG)==controls,"Every custody source remains literal")
    M.persist_journal()
    M.post_verified("request-journal.json",(EVIDENCE/"request-journal.json").read_bytes())
    receipt={"schema":"p196.public-native-diagnostic.immutable-custody.v1",
             "status":assessment["status"],"custody_provider":p,"original":CONFIG["original"],
             "controls":controls,"configuration":CONFIG_PIN,"whole_archive":O.pin(raw),
             "archive_envelope":envelope,"complete_members":len(inventory),"regular_files":len(files),
             "expanded_bytes":total,"all_regular_member_CRCs_read":True,"publication_budget":budget,
             "original_providers":{key:O.pin(value) for key,value in metadata_raw.items()},
             "prior12_cases":O.pin(old_raw),"prior20_cases":O.pin(prior_domain_raw),
             "new_cases":O.pin(new_raw),"new_case_count":new["ran"],
             "assessment":assessment_pin,"published":copy.deepcopy(M.PUBLISHED),"journal":dict(M.J),
             "current_native_invocations":0,"native_acceptance":False,"Root_native_acceptance":None,
             "full_product_admission":None,"final_repository_acceptance":False,"remote_ref_writes":0,
             "permission_qualification":CONFIG["permission_qualification"]}
    receipt_raw=O.encoded(receipt)
    O.need(len(receipt_raw)<=limits["output_bytes"],"Bounded complete immutable custody receipt")
    O.save("custody.json",receipt_raw);receipt_pin=M.post_verified("custody.json",receipt_raw)
    summary={"receipt":receipt_pin,"assessment":assessment_pin,"status":assessment["status"],
             "whole_archive":O.pin(raw),"archive_envelope":envelope,"regular_files":len(files),
             "complete_members":len(inventory),"expanded_bytes":total,"prior_owned_cases":old["ran"],
             "prior_diagnostic_cases":prior_domain["ran"],
             "new_owned_cases":new["ran"],"original_requests":M.J["original_requests"],
             "immutable_blob_writes":M.J["immutable_blob_create_intents"],
             "original_LOG_requests":0,"original_native_product_ZIP_requests":0,
             "current_native_invocations":0,"native_acceptance":False,"remote_ref_writes":0}
    O.need(len(O.encoded(summary))<=32768,"Bounded whole diagnostic custody summary")
    print("P196_COMMON03_DIAGNOSTIC_CUSTODY "+json.dumps(summary,sort_keys=True,separators=(",",":")),flush=True)
    return 0 if assessment["status"]=="COMPLETE_ORIGINAL_DIAGNOSTIC_DATA_PRESERVED" else 1

if __name__=="__main__":
    try:
        raise SystemExit(main())
    except SystemExit:
        raise
    except BaseException as error:
        if EVIDENCE is not None and EVIDENCE.exists():
            failure={"schema":"p196.public-native-diagnostic.custody-failure.v1",
                     "error_type":type(error).__name__,"error":str(error),
                     "journal":dict(M.J),"published":copy.deepcopy(M.PUBLISHED),
                     "whole_original_retained_locally":(EVIDENCE/"original.zip").is_file(),
                     "native_acceptance":False,"remote_ref_writes":0}
            body=O.encoded(failure);(EVIDENCE/"failure.json").write_bytes(body)
            if not isinstance(error,(TimeoutError,KeyboardInterrupt)) and M.J.get("pending_immutable_write") is None:
                try:
                    pin=M.post_verified("custody-failure.json",body)
                    print("P196_COMMON03_CUSTODY_FAILURE_IDENTITY "+json.dumps(pin,sort_keys=True),flush=True)
                except BaseException:
                    pass
        print("P196_COMMON03_DIAGNOSTIC_CUSTODY_FAILED "+type(error).__name__+": "+str(error),
              file=sys.stderr,flush=True)
        raise SystemExit(1)
    finally:
        signal.alarm(0)
