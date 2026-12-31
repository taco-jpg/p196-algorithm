#!/usr/bin/env python3
"""Unselected e3-only envelope: exact original hydration, fresh scalar preparation, four gates."""
import ast
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
sys.dont_write_bytecode=True
REPOSITORY="taco-jpg/p196-algorithm"
PACKET="research/checkpoints/root972-hosted-e3b1ea-once"
WORKFLOW=".github/workflows/research-root972-hosted-e3b1ea-once.yml"
BASE=Path("/workspace/scratch/5c8c105226cc")
BASIS_ROOT=BASE/"local_firstentry_646137_v2"
BASIS_CONTEXT=BASIS_ROOT/"contexts/646137"
ROOT=BASE/"scalar_firstentry_e3b1ea_v1"
CONTEXT=BASIS_ROOT/"contexts/e3b1ea"
CONSUMPTION=BASE/"local_first_entry_consumption"
TARGET="e3b1ea"
SOURCE="e3b1eaa675271054d8ec5cc2267959442d1d729c"
MODULE="P196.Direct196Overflow.BCOneZeroSeventhTransfer"
ORIGINAL_ENVELOPE_PIN={"bytes":33110,"sha256":"b9683db3ce01da694f63f04a782f0ebcf608e8d0d5ae267fb071b31376512eec","git_blob":"c5f8dbace0ea9260184d7eb86d6690241c3a98d7"}
TRANSPORT_PIN={"bytes":50153,"sha256":"81fac4a9f79aea4315cf1677aa6284766f91739208b5d828012163a6ceaa1718","git_blob":"05ee6d1231171132d042c7c80af0aafbec7e3cdb"}
PLAN_PIN=None
ORIGINAL_EXPORTS=["EnvelopeError","need","identity","pin3","unique","save","new_bytes","child_environment","components","select_zip","destination","base_relative","expected_original","hydrate","literal_transport","check_activation_identity","process_limits","one_process"]
TRANSPORT_EXPORTS=("need","identity","checked","saved","SafeRedirect","api","blob","content",
                   "core_pin","exact_path","download_exact","original_artifact")

def need(ok,message):
    if not ok:
        raise RuntimeError(message)

def identity(raw):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}

def load_original(path):
    raw=Path(path).read_bytes()
    need(identity(raw)==ORIGINAL_ENVELOPE_PIN,"Original envelope identity differs")
    tree=ast.parse(raw.decode("utf-8"),filename=str(path))
    nodes=[]
    for name in ORIGINAL_EXPORTS:
        found=[x for x in tree.body if isinstance(x,(ast.FunctionDef,ast.ClassDef)) and x.name==name]
        need(len(found)==1,"Original envelope export is not unique")
        nodes.append(found[0])
    G={"__builtins__":__builtins__,"ast":ast,"base64":base64,"hashlib":hashlib,"json":json,
       "os":os,"Path":Path,"PurePosixPath":PurePosixPath,"re":re,"resource":resource,
       "signal":signal,"stat":stat,"subprocess":subprocess,"sys":sys,"time":time,
       "urllib":urllib,"zipfile":zipfile,"REPOSITORY":REPOSITORY,"PACKET":PACKET,
       "WORKFLOW":WORKFLOW,"BASE":BASE,"ROOT":BASIS_ROOT,"CONTEXT":BASIS_CONTEXT,
       "CONSUMPTION":CONSUMPTION,"SOURCE":"646137d668645465989a23a11863737669216e09",
       "MODULE":"P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth",
       "READY_REL":"local_firstentry_646137_v2/contexts/646137/READY.json",
       "MAX_ENTRIES":12000,"MAX_TOTAL_BYTES":4294967296,"MAX_MEMBER_BYTES":536870912,
       "TRANSPORT_PIN":TRANSPORT_PIN,"EXPORTS":TRANSPORT_EXPORTS}
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(path)+":literal-original-exports","exec"),G)
    return G

def validate_plan(P,G):
    need(P["schema"]=="p196.root972.hosted-e3-scalar-plan.v1" and
         P["status"]=="ROOT_FROZEN_HOSTED_E3_SCALAR" and P["repository"]==REPOSITORY,
         "Unselected e3 hydration/entry plan")
    need(P["target"]==TARGET and P["source_git_blob"]==SOURCE and P["module"]==MODULE and
         P["source_plan_git_blob"]=="f0d969d50a226461e4c18bb6c1fbeb362e40c405",
         "Changed e3 singleton or source plan")
    E=P["execution"];F=P["fresh"]
    need(E["authorized"] is True and E["owner"]=="Root972" and E["targets"]==[TARGET] and
         E["automatic_retry"] is False and E["automatic_target_iteration"] is False,
         "Scalar source entry is not selected")
    need(P["original_envelope"]==ORIGINAL_ENVELOPE_PIN and
         P["original"]["transport_controller"]==TRANSPORT_PIN,
         "Original hydration/transport identity differs")
    need(P["roots"]=={"base":str(BASE),"original_adapter_root":str(BASIS_ROOT),
         "original_context":str(BASIS_CONTEXT),"scalar_control_root":str(ROOT),
         "scalar_context":str(CONTEXT),"consumption":str(CONSUMPTION)},"Changed exact roots")
    need(P["hydration_limits"]=={"max_zip_entries":12000,"max_total_uncompressed_bytes":4294967296,
         "max_member_bytes":536870912,"archive_downloads":1,"automatic_retry":False},
         "Changed original hydration limits")
    need(E["limits"]=={"memory_bytes":8589934592,"cpu_seconds":600,"wall_seconds":600,
         "stack_bytes":67108864,"output_file_bytes":67108864,"tooling_file_bytes":536870912,"cpu_count":1}
         and E["runner_budget_seconds"]==750 and E["finalization_reserve_seconds"]==30,
         "Changed original four-stage limits")
    need(E["stages"]==["compile","default_replay","imported_axiom_audit","full_literal_audit"] and
         E["query_events"]==[3,0,6,3],"Changed scalar stage/query contract")
    need(F["status"]=="ROOT_SELECTED_GUARD9_E3_SCALAR" and
         F["effective_provider_count"]==1 and F["fresh_context_files"]==5,
         "Scalar metadata remains unselected")
    for key in ("adapter","config","guard","input_map","independent_adapter_peer","source_peer"):
        G["pin3"](F[key])
    need(P["preceding646"]["run_id"]==52965083554 and
         P["preceding646"]["source_entry_status"] in ("UNENTERED","ENTERED") and
         bool(P["preceding646"]["original_evidence"]),"Original646 entry outcome remains unresolved")
    for row in P["preceding646"]["original_evidence"]:
        G["pin3"](row["pin"])
    need(P["preflight"]["required_before_artifact_acquisition"] is True and
         P["preflight"]["test_count"]==8,"Missing complete scalar preflight")
    G["pin3"](P["preflight"]["pin"])
    need(P["independent_control_review"]=={"selection":"ONLY_IN_ACTIVATE_AFTER_FROZEN_FILE_REVIEW",
         "required_report_status":"PASS_HOSTED_E3_SCALAR_ENVELOPE_REVIEW"},
         "Missing separate frozen control review")

def checked_stage_rows(P,G):
    F=P["fresh"];rows=F["files"]
    need(isinstance(rows,list) and 78<=len(rows)<=96,"Scalar metadata file count outside bound")
    paths=[]
    for row in rows:
        path="/".join(G["components"](row["path"]))
        need(path==row["path"] and row["operation"]=="ADD_NEW_CONTROL_ROOT_FILE" and
             row["mode"]==0o644,"Unexpected scalar metadata operation")
        G["pin3"](row["pin"]);paths.append(path)
    need(len(paths)==len(set(paths)),"Repeated scalar staging path")
    exact={r["path"]:G["pin3"](r["pin"]) for r in rows}
    need(exact.get("controls/local_scalar.py")==F["adapter"] and
         exact.get("CONFIG.local.json")==F["config"] and
         exact.get("inputs/authority_rebind/SCALAR_AUTHORITY.json")==F["guard"],
         "Scalar adapter/config/guard staging differs")
    return rows

def validate_scalar_ready(P,C,R,printed,ready_pin):
    need(R["schema"]=="p196.root972.scalar-preparation.v1" and
         R["status"]=="PASS_COPY_ONLY_SCALAR_PREPARATION_UNENTERED" and
         R["target"]==TARGET and R["source"]==SOURCE and R["module"]==MODULE and
         R["context"]==str(CONTEXT),"Wrong fresh scalar READY")
    need(R["config"]==P["fresh"]["config"] and R["adapter"]==P["fresh"]["adapter"] and
         R["provider_basis"]==C["provider_basis"] and R["basis_ready"]==P["original"]["ready"],
         "Fresh READY does not bind selected metadata and original basis")
    need(R["provider_count"]==1 and len(R["restored_accepted_objects"])==1 and
         len(R["runtime_records"])==1497 and len(R["context_files"])==5,
         "Fresh scalar scope differs")
    need(R["native_actions"]==R["provider_builds"]==R["provider_replays"]==R["restoration_actions"]==0,
         "Preparation claims native or restoration actions")
    Q=R["selected_target"]
    need(Q["module"]==MODULE and Q["source_git_sha1"]==SOURCE and
         [len(Q["source_queries"]),0,len(Q["imported_axiom_queries"]),len(Q["audit_queries"])]==[3,0,6,3],
         "Fresh READY query/source binding differs")
    copied=R["restored_accepted_objects"][0]
    need(copied["module"]=="P196.Foundations.LychrelDigitSums" and
         copied["source_git_blob"]==C["provider_basis"]["foundation_source"]["git_blob"] and
         copied["object_git_blob"]==C["provider_basis"]["foundation_object"]["git_blob"] and
         copied["provider_compilation_or_replay"] is False,"Wrong single original provider")
    need(printed=={"target":TARGET,"ready":ready_pin,"ready_path":str(CONTEXT/"READY.json"),
         "provider_count":1,"context_files":5,"native_actions":0},
         "Preparation stdout does not bind actual READY")
    return True

def stage_scalar(P,G,H,out):
    need(not ROOT.exists() and not CONTEXT.exists(),"Scalar control or context already exists")
    rows=checked_stage_rows(P,G);copied=[]
    for row in rows:
        path=G["destination"](str(ROOT.relative_to(BASE))+"/"+row["path"])
        need(not path.exists(),"Scalar metadata path already exists")
        raw=H["blob"](G["pin3"](row["pin"]))
        G["new_bytes"](path,raw,0o644)
        copied.append(H["exact_path"](path,row["pin"],0o644))
        exported=out/"scalar_metadata"/(row["pin"]["git_blob"]+".txt")
        if exported.exists():
            need(identity(exported.read_bytes())==G["pin3"](row["pin"]),"Metadata alias differs")
        else:
            G["new_bytes"](exported,raw)
    C=G["unique"]((ROOT/"CONFIG.local.json").read_bytes())
    need(C["adapter_pin"]==P["fresh"]["adapter"] and C["fresh_authority"]["pin"]==P["fresh"]["guard"]
         and C["target"]==TARGET and C["control_root"]==str(ROOT) and C["context"]==str(CONTEXT),
         "Staged scalar config differs")
    need(C["preceding_run"]["source_entry_status"]==P["preceding646"]["source_entry_status"] and
         bool(C["preceding_run_evidence"]),"Staged config lacks original646 evidence")
    H["exact_path"](BASIS_ROOT/"CONFIG.local.json",P["original"]["config"],0o644)
    H["exact_path"](BASIS_ROOT/"controls/local_adapter.py",P["original"]["adapter"],0o644)
    H["exact_path"](BASIS_CONTEXT/"READY.json",P["original"]["ready"],0o644)
    G["save"](out/"SCALAR_METADATA_STAGING.json",{"status":"STAGED_SCALAR_METADATA_NO_SOURCE_ENTRY",
         "files":copied,"original646_files_modified":False,"scalar_context_created":False})
    return C

