#!/usr/bin/env python3
"""Disabled BActualFourEighteenFiveHighBlock singleton: original hydration, copy-only copied-provider preparation, four gates."""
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
PACKET="research/checkpoints/root972-hosted1902d4-repair1"
WORKFLOW=".github/workflows/research-root972-hosted1902d4-repair1.yml"
BASE=Path("/workspace/scratch/5c8c105226cc")
BASIS_ROOT=BASE/"local_firstentry_646137_v2"
BASIS_CONTEXT=BASIS_ROOT/"contexts/646137"
ROOT=BASE/"actual_high_block_firstentry_1902d4_v1"
CONTEXT=BASIS_ROOT/"contexts/1902d4"
CONSUMPTION=BASE/"local_first_entry_consumption"
TARGET="1902d4"
SOURCE="1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb"
MODULE="P196.Direct196Overflow.BActualFourEighteenFiveHighBlock"
ORIGINAL_ENVELOPE_PIN={"bytes":33110,"sha256":"b9683db3ce01da694f63f04a782f0ebcf608e8d0d5ae267fb071b31376512eec","git_blob":"c5f8dbace0ea9260184d7eb86d6690241c3a98d7"}
TRANSPORT_PIN={"bytes":50153,"sha256":"81fac4a9f79aea4315cf1677aa6284766f91739208b5d828012163a6ceaa1718","git_blob":"05ee6d1231171132d042c7c80af0aafbec7e3cdb"}
ORIGINAL_PREFLIGHT_PIN={"bytes":7920,"sha256":"eef8bffd97cbfeff64f104b7d53158b3c5f080f317e22a3b46a93f67672d19f9","git_blob":"67dba24ee07bb18f3965bd436ccb16a70df3e2ee"}
PLAN_PIN={"bytes":96646,"sha256":"a1d483c458fc5c28855a0158e213fea5d564728fbf0075259ffeb4780f30e5b5","git_blob":"422673ecaac406b673f1247aadec1525140e00ce"}
TEMP_PREFIX="root972-hosted1902d4-repair1"
ORIGINAL_EXPORTS=["EnvelopeError","need","identity","pin3","unique","save","new_bytes","child_environment","components","select_zip","destination","base_relative","expected_original","hydrate","literal_transport","check_activation_identity","process_limits","one_process"]
TRANSPORT_EXPORTS=("need","identity","checked","saved","SafeRedirect","api","blob","content",
                   "core_pin","exact_path","download_exact","original_artifact")

def need(ok,message):
    if not ok:
        raise RuntimeError(message)

def identity(raw):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}

def save(path,value):
    path=Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("x",encoding="utf-8") as stream:
        json.dump(value,stream,indent=2,sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())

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
    need(P["schema"]=="p196.root972.hosted1902d4-copied-provider-plan.v1" and
         P["status"]=="ROOT_FROZEN_HOSTED1902D4_COPIED_PROVIDER" and P["repository"]==REPOSITORY,
         "Unselected saved-seven hydration/entry plan")
    need(P["target"]==TARGET and P["source_git_blob"]==SOURCE and P["module"]==MODULE and
         P["source_plan_git_blob"]=="d22fc435e9d5a9b8968f9b901a6ae5ed436bde74",
         "Changed saved-seven singleton or source plan")
    E=P["execution"];F=P["fresh"]
    need(E["authorized"] is True and E["owner"]=="Root972" and E["targets"]==[TARGET] and
         E["automatic_retry"] is False and E["automatic_target_iteration"] is False,
         "Three-provider source entry is not selected")
    need(P["original_envelope"]==ORIGINAL_ENVELOPE_PIN and
         P["original"]["transport_controller"]==TRANSPORT_PIN,
         "Original hydration/transport identity differs")
    need(P["roots"]=={"base":str(BASE),"original_adapter_root":str(BASIS_ROOT),
         "original_context":str(BASIS_CONTEXT),"copied_provider_control_root":str(ROOT),
         "copied_provider_context":str(CONTEXT),"consumption":str(CONSUMPTION)},"Changed exact roots")
    need(P["hydration_limits"]=={"max_zip_entries":12000,"max_total_uncompressed_bytes":4294967296,
         "max_member_bytes":536870912,"archive_downloads":1,"automatic_retry":False},
         "Changed original hydration limits")
    need(E["limits"]=={"memory_bytes":8589934592,"cpu_seconds":600,"wall_seconds":600,
         "stack_bytes":67108864,"output_file_bytes":67108864,"tooling_file_bytes":536870912,"cpu_count":1}
         and E["runner_budget_seconds"]==750 and E["finalization_reserve_seconds"]==30,
         "Changed original four-stage limits")
    need(E["stages"]==["compile","default_replay","imported_axiom_audit","full_literal_audit"] and
         E["query_events"]==[2,0,4,2],"Changed copied-provider stage/query contract")
    need(F["status"]=="ROOT_SELECTED_ACTUAL_HIGH_BLOCK_COPIED_PROVIDER" and
         F["effective_provider_count"]==85 and F["fresh_context_files"]==173,
         "Three-provider metadata remains unselected")
    for key in ("adapter","config","guard","input_map","finalizer","independent_adapter_peer","source_peer"):
        G["pin3"](F[key])
    need(P["preceding646"]["run_id"]==52973677783 and
         P["preceding646"]["job_id"]==164015545146 and
         P["preceding646"]["source_entry_status"]=="ENTERED" and
         P["preceding646"]["terminal_status"]=="SUCCESS" and
         len(P["preceding646"]["original_evidence"])==2,
         "Original repaired646 entry outcome differs")
    for row in P["preceding646"]["original_evidence"]:
        G["pin3"](row["pin"])
    need(P["preflight"]["required_before_artifact_acquisition"] is True and
         P["preflight"]["test_count"]==8 and P["preflight"]["original_test_count"]==14 and
         P["preflight"]["original_pin"]==ORIGINAL_PREFLIGHT_PIN,
         "Missing complete original and copied-provider preflight")
    G["pin3"](P["preflight"]["pin"])
    recent=P["preceding6f47"]
    need(recent["status"]=="COMPLETE_ENTRY_RESULT_BOUND" and
         recent["source"]=="6f47e9ca23a8d82a120f1a34b7ededd04edccbae" and
         recent["module"]=="P196.Direct196Overflow.BSavedSevenPathEighthObstructions" and
         type(recent["run_id"]) is int and recent["run_id"]>0 and
         type(recent["job_id"]) is int and recent["job_id"]>0 and
         recent["terminal_status"] in {"SUCCESS","FAILURE"} and
         recent["source_entry_status"]=="ENTERED",
         "Actual preceding6f47 outcome is not selected")
    for key in ("consumption","completion"):
        G["pin3"](recent[key]["pin"])
    need(P["independent_control_review"]=={"selection":"ONLY_IN_ACTIVATE_AFTER_FROZEN_FILE_REVIEW",
         "required_report_status":"PASS_HOSTED1902D4_COPIED_PROVIDER_ENVELOPE_REVIEW"},
         "Missing separate frozen control review")
    need(F["pending_files"]==[],"A provider raw-custody binding remains pending")
    locals=P["local_verified_providers"]
    need(set(locals)=={"P196.Direct196Overflow.BSavedSevenPathEighthObstructions",
                       "P196.Direct196Overflow.BHighCarryShortBlock"},
         "Wrong fixed local-provider scope")
    for module in locals:
        d=locals[module]
        need(d["status"]=="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY" and
             d["module"]==module and d["publication_run"] is not None,
             "Actual provider acceptance or raw custody remains pending")
        G["pin3"](d["source"]);G["pin3"](d["object"])
        for record in d["files"].values():G["pin3"](record["pin"])
    checked_stage_rows(P,G)

def checked_stage_rows(P,G):
    F=P["fresh"];rows=F["files"]
    need(isinstance(rows,list) and len(rows)==131,"Three-provider metadata file count outside bound")
    paths=[]
    for row in rows:
        path="/".join(G["components"](row["path"]))
        need(path==row["path"] and row["operation"]=="ADD_NEW_CONTROL_ROOT_FILE" and
             row["mode"]==0o644,"Unexpected copied-provider metadata operation")
        G["pin3"](row["pin"]);paths.append(path)
    need(len(paths)==len(set(paths)),"Repeated copied-provider staging path")
    exact={r["path"]:G["pin3"](r["pin"]) for r in rows}
    need(exact.get("controls/local_copied_provider.py")==F["adapter"] and
         exact.get("CONFIG.local.json")==F["config"] and
         exact.get("inputs/authority_rebind/ACTUAL_HIGH_BLOCK_AUTHORITY.json")==F["guard"],
         "Three-provider adapter/config/guard staging differs")
    for key in ("consumption","completion"):
        d=P["preceding6f47"][key]
        need(exact.get(d["path"])==G["pin3"](d["pin"]),
             "Actual preceding6f47 receipt staging differs")
    return rows

def validate_copied_ready(P,C,R,printed,ready_pin):
    need(R["schema"]=="p196.root972.copied-provider-preparation.v1" and
         R["status"]=="PASS_COPY_ONLY_COPIED_PROVIDER_PREPARATION_UNENTERED" and
         R["target"]==TARGET and R["source"]==SOURCE and R["module"]==MODULE and
         R["context"]==str(CONTEXT),"Wrong fresh copied-provider READY")
    need(R["config"]==P["fresh"]["config"] and R["adapter"]==P["fresh"]["adapter"] and
         R["provider_basis"]==C["provider_basis"] and R["basis_ready"]==P["original"]["ready"],
         "Fresh READY does not bind selected metadata and original basis")
    need(R["provider_count"]==85 and len(R["restored_accepted_objects"])==85 and
         len(R["runtime_records"])==1497 and len(R["context_files"])==173,
         "Fresh copied-provider scope differs")
    need(R["native_actions"]==R["provider_builds"]==R["provider_replays"]==R["restoration_actions"]==0,
         "Preparation claims native or restoration actions")
    Q=R["selected_target"]
    need(Q["module"]==MODULE and Q["source_git_sha1"]==SOURCE and
         [len(Q["source_queries"]),0,len(Q["imported_axiom_queries"]),len(Q["audit_queries"])]==[2,0,4,2],
         "Fresh READY query/source binding differs")
    copied=R["restored_accepted_objects"]
    expected=C["provider_basis"]["providers"]
    need(len(expected)==85 and {r["module"] for r in copied}==set(expected),
         "Wrong exact copied-provider scope")
    for row in copied:
        pin=expected[row["module"]]
        need(row["source_git_blob"]==pin["source"]["git_blob"] and
             row["object_git_blob"]==pin["object"]["git_blob"] and
             row["source_identity"]["bytes"]==pin["source"]["bytes"] and
             row["source_identity"]["sha256"]==pin["source"]["sha256"] and
             row["source_identity"]["permissions"]==row["permissions"]==0o444 and
             row["bytes"]==pin["object"]["bytes"] and row["sha256"]==pin["object"]["sha256"] and
             row["provider_compilation_or_replay"] is False,
             "Wrong copied original provider")
    need(printed=={"target":TARGET,"ready":ready_pin,"ready_path":str(CONTEXT/"READY.json"),
         "provider_count":85,"context_files":173,"native_actions":0},
         "Preparation stdout does not bind actual READY")
    return True

def stage_copied(P,G,H,out):
    need(not ROOT.exists() and not CONTEXT.exists(),"Three-provider control or context already exists")
    rows=checked_stage_rows(P,G);copied=[]
    for row in rows:
        path=G["destination"](str(ROOT.relative_to(BASE))+"/"+row["path"])
        need(not path.exists(),"Three-provider metadata path already exists")
        raw=H["blob"](G["pin3"](row["pin"]))
        G["new_bytes"](path,raw,0o644)
        copied.append(H["exact_path"](path,row["pin"],0o644))
        exported=out/"copied_provider_metadata"/(row["pin"]["git_blob"]+".txt")
        if exported.exists():
            need(identity(exported.read_bytes())==G["pin3"](row["pin"]),"Metadata alias differs")
        else:
            G["new_bytes"](exported,raw)
    C=G["unique"]((ROOT/"CONFIG.local.json").read_bytes())
    need(C["adapter_pin"]==P["fresh"]["adapter"] and C["fresh_authority"]["pin"]==P["fresh"]["guard"]
         and C["target"]==TARGET and C["control_root"]==str(ROOT) and C["context"]==str(CONTEXT),
         "Staged copied-provider config differs")
    need(C["preceding_run"]["source_entry_status"]==P["preceding646"]["source_entry_status"] and
         bool(C["preceding_run_evidence"]),"Staged config lacks original646 evidence")
    H["exact_path"](BASIS_ROOT/"CONFIG.local.json",P["original"]["config"],0o644)
    H["exact_path"](BASIS_ROOT/"controls/local_adapter.py",P["original"]["adapter"],0o644)
    H["exact_path"](BASIS_CONTEXT/"READY.json",P["original"]["ready"],0o644)
    G["save"](out/"COPIED_PROVIDER_METADATA_STAGING.json",{"status":"STAGED_COPIED_PROVIDER_METADATA_NO_SOURCE_ENTRY",
         "files":copied,"original646_files_modified":False,"target_context_created":False})
    return C


def bounded_terminal_diagnostics(out):
    limit=65536
    used=0
    names=[("ENVELOPE_FAILURE.json",out/"ENVELOPE_FAILURE.json"),
           ("NATIVE_OBSERVATION.json",out/"NATIVE_OBSERVATION.json"),
           ("NATIVE_DISPATCH_ONCE.json",out/"NATIVE_DISPATCH_ONCE.json"),
           ("SOURCE_CONSUMPTION.json",CONSUMPTION/(SOURCE+".json")),
           ("LEAN_VERIFICATION.json",CONTEXT/"evidence/LEAN_VERIFICATION.json"),
           ("COMPLETION.json",CONTEXT/"evidence/COMPLETION.json")]
    names.append(("PREPARATION_OBSERVATION.json",out/"PREPARATION_OBSERVATION.json"))
    for kind in ("compile","default_same_object_replay","imported_axiom_audit","full_literal_audit"):
        name="01_"+MODULE+"_"+kind+".log"
        names.append(("native_logs/"+name,CONTEXT/"evidence/logs"/name))
    for phase in ("copied_provider_prepare","native_entry","pure_original_preflight","pure_copied_provider_preflight"):
        for name in ("PROCESS_RESULT.json","STDERR.txt","STDOUT.txt","PROCESS_STARTED.json"):
            names.append((phase+"/"+name,out/phase/name))
    names.append(("TRANSPORT.json",out/"TRANSPORT.json"))
    inventory=[]
    def emit(record):
        nonlocal used
        line="P196_HOSTED1902D4_DIAGNOSTIC "+json.dumps(record,ensure_ascii=True,separators=(",",":"))
        size=len(line.encode("utf-8"))+1
        if used+size>limit-4096:
            return False
        used+=size
        print(line,flush=True)
        return True
    for label,path in names:
        record={"path":label,"present":path.is_file() and not path.is_symlink()}
        if not record["present"]:
            inventory.append(record)
            continue
        try:
            length=path.stat().st_size
            if not 0<=length<=67108864:
                record.update({"bytes":length,"scope":"SIZE_BOUND_IDENTITY_NOT_READ"})
                inventory.append(record)
                continue
            sha=hashlib.sha256()
            git=hashlib.sha1(b"blob "+str(length).encode()+b"\0")
            head=b""
            tail=b""
            count=0
            with path.open("rb") as stream:
                while True:
                    block=stream.read(65536)
                    if not block:
                        break
                    count+=len(block)
                    need(count<=length,"Diagnostic file grew during read")
                    sha.update(block);git.update(block)
                    if len(head)<2048:
                        head+=block[:2048-len(head)]
                    tail=(tail+block)[-4096:]
            need(count==length,"Diagnostic file changed during read")
            original={"bytes":count,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
            record.update(original)
            tail_start=max(2048,length-len(tail))
            pieces=[(0,head,"full")] if length<=2048 else [
                (0,head,"head"),(tail_start,tail[tail_start-(length-len(tail)):],"tail")]
            fragments=[]
            for offset,raw,kind in pieces:
                fragment={"offset":offset,"kind":kind,**identity(raw),
                          "base64":base64.b64encode(raw).decode("ascii")}
                try:fragment["utf8"]=raw.decode("utf-8",errors="strict")
                except UnicodeDecodeError:pass
                fragments.append(fragment)
            projected={"schema":"P196_HOSTED1902D4_BOUNDED_ORIGINAL_DIAGNOSTIC_V1",
                "path":label,"original":original,"complete":length<=2048,"fragments":fragments,
                "native_outcome_inferred":False}
            record["terminal_projection_emitted"]=emit(projected)
            record["projection_complete"]=length<=2048
        except BaseException as error:
            record.update({"read_error_type":type(error).__name__,"scope":"DIAGNOSTIC_READ_FAILED_NO_OUTCOME_INFERENCE"})
        inventory.append(record)
    summary={"schema":"P196_HOSTED1902D4_DIAGNOSTIC_INVENTORY_V1","files":inventory,
             "controlled_log_bytes_before_summary":used,"limit":limit,
             "absence_scope":"Exact current filesystem observation only; not a source-entry or native-result conclusion.",
             "original_evidence_preserved_in_artifact":True}
    save(out/"TERMINAL_DIAGNOSTIC_INVENTORY.json",summary)
    raw=json.dumps(summary,ensure_ascii=True,separators=(",",":"))
    line="P196_HOSTED1902D4_DIAGNOSTIC_INVENTORY "+raw
    if used+len(line.encode("utf-8"))+1<=limit:
        print(line,flush=True)
    else:
        print('P196_HOSTED1902D4_DIAGNOSTIC_INVENTORY {"status":"INVENTORY_LOG_BUDGET_EXCEEDED","full_artifact_preserved":true}',flush=True)


def main(out):
    need(PLAN_PIN is not None,"Disabled hosted saved-seven plan has not been frozen")
    temp=Path(os.environ["RUNNER_TEMP"])
    original_path=temp/(TEMP_PREFIX+"-ORIGINAL_ENVELOPE.py")
    G=load_original(original_path)
    H=G["literal_transport"](temp/(TEMP_PREFIX+"-TRANSPORT.py"),out)
    try:
        plan_raw=H["blob"](PLAN_PIN)
        G["new_bytes"](out/"PLAN.json",plan_raw)
        P=G["unique"](plan_raw)
        validate_plan(P,G)
        F=P["fresh"]
        raw=(temp/(TEMP_PREFIX+"-ACTIVATE.json")).read_bytes()
        need(raw==H["content"](PACKET+"/ACTIVATE.json",os.environ["GITHUB_SHA"]),
             "Actual activation bytes differ")
        a=G["unique"](raw)
        expected={"schema":"P196_ROOT972_HOSTED1902D4_ACTIVATION_V1","status":"ROOT_ACTIVATED",
          "controller":identity(Path(__file__).read_bytes()),"workflow":G["pin3"](a["workflow"]),
          "plan":PLAN_PIN,"independent_control_review":G["pin3"](a["independent_control_review"]),
          "target":TARGET,"source":SOURCE,"entry_owner":"Root972",
          "execution_scope":"ONE_ARCHIVE_HYDRATION_ONE_COPIED_PROVIDER_PREPARATION_ONE_SOURCE_ENTRY_NO_RETRY"}
        env=dict(os.environ);env["ACTIVATION_GIT_BLOB"]=identity(raw)["git_blob"]
        event=G["unique"](Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
        commit=H["api"]("commits/"+env["GITHUB_SHA"],2097152)
        run=H["api"]("actions/runs/"+env["GITHUB_RUN_ID"],262144)
        G["check_activation_identity"](expected,a,env,event,commit,run)
        control_review_raw=H["blob"](a["independent_control_review"])
        control_review=G["unique"](control_review_raw)
        need(control_review["status"]=="PASS_HOSTED1902D4_COPIED_PROVIDER_ENVELOPE_REVIEW" and
             control_review["failed"]==0 and control_review["controller"]==expected["controller"] and
             control_review["plan"]==PLAN_PIN and control_review["workflow"]==a["workflow"] and
             control_review["tests"]==P["preflight"]["pin"] and
             control_review["original_tests"]==P["preflight"]["original_pin"] and
             control_review["adapter_peer"]==F["independent_adapter_peer"] and
             control_review["adapter"]==F["adapter"] and control_review["config"]==F["config"] and
             control_review["guard"]==F["guard"] and control_review["input_map"]==F["input_map"],
             "Exact control PASS does not bind frozen implementation and both test programs")
        G["new_bytes"](out/"INDEPENDENT_CONTROL_REVIEW.json",control_review_raw)
        peer_raw=H["blob"](F["independent_adapter_peer"])
        G["new_bytes"](out/"INDEPENDENT_ADAPTER_REVIEW.json",peer_raw)
        stage=a["stage_commit"]
        stage_files=[(PACKET+"/CONTROLLER.py",expected["controller"]),(PACKET+"/PLAN.json",PLAN_PIN),
                     (PACKET+"/TRANSPORT_ORIGINAL.py",TRANSPORT_PIN),
                     (PACKET+"/ENVELOPE_ORIGINAL.py",ORIGINAL_ENVELOPE_PIN),
                     (PACKET+"/PREFLIGHT.py",P["preflight"]["pin"]),
                     (PACKET+"/PREFLIGHT_ORIGINAL.py",P["preflight"]["original_pin"]),
                     (WORKFLOW,a["workflow"])]
        for path,pin in stage_files:
            H["checked"](H["content"](path,stage),G["pin3"](pin))
        G["new_bytes"](out/"ACTIVATE.json",raw)
        G["save"](out/"ACTIVATION_CUSTODY.json",{"commit":commit,"run":run,"event":event,
             "stage_files":[{"path":p,"pin":v} for p,v in stage_files]})
        original_tests=out/"PREFLIGHT_ORIGINAL.py"
        tests=out/"PREFLIGHT.py"
        G["new_bytes"](original_tests,H["blob"](P["preflight"]["original_pin"]))
        G["new_bytes"](tests,H["blob"](P["preflight"]["pin"]))
        preflight_root=out/"preflight_inputs";preflight_root.mkdir()
        preflight_files={"ADAPTER.py":F["adapter"],"CONFIG.json":F["config"],"GUARD.json":F["guard"],
                         "FINALIZER.py":F["finalizer"],"INPUT_MAP.json":F["input_map"]}
        for filename,pin in preflight_files.items():
            G["new_bytes"](preflight_root/filename,H["blob"](pin))
        config_preview=G["unique"]((preflight_root/"CONFIG.json").read_bytes())
        guard_preview=G["unique"]((preflight_root/"GUARD.json").read_bytes())
        need(config_preview["status"]=="ROOT_FROZEN_COPIED_PROVIDER_SINGLETON" and
             config_preview["execution_authorized"] is True and
             config_preview["adapter_pin"]==F["adapter"] and
             config_preview["fresh_authority"]["pin"]==F["guard"] and
             config_preview["target"]==TARGET and config_preview["context"]==str(CONTEXT) and
             config_preview["control_root"]==str(ROOT),
             "Exact config remains unselected or mismatched")
        need(config_preview["preceding6f47"]==P["preceding6f47"] and
             config_preview["additional_actual_entries"]==P["additional_actual_entries"] and
             config_preview["local_verified_providers"]==P["local_verified_providers"] and
             len(guard_preview["post_basis_entries"])==8 and
             guard_preview["post_basis_entries"][2]["pin"]==P["preceding6f47"]["consumption"]["pin"],
             "Actual preceding6f47 receipt selection differs")
        need(guard_preview["status"]=="ROOT_FROZEN_ONE_NATIVE_ENTRY" and
             guard_preview["execution_authorized"] is True and guard_preview["owner"]=="Root972" and
             guard_preview["target"]==SOURCE and guard_preview["module"]==MODULE and
             guard_preview["automatic_reentry_allowed"] is False,
             "Exact source guard remains unselected or mismatched")
        G["new_bytes"](preflight_root/"TARGET.json",H["blob"](config_preview["inputs"]["target"]["pin"]))
        stage_map=G["unique"]((preflight_root/"INPUT_MAP.json").read_bytes())
        need(stage_map["files"]==F["files"] and stage_map["control_root"]==str(ROOT) and
             stage_map["context"]==str(CONTEXT),"Complete staged map differs from selected plan")
        G["new_bytes"](preflight_root/"CURRENT_PLAN.json",
                       H["blob"](config_preview["inputs"]["plan"]["pin"]))
        G["new_bytes"](preflight_root/"ORIGINAL_READY.json",H["blob"](P["original"]["ready"]))
        for module in ("P196.Direct196Overflow.BSavedSevenPathEighthObstructions",
                       "P196.Direct196Overflow.BHighCarryShortBlock"):
            for record in config_preview["local_verified_providers"][module]["files"].values():
                relative="/".join(G["components"](record["path"]))
                need(relative==record["path"],"Unsafe local provider preflight path")
                G["new_bytes"](preflight_root/"local_provider"/relative,H["blob"](record["pin"]))
        original_test_result=G["one_process"]("pure_original_preflight",
            [sys.executable,"-B",str(original_tests),"--controller",str(original_path)],out,60,out)
        need(original_test_result["exit_code"]==0 and not original_test_result["timed_out"],
             "Mandatory original preflight failed")
        original_test_log=(out/"pure_original_preflight/STDERR.txt").read_text()
        need(re.search(r"Ran 14 tests in ",original_test_log) and original_test_log.rstrip().endswith("OK"),
             "Original preflight did not run its complete14 tests")
        new_test_result=G["one_process"]("pure_copied_provider_preflight",
            [sys.executable,"-B",str(tests),"--controller",str(Path(__file__).resolve()),
             "--original",str(original_path),"--plan",str(out/"PLAN.json"),
             "--inputs",str(preflight_root)],out,60,out)
        need(new_test_result["exit_code"]==0 and not new_test_result["timed_out"],
             "Mandatory copied-provider preflight failed")
        new_test_log=(out/"pure_copied_provider_preflight/STDERR.txt").read_text()
        need(re.search(r"Ran 8 tests in ",new_test_log) and new_test_log.rstrip().endswith("OK"),
             "Three-provider preflight did not run its complete8 tests")
        originals={}
        for name in ("ready","restoration","fixture_plan","adapter","config","owner_inventory"):
            data=H["blob"](P["original"][name])
            G["new_bytes"](out/"original_metadata"/(name+".txt"),data)
            if name in ("ready","restoration","fixture_plan"):
                originals[name]=G["unique"](data)
        G["expected_original"](P,originals["ready"],originals["restoration"],originals["fixture_plan"])
        artifact_run=H["api"]("actions/runs/"+str(P["original_artifact"]["run_id"]),262144)
        need(artifact_run["head_sha"]==P["original_artifact"]["head"] and
             artifact_run["status"]=="completed" and artifact_run["conclusion"]=="success",
             "Original preparation run is not the exact successful run")
        G["save"](out/"ORIGINAL_RUN.json",artifact_run)
        archives=temp/(TEMP_PREFIX+"-archive-"+env["GITHUB_RUN_ID"])
        archives.mkdir(exist_ok=False)
        archive=H["original_artifact"](P["original_artifact"],archives,"PREPARATION2")
        G["hydrate"](archive,P,originals["ready"],originals["restoration"],originals["fixture_plan"],H,out)
        C=stage_copied(P,G,H,out)
        adapter=ROOT/"controls/local_copied_provider.py"
        common=["--target",TARGET,"--config-sha256",F["config"]["sha256"]]
        prepared=G["one_process"]("copied_provider_prepare",
            [sys.executable,"-B",str(adapter),"prepare",*common],ROOT,
            P["execution"]["prepare_timeout_seconds"],out)
        need(prepared["exit_code"]==0 and not prepared["timed_out"],"Exact copy-only preparation failed")
        ready_raw=(CONTEXT/"READY.json").read_bytes()
        ready_pin=identity(ready_raw)
        H["exact_path"](CONTEXT/"READY.json",ready_pin,0o444)
        ready=G["unique"](ready_raw)
        printed=G["unique"]((out/"copied_provider_prepare/STDOUT.txt").read_bytes())
        validate_copied_ready(P,C,ready,printed,ready_pin)
        G["new_bytes"](out/"ACTUAL_READY.json",ready_raw)
        G["save"](out/"PREPARATION_OBSERVATION.json",{"status":"PASS_EXACT_COPIED_PROVIDER_READY_UNENTERED",
             "ready":ready_pin,"config":F["config"],"adapter":F["adapter"],"source":SOURCE,
             "provider_count":85,"context_files":173,"preparation_native_actions":0,
             "original_ready":P["original"]["ready"],"automatic_retry":False})
        need(not (CONSUMPTION/(SOURCE+".json")).exists(),"Source already consumed before dispatch")
        G["save"](out/"NATIVE_DISPATCH_ONCE.json",{"source":SOURCE,"module":MODULE,
             "adapter":F["adapter"],"config":F["config"],"actual_preparation_ready":ready_pin,
             "original_ready":P["original"]["ready"],"entry_owner":"Root972","automatic_retry":False})
        result=G["one_process"]("native_entry",
            [sys.executable,"-B",str(adapter),"run",*common,"--ready-sha256",ready_pin["sha256"]],
            ROOT,P["execution"]["envelope_run_timeout_seconds"],out)
        report_path=CONTEXT/"evidence/LEAN_VERIFICATION.json"
        completion_path=CONTEXT/"evidence/COMPLETION.json"
        report=G["unique"](report_path.read_bytes()) if report_path.is_file() else None
        completion=G["unique"](completion_path.read_bytes()) if completion_path.is_file() else None
        sentinel=CONSUMPTION/(SOURCE+".json")
        marker=G["unique"](sentinel.read_bytes()) if sentinel.is_file() else None
        ok=(result["exit_code"]==0 and not result["timed_out"] and report is not None and
            report.get("status")=="PASS_LOCAL_ALL_FOUR_GATES" and
            report.get("accepted_modules")==[MODULE] and completion is not None and
            completion.get("accepted") is True and completion.get("source")==SOURCE and
            completion.get("module")==MODULE and completion.get("actual_stages")==4 and
            completion.get("started_stages")==4 and completion.get("not_run_stages")==[] and
            completion.get("provider_executions")==0 and marker is not None and
            marker.get("source")==SOURCE and marker.get("module")==MODULE and
            marker.get("automatic_reentry_allowed") is False and
            completion.get("source_consumption")==identity(sentinel.read_bytes()) and
            completion.get("result")==identity(report_path.read_bytes()))
        G["save"](out/"NATIVE_OBSERVATION.json",{"status":"PASS_NATIVE_RECEIPTS" if ok else
             "FAILED_OR_INCOMPLETE_NATIVE_PRESERVED","source":SOURCE,"process":result,
             "report":identity(report_path.read_bytes()) if report is not None else None,
             "completion":identity(completion_path.read_bytes()) if completion is not None else None,
             "source_consumption":identity(sentinel.read_bytes()) if marker is not None else None,
             "actual_native_status":None if report is None else report.get("status"),
             "automatic_retry":False,"provider_rebuilds":0,"canonical_pool_admission":False})
        need(ok,"Selected native attempt failed or remains incomplete")
        return 0
    finally:
        G["save"](out/"TRANSPORT.json",H["TRANSPORT"])

if __name__=="__main__":
    out=Path(os.environ["RUNNER_TEMP"])/("p196-root972-hosted1902d4-repair1-"+os.environ["GITHUB_RUN_ID"])
    out.mkdir(parents=True,exist_ok=False)
    result=1
    try:
        result=main(out)
    except BaseException as error:
        message=str(error)[:500] if isinstance(error,RuntimeError) else None
        save(out/"ENVELOPE_FAILURE.json",{"status":"FAILED_OR_BLOCKED_PRESERVED",
             "error_type":type(error).__name__,"owned_validation_message":message,
             "http_status":int(error.code) if isinstance(error,urllib.error.HTTPError) else None,
             "source_consumption_exists":(CONSUMPTION/(SOURCE+".json")).is_file(),
             "native_report_exists":(CONTEXT/"evidence/LEAN_VERIFICATION.json").is_file(),
             "automatic_retry":False,"native_result_inferred":False})
    finally:
        try:
            bounded_terminal_diagnostics(out)
        except BaseException as diagnostic_error:
            print("P196_HOSTED1902D4_DIAGNOSTIC_FAILURE "+json.dumps({
                "error_type":type(diagnostic_error).__name__,
                "original_evidence_preserved_in_artifact":True},sort_keys=True),flush=True)
    raise SystemExit(result)
