#!/usr/bin/env python3
"""Disabled single-hydration fixed-five queue envelope. Root alone selects and activates."""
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
PACKET="research/checkpoints/root972-fixed-five-queue5-once"
WORKFLOW=".github/workflows/research-root972-fixed-five-queue5-once.yml"
BASE=Path("/workspace/scratch/5c8c105226cc")
BASIS_ROOT=BASE/"local_firstentry_646137_v2"
BASIS_CONTEXT=BASIS_ROOT/"contexts/646137"
ROOT=BASE/"fixed_five_native_queue5_v1"
CONTEXT=BASIS_ROOT/"contexts/fixed_five5_v1"
CONSUMPTION=BASE/"local_first_entry_consumption"
FIXED_SOURCES=["4d26395b9cae139a60713d151d7dd2d7a865fe62","16422e69f0822a7499c2984e4151aedc07a31d27","7678700ee02916cae886774f9051f22d4460f854","269564aa68dd04fa41eeee65cf869d49c9497b2e","0499188e6d515a306c2767f6399a640a2aa480c1"]
ORIGINAL_ENVELOPE_PIN={"bytes":33110,"sha256":"b9683db3ce01da694f63f04a782f0ebcf608e8d0d5ae267fb071b31376512eec","git_blob":"c5f8dbace0ea9260184d7eb86d6690241c3a98d7"}
TRANSPORT_PIN={"bytes":50153,"sha256":"81fac4a9f79aea4315cf1677aa6284766f91739208b5d828012163a6ceaa1718","git_blob":"05ee6d1231171132d042c7c80af0aafbec7e3cdb"}
ORIGINAL_PREFLIGHT_PIN={"bytes":7920,"sha256":"eef8bffd97cbfeff64f104b7d53158b3c5f080f317e22a3b46a93f67672d19f9","git_blob":"67dba24ee07bb18f3965bd436ccb16a70df3e2ee"}
DONOR_PREFLIGHT_PIN={"bytes":9604,"sha256":"e82da341caca9d4787f88755bd967cf8c5bc328ffdd64b944ddefeaa19a6319c","git_blob":"1bd6dc41c97b71b0466a438900ee667612795273"}
PLAN_PIN={"bytes":232668,"sha256":"8186d412ee5f84eb8e1a88c3d2702b01eefcd4648c8ccd639421675e8a7ae69f","git_blob":"be50bbb82f946efa847521db402c40d3c3638373"}
TEMP_PREFIX="root972-fixed-five-queue5-once"
ORIGINAL_EXPORTS=["EnvelopeError","need","identity","pin3","unique","save","new_bytes","child_environment","components","select_zip","destination","base_relative","expected_original","hydrate","literal_transport","check_activation_identity","process_limits","one_process"]
TRANSPORT_EXPORTS=("need","identity","checked","saved","SafeRedirect","api","blob","content","core_pin","exact_path","download_exact","original_artifact")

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
    need(P["schema"]=="p196.root972.hosted-fixed-five-plan.v1" and
         P["status"]=="ROOT_FROZEN_HOSTED_FIXED_FIVE_QUEUE" and P["repository"]==REPOSITORY,
         "Fixed queue envelope remains disabled")
    need(P["sources"]==FIXED_SOURCES and P["execution"]["authorized"] is True and
         P["execution"]["owner"]=="Root972" and P["execution"]["automatic_retry"] is False,
         "Wrong explicit fixed-five selection")
    need(P["execution"]["prepare_timeout_seconds"]==600 and
         P["execution"]["queue_timeout_seconds"]==4050 and P["execution"]["queue_budget_seconds"]==3900 and
         P["execution"]["provider_executions"]==0 and P["execution"]["source_count"]==5 and
         P["execution"]["per_source_gates"]==["compile","default_replay","imported_axiom_audit","full_literal_audit"],
         "Changed queue or per-source budget")
    need(P["original_envelope"]==ORIGINAL_ENVELOPE_PIN and
         P["original"]["transport_controller"]==TRANSPORT_PIN and
         P["hydration_limits"]=={"max_zip_entries":12000,"max_total_uncompressed_bytes":4294967296,
             "max_member_bytes":536870912,"archive_downloads":1,"automatic_retry":False},
         "Original one-archive hydration policy differs")
    F=P["fresh"]
    need(F["status"]=="ROOT_SELECTED_FIXED_FIVE_QUEUE" and F["pending_files"]==[] and
         F["initial_provider_count"]==96 and F["initial_context_files"]==207 and
         F["trace_scope"]=="QUALIFIED_COPY_ONLY_PROVIDER_REQUIRED_BY_SELECTED_CAPS",
         "Initial shared context remains incomplete")
    for key in ("adapter","config","guard","input_map","policy","authority","finalizer",
                "selection","provider_plan","independent_adapter_peer"):
        G["pin3"](F[key])
    need(P["preflight"]["original_pin"]==ORIGINAL_PREFLIGHT_PIN and
         P["preflight"]["donor_pin"]==DONOR_PREFLIGHT_PIN and
         P["preflight"]["counts"]==[14,8,22] and P["preflight"]["required_before_artifact_acquisition"] is True,
         "Required pure preflight programs differ")
    G["pin3"](P["preflight"]["queue_pin"])
    G["pin3"](P["preflight"]["transport_pin"])
    G["pin3"](P["preflight"]["queue3_context_pin"])
    need(P["preflight"]["queue3_context_count"]==14 and
         P["preflight"]["queue3_context_required_before_artifact_acquisition"] is True,
         "Missing original-queue3 context regression gate")
    need(P["preflight"]["transport_count"]==10 and
         P["preflight"]["transport_required_before_artifact_acquisition"] is True and
         P["staged_input_transport"]=={"small_contents_threshold_bytes":1048576,"maximum_input_bytes":16777216,"maximum_large_metadata_bytes":65536,"small_json_bound":"max(65536, 2 * exact_pin.bytes + 16384)","required_metadata":["exact_immutable_commit","path","type=file","size","git_blob"],"inline_encoding":"base64","large_encoding":"none","large_content":"","cached_bytes":"WHOLE_SHA256_GIT_BLOB_LENGTH_VERIFIED_BEFORE_METADATA_REQUEST","fallback_body_fetch":False,"automatic_retry":False,"accept":"application/vnd.github.object+json","reuse_original_authenticated_opener":True},
         "Missing exact staged-input transport regression gate")
    need(P["independent_control_review"]=={
         "selection":"ONLY_IN_ACTIVATE_AFTER_FROZEN_FILE_REVIEW",
         "required_report_status":"PASS_HOSTED_FIXED_FIVE_QUEUE_ENVELOPE_REVIEW"},
         "Missing separate final control review")
    files=F["files"];seen=set()
    need(1<=len(files)<=512,"Bounded queue input count differs")
    for row in files:
        relative="/".join(G["components"](row["path"]))
        need(relative==row["path"] and relative not in seen and row["mode"]==0o644,
             "Duplicate, unsafe, or executable queue input")
        G["pin3"](row["pin"]);seen.add(relative)
    need({"CONFIG.local.json","controls/queue_runner.py","controls/queue_policy.py",
          "controls/queue_authority.py","controls/queue_finalizer.py","inputs/QUEUE_SELECTION.json",
          "inputs/PROVIDER_PLAN.json"}<=seen,"Missing fixed queue control input")
    return files

def preflight_and_cache(P,G,H,out,original_path):
    F=P["fresh"]
    cache=out/"INPUT_CACHE";cache.mkdir()
    memo={}
    def blob(pin):
        key=pin["git_blob"]
        if key not in memo:memo[key]=H["blob"](pin)
        need(identity(memo[key])==G["pin3"](pin),"Cached identity differs")
        return memo[key]
    for row in F["files"]:
        G["new_bytes"](cache/row["path"],blob(row["pin"]))
    config=G["unique"]((cache/"CONFIG.local.json").read_bytes())
    mapping=G["unique"](blob(F["input_map"]))
    G["new_bytes"](out/"INPUT_MAP.json",blob(F["input_map"]))
    need(mapping["files"]==F["files"] and mapping["control_root"]==str(ROOT) and
         mapping["context"]==str(CONTEXT),"Queue file map differs")
    need(identity((cache/"CONFIG.local.json").read_bytes())==F["config"] and
         config["adapter_pin"]==F["adapter"] and config["fresh_authority"]["pin"]==F["guard"] and
         config["selection"]["pin"]==F["selection"] and config["provider_plan"]["pin"]==F["provider_plan"] and
         config["status"]=="ROOT_FROZEN_FIXED_FIVE_QUEUE" and config["execution_authorized"] is True,
         "Queue config is disabled or differs")
    for key,path in (("adapter","controls/queue_runner.py"),("policy","controls/queue_policy.py"),
                     ("authority","controls/queue_authority.py"),("finalizer","controls/queue_finalizer.py")):
        need(identity((cache/path).read_bytes())==F[key],"Queue operational control differs")
    original_tests=out/"PREFLIGHT_ORIGINAL.py"
    donor_tests=out/"PREFLIGHT_DONOR.py"
    queue_tests=out/"PREFLIGHT_QUEUE.py"
    transport_tests=out/"PREFLIGHT_STAGED_TRANSPORT.py"
    context_tests=out/"PREFLIGHT_ORIGINAL_QUEUE3_CONTEXT.py"
    for path,pin in ((original_tests,ORIGINAL_PREFLIGHT_PIN),(donor_tests,DONOR_PREFLIGHT_PIN),
                     (queue_tests,P["preflight"]["queue_pin"]),(transport_tests,P["preflight"]["transport_pin"]),
                     (context_tests,P["preflight"]["queue3_context_pin"])):
        G["new_bytes"](path,blob(pin))
    donor_inputs=out/"DONOR_PREFLIGHT_INPUTS";donor_inputs.mkdir()
    for name,relative in P["preflight"]["donor_files"].items():
        G["new_bytes"](donor_inputs/name,(cache/relative).read_bytes())
    donor_config=G["unique"]((donor_inputs/"CONFIG.json").read_bytes())
    for descriptor in donor_config["local_verified_providers"].values():
        for record in descriptor["files"].values():
            G["new_bytes"](donor_inputs/"local_provider"/record["path"],(cache/record["path"]).read_bytes())
    G["new_bytes"](donor_inputs/"ORIGINAL_READY.json",blob(P["original"]["ready"]))
    component=cache/"inputs/queue3_context_fixture/COMPONENT.py"
    need((cache/"controls/queue_runner.py").read_bytes().count(component.read_bytes())==1,
         "Pure metadata component differs from actual selected runner")
    calls=[
        ("pure_original_preflight",14,[sys.executable,"-B",str(original_tests),"--controller",str(original_path)]),
        ("pure_donor_preflight",8,[sys.executable,"-B",str(donor_tests),
            "--controller",str(cache/P["preflight"]["donor_controller"]),
            "--original",str(original_path),"--plan",str(cache/P["preflight"]["donor_plan"]),
            "--inputs",str(donor_inputs)]),
        ("pure_fixed_queue_preflight",22,[sys.executable,"-B",str(queue_tests),
            "--policy",str(cache/"controls/queue_policy.py"),"--runner",str(cache/"controls/queue_runner.py"),
            "--authority",str(cache/"controls/queue_authority.py"),"--finalizer",str(cache/"controls/queue_finalizer.py"),
            "--original-finalizer",str(cache/"original/FINALIZER85.py"),
            "--donor",str(cache/"original/SINGLETON_ADAPTER.py"),
            "--selection",str(cache/"inputs/QUEUE_SELECTION.json"),"--controller",str(Path(__file__).resolve()),
            "--plan",str(out/"PLAN.json"),"--original-envelope",str(original_path)]),
        ("pure_staged_transport_preflight",10,[sys.executable,"-B",str(transport_tests),
            "--controller",str(Path(__file__).resolve()),
            "--transport",str(Path(os.environ["RUNNER_TEMP"])/(TEMP_PREFIX+"-TRANSPORT.py")),
            "--plan",str(out/"PLAN.json"),"--report",str(out/"STAGED_TRANSPORT_TESTS.json")]),
        ("pure_original_queue3_context_preflight",14,[sys.executable,"-B",str(context_tests),
            "--component",str(component),
            "--original-function",str(cache/"inputs/queue3_context_fixture/ORIGINAL_FUNCTION.py"),
            "--delta",str(cache/"inputs/queue3_context_fixture/DELTA.json"),
            "--fixture-manifest",str(cache/"inputs/queue3_context_fixture/FIXTURE.json"),
            "--root",str(cache)])
    ]
    for name,count,argv in calls:
        result=G["one_process"](name,argv,out,120,out)
        need(result["exit_code"]==0 and not result["timed_out"],"Mandatory pure preflight failed: "+name)
        stderr=(out/name/"STDERR.txt").read_text()
        need(re.search(r"Ran "+str(count)+r" tests in ",stderr) and stderr.rstrip().endswith("OK"),
             "Incomplete pure preflight: "+name)
    return cache,config,memo

def staged_contents_metadata(H,endpoint,maximum):
    """Use the original authenticated opener with explicit Contents object media."""
    prefix="contents/"+urllib.parse.quote(PACKET+"/files/",safe="/")
    need(isinstance(endpoint,str) and
         re.fullmatch(re.escape(prefix)+r"[^?#]+\?ref=[0-9a-f]{40}",endpoint) and
         isinstance(maximum,int) and not isinstance(maximum,bool) and 0<maximum<=2113536,
         "Invalid bounded staged metadata request")
    request=urllib.request.Request("https://api.github.com/repos/"+REPOSITORY+"/"+endpoint,
        headers={"Authorization":"Bearer "+H["os"].environ["GITHUB_TOKEN"],
                 "Accept":"application/vnd.github.object+json",
                 "User-Agent":"p196-root972-fixed-five-staged-input"})
    with H["OPENER"].open(request,timeout=60) as response:
        raw=response.read(maximum+1)
    need(len(raw)<=maximum,"Response exceeds exact bounded staged metadata")
    return json.loads(raw)

def staged_input_binding(H,path,stage,expected,data):
    """Bind exact staged metadata to already verified cached bytes; never fetch a fallback body."""
    need(isinstance(stage,str) and re.fullmatch(r"[0-9a-f]{40}",stage),
         "Exact staged commit is required")
    need(isinstance(path,str) and path.startswith(PACKET+"/files/") and
         all(part not in ("",".","..") for part in path.split("/")) and
         not any(char in path for char in ("\0","\\",":","?","#")),
         "Unsafe staged queue input path")
    need(isinstance(expected,dict) and set(expected)=={"bytes","sha256","git_blob"} and
         isinstance(expected["bytes"],int) and not isinstance(expected["bytes"],bool) and
         0<=expected["bytes"]<=16777216 and
         isinstance(expected["sha256"],str) and re.fullmatch(r"[0-9a-f]{64}",expected["sha256"]) and
         isinstance(expected["git_blob"],str) and re.fullmatch(r"[0-9a-f]{40}",expected["git_blob"]),
         "Invalid exact staged input pin")
    need(identity(data)==expected,"Cached staged input identity differs")
    maximum=max(65536,2*expected["bytes"]+16384) if expected["bytes"]<=1048576 else 65536
    endpoint="contents/"+urllib.parse.quote(path,safe="/")+"?ref="+stage
    doc=staged_contents_metadata(H,endpoint,maximum)
    need(isinstance(doc,dict) and doc.get("type")=="file" and doc.get("path")==path and
         isinstance(doc.get("size"),int) and not isinstance(doc.get("size"),bool) and
         doc["size"]==expected["bytes"] and doc.get("sha")==expected["git_blob"],
         "Exact staged commit/path/size/blob metadata differs")
    encoding=doc.get("encoding")
    if encoding=="base64":
        need(expected["bytes"]<=1048576 and isinstance(doc.get("content"),str),
             "Unexpected inline staged input body")
        inline=base64.b64decode("".join(doc["content"].split()),validate=True)
        need(identity(inline)==expected and inline==data,"Inline staged input differs from verified cache")
    else:
        need(encoding=="none" and expected["bytes"]>1048576 and doc.get("content")=="",
             "Expected empty large-file Contents metadata")
    record={"path":path,"ref":stage,"pin":expected,"encoding":encoding,
            "method":"GET_EXACT_CONTENTS_METADATA_AND_VERIFIED_CACHE","response_bound":maximum,
            "accept":"application/vnd.github.object+json",
            "requests":1,"retries":0,"fallback_body_requests":0}
    H["TRANSPORT"].append(record)
    return record

def stage_queue(P,G,H,cache,stage,out):
    need(not ROOT.exists() and not CONTEXT.exists(),"Queue owned roots already exist")
    ROOT.mkdir(parents=True,exist_ok=False)
    for row in P["fresh"]["files"]:
        data=(cache/row["path"]).read_bytes()
        need(identity(data)==G["pin3"](row["pin"]),"Cached queue input changed")
        staged_input_binding(H,PACKET+"/files/"+row["path"],stage,G["pin3"](row["pin"]),data)
        G["new_bytes"](ROOT/row["path"],data)
        (ROOT/row["path"]).chmod(0o644)
        H["exact_path"](ROOT/row["path"],row["pin"],0o644)
    G["save"](out/"STAGED_QUEUE.json",{"status":"EXACT_NEW_QUEUE_ROOT_STAGED",
         "files":P["fresh"]["files"],"original_runtime_modified":False,"native_calls":0})

def main(out):
    need(PLAN_PIN is not None,"Disabled queue plan has not been selected")
    temp=Path(os.environ["RUNNER_TEMP"])
    original_path=temp/(TEMP_PREFIX+"-ORIGINAL_ENVELOPE.py")
    G=load_original(original_path)
    H=G["literal_transport"](temp/(TEMP_PREFIX+"-TRANSPORT.py"),out)
    try:
        raw=H["blob"](PLAN_PIN);G["new_bytes"](out/"PLAN.json",raw)
        P=G["unique"](raw);validate_plan(P,G);F=P["fresh"]
        activation_raw=(temp/(TEMP_PREFIX+"-ACTIVATE.json")).read_bytes()
        need(activation_raw==H["content"](PACKET+"/ACTIVATE.json",os.environ["GITHUB_SHA"]),
             "Actual queue activation bytes differ")
        a=G["unique"](activation_raw)
        expected={"schema":"P196_ROOT972_FIXED_FIVE_QUEUE_ACTIVATION_V1","status":"ROOT_ACTIVATED",
            "controller":identity(Path(__file__).read_bytes()),"workflow":G["pin3"](a["workflow"]),
            "plan":PLAN_PIN,"independent_control_review":G["pin3"](a["independent_control_review"]),
            "source_order":FIXED_SOURCES,"entry_owner":"Root972",
            "execution_scope":"ONE_ARCHIVE_FIXED_FIVE_DAG_FOUR_GATES_PER_SOURCE_NO_RETRY"}
        env=dict(os.environ);env["ACTIVATION_GIT_BLOB"]=identity(activation_raw)["git_blob"]
        event=G["unique"](Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
        commit=H["api"]("commits/"+env["GITHUB_SHA"],2097152)
        run=H["api"]("actions/runs/"+env["GITHUB_RUN_ID"],262144)
        G["check_activation_identity"](expected,a,env,event,commit,run)
        review_raw=H["blob"](a["independent_control_review"]);review=G["unique"](review_raw)
        need(review["status"]=="PASS_HOSTED_FIXED_FIVE_QUEUE_ENVELOPE_REVIEW" and review["failed"]==0 and
             review["controller"]==expected["controller"] and review["plan"]==PLAN_PIN and
             review["workflow"]==a["workflow"] and review["tests"]==P["preflight"]["queue_pin"] and
             review["original_tests"]==ORIGINAL_PREFLIGHT_PIN and review["donor_tests"]==DONOR_PREFLIGHT_PIN,
             "Final exact queue control review differs")
        for key in ("adapter","config","guard","input_map","policy","authority","finalizer","selection","provider_plan"):
            need(review[key]==F[key],"Final review omits exact queue binding: "+key)
        need(review["adapter_peer"]==F["independent_adapter_peer"],"Acyclic adapter review differs")
        G["new_bytes"](out/"INDEPENDENT_CONTROL_REVIEW.json",review_raw)
        peer_raw=H["blob"](F["independent_adapter_peer"]);peer=G["unique"](peer_raw)
        need(peer["status"]=="PASS_FIXED_FIVE_QUEUE_ADAPTER_SELECTION_REVIEW" and peer["failed"]==0,
             "Independent queue adapter review not closed")
        for key in ("adapter","config","guard","input_map","policy","authority","finalizer","selection","provider_plan"):
            need(peer[key]==F[key],"Adapter review omits exact queue binding: "+key)
        G["new_bytes"](out/"INDEPENDENT_ADAPTER_REVIEW.json",peer_raw)
        stage=a["stage_commit"]
        stage_files=[(PACKET+"/CONTROLLER.py",expected["controller"]),(PACKET+"/PLAN.json",PLAN_PIN),
            (PACKET+"/TRANSPORT_ORIGINAL.py",TRANSPORT_PIN),(PACKET+"/ENVELOPE_ORIGINAL.py",ORIGINAL_ENVELOPE_PIN),
            (PACKET+"/PREFLIGHT_ORIGINAL.py",ORIGINAL_PREFLIGHT_PIN),(PACKET+"/PREFLIGHT_DONOR.py",DONOR_PREFLIGHT_PIN),
            (PACKET+"/PREFLIGHT_QUEUE.py",P["preflight"]["queue_pin"]),
            (PACKET+"/PREFLIGHT_STAGED_TRANSPORT.py",P["preflight"]["transport_pin"]),
            (PACKET+"/PREFLIGHT_ORIGINAL_QUEUE3_CONTEXT.py",P["preflight"]["queue3_context_pin"]),(WORKFLOW,a["workflow"])]
        for path,pin in stage_files:H["checked"](H["content"](path,stage),G["pin3"](pin))
        G["new_bytes"](out/"ACTIVATE.json",activation_raw)
        G["save"](out/"ACTIVATION_CUSTODY.json",{"commit":commit,"run":run,"event":event,
             "stage_files":[{"path":p,"pin":v} for p,v in stage_files]})
        cache,C,memo=preflight_and_cache(P,G,H,out,original_path)
        originals={}
        for name in ("ready","restoration","fixture_plan","adapter","config","owner_inventory"):
            pin=P["original"][name]
            data=memo.get(pin["git_blob"])
            if data is None:data=H["blob"](pin)
            need(identity(data)==G["pin3"](pin),"Original metadata cache differs")
            G["new_bytes"](out/"original_metadata"/(name+".txt"),data)
            if name in ("ready","restoration","fixture_plan"):originals[name]=G["unique"](data)
        G["expected_original"](P,originals["ready"],originals["restoration"],originals["fixture_plan"])
        original_run=H["api"]("actions/runs/"+str(P["original_artifact"]["run_id"]),262144)
        need(original_run["head_sha"]==P["original_artifact"]["head"] and
             original_run["status"]=="completed" and original_run["conclusion"]=="success",
             "Original preparation run differs")
        G["save"](out/"ORIGINAL_RUN.json",original_run)
        archives=temp/(TEMP_PREFIX+"-archive-"+env["GITHUB_RUN_ID"]);archives.mkdir(exist_ok=False)
        archive=H["original_artifact"](P["original_artifact"],archives,"PREPARATION2")
        G["hydrate"](archive,P,originals["ready"],originals["restoration"],originals["fixture_plan"],H,out)
        stage_queue(P,G,H,cache,stage,out)
        adapter=ROOT/"controls/queue_runner.py"
        common=["--config-sha256",F["config"]["sha256"]]
        prep=G["one_process"]("queue_copy_prepare",[sys.executable,"-B",str(adapter),"prepare",*common],
            ROOT,P["execution"]["prepare_timeout_seconds"],out)
        need(prep["exit_code"]==0 and not prep["timed_out"],"Fixed queue copy-only preparation failed")
        ready_raw=(CONTEXT/"QUEUE_READY.json").read_bytes();ready_pin=identity(ready_raw)
        H["exact_path"](CONTEXT/"QUEUE_READY.json",ready_pin,0o444)
        ready=G["unique"](ready_raw)
        printed=G["unique"]((out/"queue_copy_prepare/STDOUT.txt").read_bytes())
        need(ready["status"]=="PASS_COPY_ONLY_FIXED_FIVE_PREPARATION_UNENTERED" and
             ready["provider_count"]==96 and len(ready["context_files"])==207 and
             len(ready["runtime_records"])==1497 and ready["source_order"]==FIXED_SOURCES and
             ready["config"]==F["config"] and ready["adapter"]==F["adapter"] and
             ready["native_actions"]==ready["provider_builds"]==ready["provider_replays"]==0 and
             printed["ready"]==ready_pin and printed["provider_count"]==96 and printed["context_files"]==207,
             "Prepared fixed queue READY differs")
        G["new_bytes"](out/"ACTUAL_QUEUE_READY.json",ready_raw)
        need(all(not (CONSUMPTION/(s+".json")).exists() for s in FIXED_SOURCES),
             "A fixed source is already consumed before dispatch")
        G["save"](out/"QUEUE_DISPATCH_ONCE.json",{"source_order":FIXED_SOURCES,"ready":ready_pin,
            "adapter":F["adapter"],"config":F["config"],"automatic_retry":False})
        result=G["one_process"]("fixed_queue_entry",[sys.executable,"-B",str(adapter),"run",*common,
            "--ready-sha256",ready_pin["sha256"]],ROOT,P["execution"]["queue_timeout_seconds"],out)
        result_path=ROOT/"evidence/QUEUE_RESULT.json";done_path=ROOT/"evidence/QUEUE_COMPLETION.json"
        report=G["unique"](result_path.read_bytes()) if result_path.is_file() else None
        done=G["unique"](done_path.read_bytes()) if done_path.is_file() else None
        ok=(result["exit_code"]==0 and not result["timed_out"] and report is not None and done is not None and
            report["status"]==done["status"]=="PASS_ALL_FIVE_FOUR_GATES" and
            done["source_order"]==FIXED_SOURCES and done["accepted"]==FIXED_SOURCES and
            done["native_processes"]==20 and done["provider_builds"]==done["provider_replays"]==0 and
            done["result"]==identity(result_path.read_bytes()) and
            report["final_shared_integrity_errors"]==done["final_shared_integrity_errors"]==[])
        G["save"](out/"QUEUE_OBSERVATION.json",{"status":"PASS_ORIGINAL_FIVE_SOURCE_RECEIPTS" if ok else
            "PARTIAL_OR_FAILED_QUEUE_PRESERVED","process":result,
            "result":identity(result_path.read_bytes()) if report is not None else None,
            "completion":identity(done_path.read_bytes()) if done is not None else None,
            "automatic_retry":False,"provider_replays":0})
        need(ok,"Fixed queue did not complete all five; original per-source outcomes preserved")
        return 0
    finally:
        G["save"](out/"TRANSPORT.json",H["TRANSPORT"])

def bounded_diagnostics(out):
    budget=131072
    paths=[out/"ENVELOPE_FAILURE.json",out/"QUEUE_OBSERVATION.json",
           ROOT/"evidence/QUEUE_COMPLETION.json",ROOT/"evidence/QUEUE_RESULT.json"]
    for source in FIXED_SOURCES:
        E=ROOT/"evidence"/source
        paths.extend([CONSUMPTION/(source+".json"),E/"COMPLETION.json",E/"SKIPPED.json",
                      E/"QUEUE_CONTROL_FAILURE.txt",E/"LOCAL_EXCEPTION.txt",E/"LEAN_VERIFICATION.json"])
        if (E/"logs").is_dir():paths.extend(sorted((E/"logs").glob("*.log")))
    for process in ("pure_original_preflight","pure_donor_preflight","pure_fixed_queue_preflight",
                    "pure_staged_transport_preflight","pure_original_queue3_context_preflight",
                    "queue_copy_prepare","fixed_queue_entry"):
        paths.extend([out/process/"PROCESS_RESULT.json",out/process/"STDERR.txt",out/process/"STDOUT.txt"])
    for path in paths:
        if not path.is_file() or path.is_symlink():continue
        raw=path.read_bytes();maximum=min(8192,budget)
        if maximum<=0:break
        full=len(raw)<=maximum
        data=raw if full else raw[:maximum//2]+raw[-(maximum-maximum//2):]
        record={"path":str(path),"original":identity(raw),"complete":full,
                "base64":base64.b64encode(data).decode(),"emitted_bytes":len(data)}
        if not full:record.update(head_bytes=maximum//2,tail_bytes=maximum-maximum//2,
                                  qualification="Noncontiguous original fragments; complete file retained in artifact.")
        print("P196_FIXED_QUEUE_DIAGNOSTIC "+json.dumps(record,sort_keys=True),flush=True)
        budget-=len(data)
if __name__=="__main__":
    out=Path(os.environ["RUNNER_TEMP"])/("p196-root972-fixed-five-queue5-once-"+os.environ["GITHUB_RUN_ID"])
    out.mkdir(parents=True,exist_ok=False);result=1
    try:
        result=main(out)
    except BaseException as error:
        save(out/"ENVELOPE_FAILURE.json",{"status":"FAILED_OR_BLOCKED_PRESERVED",
            "error_type":type(error).__name__,"owned_validation_message":str(error)[:500] if isinstance(error,RuntimeError) else None,
            "source_consumption_exists":{s:(CONSUMPTION/(s+".json")).is_file() for s in FIXED_SOURCES},
            "automatic_retry":False,"native_result_inferred":False})
    finally:
        try:bounded_diagnostics(out)
        except BaseException as error:
            print("P196_FIXED_QUEUE_DIAGNOSTIC_FAILURE "+json.dumps({"error_type":type(error).__name__,
                "original_evidence_preserved":True}),flush=True)
    raise SystemExit(result)
