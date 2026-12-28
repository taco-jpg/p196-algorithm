#!/usr/bin/env python3
"""Inert control source for one separately reserved exact PARTIAL continuation."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import resource
import signal
import stat
import subprocess
import sys
import time
import urllib.request
import urllib.error

MiB = 1048576
WORKSPACE = Path("/home/runner/work/p196-algorithm/p196-algorithm")
PACKAGE = WORKSPACE / "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/partial_continuation_0001/hosted_continuation_0001"
OUTPUT = Path("/home/runner/work/_temp/p196-original196-partial-continuation-0001-output")
SCOPE = "original196-partial-continuation-0001"
BRANCH = "research/41ada-original196-partial-continuation-0001"
WORKFLOW = ".github/workflows/research-41ada-original196-partial-continuation-0001.yml"
PREDECESSOR = Path("/home/runner/work/_temp/p196-original196-partial-continuation-0001-input/prior_result.json")
METADATA_ATTEMPTED = False
PHASE = "NOT_ENTERED"
ACTUAL = None
NODE_ATTEMPTED = False
OUTPUT_OWNED = False
BEFORE = None
PLAN = None

def require(value, message):
    if not value:
        raise ValueError(message)

def packed(value):
    return (json.dumps(value, indent=2, ensure_ascii=True) + "\n").encode("ascii")

def pin_bytes(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest()}

def relative(name):
    require(isinstance(name,str) and name and len(name)<=512, "relative path bound")
    p=PurePosixPath(name)
    require(not p.is_absolute() and str(p)==name and "\\" not in name and
            all(x not in ("",".","..") for x in name.split("/")), "relative path shape")
    return name

def stat_key(s):
    return (s.st_dev,s.st_ino,s.st_mode,s.st_size,s.st_mtime_ns,s.st_ctime_ns)

def read_regular(path, cap):
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        before=os.fstat(fd)
        require(stat.S_ISREG(before.st_mode) and before.st_size<=cap,"bounded regular file")
        pieces=[]
        remaining=before.st_size
        while remaining:
            chunk=os.read(fd,min(65536,remaining))
            require(chunk,"complete file read")
            pieces.append(chunk);remaining-=len(chunk)
        require(not os.read(fd,1) and stat_key(before)==stat_key(os.fstat(fd)),"stable complete bytes")
        return b"".join(pieces)
    finally:
        os.close(fd)

def pin_file(path, cap):
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        before=os.fstat(fd)
        require(stat.S_ISREG(before.st_mode) and before.st_size<=cap,"bounded stable hash source")
        h=hashlib.sha256()
        g=hashlib.sha1(("blob "+str(before.st_size)+"\0").encode("ascii"))
        seen=0
        while True:
            chunk=os.read(fd,65536)
            if not chunk: break
            seen+=len(chunk)
            require(seen<=cap,"hash source bound")
            h.update(chunk);g.update(chunk)
        require(seen==before.st_size and stat_key(before)==stat_key(os.fstat(fd)),"stable whole-file identity")
        return {"bytes":seen,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
    finally:
        os.close(fd)

def exact_pin(got, wanted):
    return all(got.get(k)==wanted.get(k) for k in ("bytes","sha256","git_blob"))

def write_once(name, value):
    relative(name)
    require("/" not in name,"owned output basename")
    raw=packed(value)
    require(len(raw)<=MiB,"metadata file bound")
    fd=os.open(OUTPUT/name,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    return pin_bytes(raw)

def hex_string(value,n):
    return isinstance(value,str) and len(value)==n and all(c in "0123456789abcdef" for c in value)

def runtime():
    actual={"candidate_sha":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
            "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),"event":os.environ.get("GITHUB_EVENT_NAME"),
            "branch":os.environ.get("GITHUB_REF_NAME"),"repository":os.environ.get("GITHUB_REPOSITORY"),
            "logical_job":os.environ.get("GITHUB_JOB")}
    require(Path(os.environ.get("GITHUB_WORKSPACE",""))==WORKSPACE and
            Path(__file__).absolute()==PACKAGE/"run_hosted.py","exact hosted paths")
    require(actual["repository"]=="taco-jpg/p196-algorithm" and actual["branch"]==BRANCH and
            actual["attempt"]=="1" and actual["event"]=="push" and
            actual["logical_job"]=="continue-original196" and
            hex_string(actual["candidate_sha"],40) and
            isinstance(actual["run_id"],str) and actual["run_id"].isdigit() and
            not actual["run_id"].startswith("0"),"exact current hosted tuple")
    require(os.environ.get("GITHUB_WORKFLOW_REF")==
            "taco-jpg/p196-algorithm/"+WORKFLOW+"@refs/heads/"+BRANCH,"exact workflow ref")
    head=subprocess.run(["git","rev-parse","HEAD","HEAD^@"],cwd=WORKSPACE,
                        capture_output=True,text=True,timeout=10,check=True).stdout.splitlines()
    require(len(head)==2 and head[0]==actual["candidate_sha"] and hex_string(head[1],40),
            "actual candidate and sole prepared parent")
    return actual,head[1]


def current_job(actual, parent, auth):
    global METADATA_ATTEMPTED
    require(not METADATA_ATTEMPTED, "current job metadata already entered")
    require(auth.get("runtime_projection_authorized") is True, "explicit Root current tuple projection")
    endpoint="/repos/taco-jpg/p196-algorithm/actions/runs/"+actual["run_id"]+"/attempts/1/jobs?per_page=100"
    write_once("current_job_metadata_claim.json", {"status":"ATTEMPTED_CLOSED_NO_RETRY","endpoint":endpoint,
        "maximum_GETs":1,"retry_budget":0,"Root_reservation_commit":auth["Root_reservation_commit"]})
    METADATA_ATTEMPTED=True
    token=os.environ.get("GITHUB_TOKEN")
    require(isinstance(token,str) and token and "\n" not in token and "\r" not in token,"metadata credential")
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, headers, newurl):
            return None
    opener=urllib.request.build_opener(NoRedirect())
    request=urllib.request.Request("https://api.github.com"+endpoint,headers={
        "Authorization":"Bearer "+token,"Accept":"application/vnd.github+json",
        "X-GitHub-Api-Version":"2022-11-28"})
    try:
        with opener.open(request,timeout=30) as response:
            raw=response.read(MiB+1)
            code=response.status
            link=response.headers.get("Link","")
    except urllib.error.HTTPError as error:
        try:
            raw=error.read(MiB+1);code=error.code;link=error.headers.get("Link","")
        finally:error.close()
    except BaseException as error:
        write_once("current_job_metadata_failure.json",{"status":"UNKNOWN_CLOSED_NO_RETRY",
            "error_class":type(error).__name__,"message":str(error)[:8192],
            "GETs":1,"Node_entered":False,"endpoint":endpoint})
        raise
    fd=os.open(OUTPUT/"current_job_metadata.raw.json",os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb") as stream:
        stream.write(raw);stream.flush();os.fsync(stream.fileno())
    require(code==200 and len(raw)<=MiB and 'rel="next"' not in link,"complete current job metadata")
    data=json.loads(raw)
    jobs=data.get("jobs")
    require(isinstance(jobs,list) and data.get("total_count")==len(jobs) and len(jobs)<=100,
        "complete single-page current job metadata")
    matches=[x for x in jobs if x.get("name")=="continue-original196" and
        x.get("status")=="in_progress" and x.get("run_id")==int(actual["run_id"]) and
        x.get("run_attempt")==1 and x.get("head_sha")==actual["candidate_sha"]]
    require(len(matches)==1 and type(matches[0].get("id")) is int and
        0<matches[0]["id"]<=9007199254740991,"unique exact numeric current job")
    bound={"candidate_sha":actual["candidate_sha"],"source_parent":parent,
        "run_id":int(actual["run_id"]),"job_id":matches[0]["id"],"attempt":1,"event":"push",
        "branch":BRANCH,"workflow_path":WORKFLOW,"job_name":"continue-original196"}
    write_once("current_job_metadata_receipt.json",{"status":"CURRENT_PROVIDER_JOB_BOUND",
        "actual":bound,"raw":pin_bytes(raw),"GETs":1,"retry_budget":0})
    return bound

def restore_predecessor(plan):
    descriptor=plan["predecessor"]["locator"]
    raw=read_regular(PACKAGE/relative(descriptor["path"]),MiB)
    require(exact_pin(pin_bytes(raw),descriptor),"exact current predecessor locator")
    locator=json.loads(raw)
    wanted=plan["predecessor"]["result"]
    require(locator["whole"]==wanted and locator["representation"]=="ORDERED_GIT_PARTS" and
        locator["stored_whole_git_blob"] is None and len(locator["parts"])==149 and
        0<wanted["bytes"]<=128*MiB,"exact complete predecessor descriptor")
    PREDECESSOR.parent.mkdir(mode=0o700,parents=False,exist_ok=False)
    write_once("predecessor_restore_claim.json",{"status":"ATTEMPTED_CLOSED_NO_RETRY",
        "descriptor":descriptor,"whole":wanted,"parts":149,"network_GETs":0})
    h=hashlib.sha256()
    g=hashlib.sha1(("blob "+str(wanted["bytes"])+"\0").encode("ascii"))
    seen=0; rows=[]
    fd=os.open(PREDECESSOR,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb") as target:
        for index,item in enumerate(locator["parts"],1):
            require(item["ordinal"]==index and item["offset"]==seen and
                0<item["bytes"]<=262144 and
                item["path"]=="parts/"+item["git_blob"]+".raw" and
                item["local_path"]=="predecessor_parts/"+item["git_blob"]+".raw",
                "strict current part order and local path")
            part=read_regular(PACKAGE/relative(item["local_path"]),262144)
            require(exact_pin(pin_bytes(part),item),"complete local part pin")
            target.write(part);h.update(part);g.update(part);seen+=len(part)
            require(seen<=wanted["bytes"],"whole predecessor size bound")
            rows.append({"ordinal":index,"offset":item["offset"],"bytes":len(part),
                "sha256":item["sha256"],"git_blob":item["git_blob"]})
        target.flush();os.fsync(target.fileno())
    got={"bytes":seen,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
    require(exact_pin(got,wanted),"complete predecessor ordered whole identity")
    write_once("predecessor_restore_receipt.json",{"status":"COMPLETE_PREDECESSOR_BYTES_RESTORED",
        "whole":got,"parts":rows,"descriptor":descriptor,"result_JSON_parsed":False,
        "transition_queries":0,"network_GETs":0,"mathematical_acceptance":False})
    return got

def admission(actual,parent):
    plan_raw=read_regular(PACKAGE/"continuation_plan.json",MiB)
    require(hashlib.sha256(plan_raw).hexdigest()==os.environ.get("P196_CONTINUATION_PLAN_SHA256"),
        "frozen continuation plan")
    plan=json.loads(plan_raw)
    require(plan["schema"]=="p196.original196.partial_continuation.hosted_plan.v1" and
        plan["scope"]==SCOPE and plan["status"]=="READY_FOR_SINGLE_ROOT_RESERVED_CONTINUATION" and
        plan["source_only"] is False and plan["execution_authorized"] is True,
        "source-only preparation cannot execute")
    limits=plan["cumulative_limits"]
    require(set(limits)=={"maxActions","maxProductRows","maxSafetyRows","maxImplications",
        "maxForcedSlots","maxForbiddenSlots","maxWallMilliseconds"} and
        all(type(x) is int and 0<x<=9007199254740991 for x in limits.values()) and
        limits["maxActions"]<=4503599627370495 and limits["maxWallMilliseconds"]==120000,
        "exact safe cumulative caps and fresh wall segment")
    require(plan["resources"]=={"hard_Node_seconds":180,"address_space_bytes":8589934592,
        "node_old_space_mib":4096,"stack_kib":262144,"Node_subprocess_limit":1,
        "continuation_call_limit":1,"fresh_constructor_limit":0},"unchanged resource caps")
    auth_raw=read_regular(PACKAGE/"Root_continuation_reservation.json",MiB)
    require(hashlib.sha256(auth_raw).hexdigest()==os.environ.get("P196_CONTINUATION_RESERVATION_SHA256"),
        "Root hosted reservation pin")
    auth=json.loads(auth_raw)
    exact={"schema":"p196.root.original196.partial_continuation.hosted_reservation.v1",
        "status":"ROOT_RESERVED_ONE_ORIGINAL196_PARTIAL_CONTINUATION_HOSTED",
        "authorized":True,"source_only":False,"scope":SCOPE,"operations_commit":parent,
        "plan_sha256":hashlib.sha256(plan_raw).hexdigest(),"branch":BRANCH,"workflow":WORKFLOW,
        "logical_job":"continue-original196","run_attempt":1,"event":"push","one_shot":True,
        "retry_budget":0,"Node_limit":1,"continuation_limit":1,"fresh_constructor_limit":0,
        "runtime_projection_authorized":True,"proof_acceptance":False}
    for key,value in exact.items():
        require(key in auth and type(auth[key]) is type(value) and auth[key]==value,
            "exact current Root reservation "+key)
    require(hex_string(auth.get("Root_reservation_commit"),40),"genuine Root reservation commit")
    controls={}
    for label,name,schema,status_value in [
        ("independent","independent_hosted_review.json",
         "p196.independent.original196.partial_continuation.operations_review.v1",
         "PASS_ORIGINAL196_PARTIAL_CONTINUATION_OPERATIONS_SOURCE_ONLY"),
        ("Root","Root_operations_adoption.json",
         "p196.root.original196.partial_continuation.operations_adoption.v1",
         "ACCEPTED_ORIGINAL196_PARTIAL_CONTINUATION_OPERATIONS_SOURCE_ONLY")]:
        body=read_regular(PACKAGE/name,MiB)
        require(exact_pin(pin_bytes(body),auth["review_pins"][label]),"current review whole pin")
        record=json.loads(body)
        require(record["schema"]==schema and record["status"]==status_value and
            record["reviewed_commit"]==parent,"current reviewed operations subject")
        fields=record["reviewed_fields"]
        for key,value in plan["required_runtime_review_fields"].items():
            require(key in fields and type(fields[key]) is type(value) and fields[key]==value,
                label+" literal current runtime field "+key)
        require(fields["continuation_plan_sha256"]==hashlib.sha256(plan_raw).hexdigest(),
            label+" current plan identity")
        controls[name]=pin_bytes(body)
    source=plan["source_authority"]
    source_raw=read_regular(PACKAGE/"reference/continuation_SOURCE_review.json",MiB)
    require(exact_pin(pin_bytes(source_raw),source),"genuine accepted continuation source review")
    record=json.loads(source_raw)
    target=plan["computational_sources"][0]
    require(source["commit"]=="49132a6fabc62ecb0a25c38afe298de027c9929b" and
        record["schema"]=="p196.independent.original196.partial_continuation.source_review.v1" and
        record["status"]=="PASS_ORIGINAL196_PARTIAL_CONTINUATION_SOURCE_ONLY" and
        record["source_bytes"]==target["bytes"] and record["source_git_blob"]==target["git_blob"] and
        record["source_sha256"]==target["sha256"],"same accepted continuation source")
    b=auth["continuation_authority"]
    require(b["current_actual"] is None and b["limits"]==limits and
        b["current_source_review"]==source["commit"] and
        b["Root_reservation_commit"]==auth["Root_reservation_commit"] and
        b["prior"]["result"]==plan["predecessor"]["result"] and
        hex_string(b["prior"]["complete_byte_custody_adoption"],40) and
        b["prior"]["complete_byte_custody_adoption"]==plan["predecessor"]["whole_byte_adoption"],
        "Root adopts exact complete predecessor and current caps before entry")
    protection={}
    require(isinstance(plan["frozen_files"],list) and
        len({r["path"] for r in plan["frozen_files"]})==len(plan["frozen_files"]),
        "unique frozen source/input/control paths")
    for row in plan["frozen_files"]:
        name=relative(row["path"])
        require(not name.startswith("predecessor_parts/"),"parts checked once by dedicated restorer")
        got=pin_file(PACKAGE/name,max(2*MiB,row["bytes"]))
        require(exact_pin(got,row),"frozen current source/input "+name)
        protection[name]={"absolute":str(PACKAGE/name),**got}
    for name,raw in [("continuation_plan.json",plan_raw),
                     ("Root_continuation_reservation.json",auth_raw),
                     ("reference/continuation_SOURCE_review.json",source_raw)]:
        protection[name]={"absolute":str(PACKAGE/name),**pin_bytes(raw)}
    for name,pin in controls.items():protection[name]={"absolute":str(PACKAGE/name),**pin}
    require(len(plan["inputs"])==7 and sum(r["bytes"] for r in plan["inputs"])==2738695,
        "exact frozen seven-input byte set")
    return plan,auth,protection

def bind_call(plan,auth,actual,whole):
    authority=dict(auth["continuation_authority"])
    require(authority["status"]=="ROOT_RESERVED_SINGLE_ORIGINAL196_PARTIAL_CONTINUATION" and
        authority["source_only"] is False and authority["authorized"] is True and
        authority["one_shot"] is True and authority["retry_budget"]==0,
        "exact entry authority selected by current Root")
    authority["current_actual"]=actual
    require(authority["prior"]["result"]==whole,"same restored predecessor")
    authority_pin=write_once("Root_continuation_binding.json",authority)
    identity={"status":"EXACT_EXECUTED_SOURCE_SET_AND_CURRENT_ACTUAL_VERIFIED",
        **{key:authority[key] for key in ("current_source","supplier_source","codec_source",
           "transport_source","current_source_review")},"actual":actual}
    runtime_pin=write_once("runtime_identity.json",identity)
    context={"schema":"p196.original196.partial_continuation.hosted_call_context.v1",
        "status":"EXACT_CURRENT_CONTINUATION_CALL_CONTEXT_VERIFIED",
        "outer_admission_verified":True,"current_actual":actual,
        "current_plan":pin_file(PACKAGE/"continuation_plan.json",MiB),
        "continuation_authority":authority_pin,"runtime_identity":runtime_pin,
        "predecessor_result":whole}
    context_pin=write_once("call_context.json",context)
    write_once("runtime_projection_receipt.json",{"status":"EXPLICIT_ROOT_RUNTIME_PROJECTION_APPLIED",
        "Root_reservation_commit":auth["Root_reservation_commit"],
        "static_reservation":pin_file(PACKAGE/"Root_continuation_reservation.json",MiB),
        "current_actual":actual,"authority":authority_pin,"runtime_identity":runtime_pin,
        "call_context":context_pin,"new_Root_authorship_claimed":False})
    return {name:{"absolute":str(OUTPUT/name),**pin_file(OUTPUT/name,MiB)}
        for name in ("Root_continuation_binding.json","runtime_identity.json","call_context.json")}

def child_limits():
    resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
    resource.setrlimit(resource.RLIMIT_STACK,(262144*1024,262144*1024))
    resource.setrlimit(resource.RLIMIT_FSIZE,(128*MiB,128*MiB))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))

def output_inventory():
    rows=[]
    total=0
    for path in sorted(OUTPUT.iterdir()):
        require(path.name!="output_files.json","inventory written only once")
        st=path.lstat()
        require(stat.S_ISREG(st.st_mode) and not stat.S_ISLNK(st.st_mode),"regular owned output only")
        got=pin_file(path,128*MiB)
        total+=got["bytes"]
        rows.append({"path":path.name,**got})
    return {"schema":"p196.original196.partial_continuation.complete_output_inventory.v1",
        "files":rows,"file_count":len(rows),"total_bytes":total,
        "within_aggregate_bound":total<=400*MiB,"aggregate_bound":400*MiB,
        "self_excluded":"output_files.json","mathematical_acceptance":False,
        "always_upload_is_intent_not_custody_proof":True}


def after_protection(before):
    after={}
    for name,wanted in before.items():
        got=pin_file(Path(wanted["absolute"]),max(2*MiB,wanted["bytes"]))
        after[name]={"absolute":wanted["absolute"],**got}
    return after

def main():
    global ACTUAL,NODE_ATTEMPTED,OUTPUT_OWNED,BEFORE,PLAN,PHASE
    require(len(sys.argv)==1,"no caller-selected source, inputs or output")
    environment,parent=runtime()
    ACTUAL=environment
    OUTPUT.mkdir(mode=0o700,parents=False,exist_ok=False)
    OUTPUT_OWNED=True
    PHASE="CURRENT_CONTROL_ADMISSION"
    write_once("actual_context.json",{"schema":"p196.original196.partial_continuation.actual_context.v1",
        "actual_environment":environment,"candidate_parent":parent,"workflow":WORKFLOW,
        "workspace":str(WORKSPACE),"provider_numeric_job_id":None,"proof_acceptance":False})
    PLAN,auth,BEFORE=admission(environment,parent)
    PHASE="LOCAL_PREDECESSOR_RESTORATION"
    whole=restore_predecessor(PLAN)
    PHASE="CURRENT_PROVIDER_JOB_BINDING"
    ACTUAL=current_job(environment,parent,auth)
    PHASE="EXPLICIT_RUNTIME_AUTHORITY_PROJECTION"
    BEFORE.update(bind_call(PLAN,auth,ACTUAL,whole))
    BEFORE["@predecessor"]={"absolute":str(PREDECESSOR),**whole}
    BEFORE["@current_job_metadata"]={"absolute":str(OUTPUT/"current_job_metadata.raw.json"),
        **pin_file(OUTPUT/"current_job_metadata.raw.json",MiB)}
    write_once("protected_before.json",{"files":BEFORE})
    write_once("operation_claim.json",{"scope":SCOPE,"actual":ACTUAL,
        "operations_commit":parent,"Root_reservation_commit":auth["Root_reservation_commit"],
        "continuation_limit":1,"fresh_constructor_limit":0,"Node_subprocess_limit":1,
        "automatic_retry":False,"exporter_calls":0,"compiler_calls":0,"kernel_calls":0,
        "axiom_audit_calls":0,"old_actual_scopes_reentered":False})
    PHASE="ONE_NODE_CONTINUATION"
    write_once("node_process_claim.json",{"status":"ATTEMPTED_CLOSED_NO_RETRY",
        "actual":ACTUAL,"Node_limit":1,"continuation_limit":1,"automatic_retry":False})
    command=["node","--max-old-space-size=4096","--stack_size=262144",
        str(PACKAGE/"source/run_continuation_once.mjs"),str(PACKAGE/"continuation_plan.json"),str(OUTPUT)]
    started=time.monotonic();timed_out=False;NODE_ATTEMPTED=True
    with open(OUTPUT/"node_stdout.log","xb") as stdout,open(OUTPUT/"node_stderr.log","xb") as stderr:
        child=subprocess.Popen(command,cwd=PACKAGE,stdout=stdout,stderr=stderr,
            env={k:os.environ[k] for k in ("PATH","LANG","LC_ALL","TZ") if k in os.environ},
            start_new_session=True,preexec_fn=child_limits)
        try:
            returncode=child.wait(timeout=180)
        except subprocess.TimeoutExpired:
            timed_out=True
            try:os.killpg(child.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            returncode=child.wait(timeout=10)
    wall=time.monotonic()-started
    PHASE="POSTEXECUTION_PROTECTION_AND_COMPLETE_CUSTODY"
    after=after_protection(BEFORE);unchanged=after==BEFORE
    write_once("protected_after.json",{"files":after,"unchanged":unchanged})
    stdout_pin=pin_file(OUTPUT/"node_stdout.log",128*MiB)
    stderr_pin=pin_file(OUTPUT/"node_stderr.log",128*MiB)
    log_bounds=stdout_pin["bytes"]<=4*MiB and stderr_pin["bytes"]<=4*MiB
    result_pin=pin_file(OUTPUT/"construction_result.json",128*MiB) if (OUTPUT/"construction_result.json").exists() else None
    continuation_pin=pin_file(OUTPUT/"continuation_receipt.json",MiB) if (OUTPUT/"continuation_receipt.json").exists() else None
    driver=json.loads(read_regular(OUTPUT/"node_receipt.json",MiB)) if (OUTPUT/"node_receipt.json").exists() else None
    summary_pin=pin_file(OUTPUT/"state_summary.json",MiB) if (OUTPUT/"state_summary.json").exists() else None
    result_complete=bool(driver and result_pin and continuation_pin and summary_pin and
        exact_pin(result_pin,driver.get("result",{})) and
        exact_pin(continuation_pin,driver.get("continuation_receipt",{})) and
        exact_pin(summary_pin,driver.get("state_summary",{})) and
        driver.get("status")=="COMPLETE_UNVERIFIED_CONTINUATION_RESULT_WRITTEN" and
        driver.get("current_actual")==ACTUAL and driver.get("predecessor")==whole and
        driver.get("continuation_invocations")==1 and driver.get("fresh_constructor_invocations")==0 and
        driver.get("node_invocations")==1 and driver.get("proof_acceptance") is False and
        driver.get("compiled") is False and driver.get("original196_resolved") is False)
    complete=returncode==0 and not timed_out and unchanged and log_bounds and result_complete
    write_once("execution_receipt.json",{
        "schema":"p196.original196.partial_continuation.execution_receipt.v1",
        "status":"COMPLETE_UNVERIFIED_CONTINUATION_OUTPUT" if complete else "FAILED_OR_INCOMPLETE_NO_ACCEPTANCE",
        "actual":ACTUAL,"predecessor":whole,"command":command,"returncode":returncode,
        "hard_timeout":timed_out,"wall_seconds":wall,"hard_seconds":180,
        "max_rss_kib":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        "node_subprocess_invocations":1,"fresh_constructor_invocations":0,
        "continuation_invocation_claim_present":(OUTPUT/"continuation_entered.json").exists(),
        "protected_inputs_unchanged":unchanged,"protected_input_count":len(BEFORE),
        "stdout":stdout_pin,"stderr":stderr_pin,"stdout_stderr_soft_bounds_pass":log_bounds,
        "complete_result_file":result_pin,"complete_continuation_receipt":continuation_pin,
        "complete_state_summary":summary_pin,
        "whole_pins_match_driver":result_complete,
        "result_status_reported":None if driver is None else driver.get("result_status"),
        "result_JSON_parsed":False,"exporter_calls":0,"compiler_calls":0,"kernel_calls":0,
        "axiom_audit_calls":0,"proof_acceptance":False,"original196_resolved":False,
        "automatic_retry":False,"old_actual_scopes_reentered":False})
    inventory=output_inventory();write_once("output_files.json",inventory)
    require(complete and inventory["within_aggregate_bound"],
        "current execution or complete output bound failed; raw files retained")
    PHASE="COMPLETE_UNVERIFIED_OUTPUT"
    return 0

if __name__=="__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        if OUTPUT_OWNED:
            try:
                write_once("coordinator_failure.json",{
                    "schema":"p196.original196.partial_continuation.coordinator_failure.v1",
                    "phase":PHASE,"error_class":type(exc).__name__,"message":str(exc)[:8192],
                    "actual":ACTUAL,"node_subprocess_attempted":NODE_ATTEMPTED,
                    "current_metadata_GET_attempted":METADATA_ATTEMPTED,
                    "automatic_retry":False,"complete_result_not_inferred":True,
                    "proof_acceptance":False,"compiler_calls":0,"kernel_calls":0,
                    "axiom_audit_calls":0,"exporter_calls":0,"fresh_constructor_calls":0})
            except Exception:pass
        print(type(exc).__name__+": "+str(exc)[:8192],file=sys.stderr)
        raise SystemExit(1)
