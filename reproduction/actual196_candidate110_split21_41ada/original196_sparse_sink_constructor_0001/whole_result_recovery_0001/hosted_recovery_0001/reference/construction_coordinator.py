#!/usr/bin/env python3
"""Inert control source for one fresh untrusted original196 constructor call."""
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

MiB = 1048576
WORKSPACE = Path("/home/runner/work/p196-algorithm/p196-algorithm")
PACKAGE = WORKSPACE / "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/hosted_construction_0001"
OUTPUT = Path("/home/runner/work/_temp/p196-original196-sparse-sink-construction-0001-output")
SCOPE = "original196-sparse-sink-construction-0001"
BRANCH = "research/41ada-original196-sparse-sink-construction-0001"
WORKFLOW = ".github/workflows/research-41ada-original196-sparse-sink-construction-0001.yml"
LIMITS = {"maxActions":500000,"maxProductRows":150000,"maxSafetyRows":150000,
          "maxImplications":500000,"maxForcedSlots":20000,"maxForbiddenSlots":500000,
          "maxWallMilliseconds":120000}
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
            actual["logical_job"]=="construct-original196" and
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

def admission(actual,parent):
    plan_raw=read_regular(PACKAGE/"construction_plan.json",MiB)
    require(hashlib.sha256(plan_raw).hexdigest()==os.environ.get("P196_ORIGINAL196_CONSTRUCTION_PLAN_SHA256"),
            "frozen construction plan")
    plan=json.loads(plan_raw)
    require(plan["schema"]=="p196.original196.sparse_sink_constructor.hosted_plan.v1" and
            plan["scope"]==SCOPE and plan["constructor_limits"]==LIMITS and
            all(type(x) is int for x in plan["constructor_limits"].values()),
            "current plan and exact typed unmeasured bounds")
    require(plan["resources"]=={
        "wall_seconds":180,"address_space_bytes":8589934592,"node_old_space_mib":4096,
        "stack_kib":262144,"node_subprocess_limit":1,"constructor_call_limit":1,"unmeasured":True},
        "fixed independent hard-resource bounds")
    auth_raw=read_regular(PACKAGE/"Root_construction_reservation.json",MiB)
    require(hashlib.sha256(auth_raw).hexdigest()==os.environ.get("P196_ORIGINAL196_CONSTRUCTION_RESERVATION_SHA256"),
            "Root reservation whole identity")
    auth=json.loads(auth_raw)
    exact={"schema":"p196.root.original196.fresh_constructor.reservation.v1",
        "status":"ROOT_RESERVED_ONE_FRESH_ORIGINAL196_CONSTRUCTOR","authorized":True,
        "scope":SCOPE,"operations_commit":parent,"plan_sha256":hashlib.sha256(plan_raw).hexdigest(),
        "branch":BRANCH,"workflow":WORKFLOW,"logical_job":"construct-original196",
        "run_attempt":1,"event":"push","node_subprocess_limit":1,"constructor_call_limit":1,
        "exporter_call_limit":0,"compiler_limit":0,"kernel_limit":0,"axiom_audit_limit":0,
        "automatic_retry":False,"old_frontier_restoration":False,"proof_acceptance":False}
    for key,value in exact.items():
        require(key in auth and type(auth[key]) is type(value) and auth[key]==value,
                "exact Root reservation "+key)
    require(hex_string(auth["Root_reservation_commit"],40),"genuine immutable Root reservation")
    controls={}
    for label,name,schema,status_value in [
        ("independent","independent_hosted_review.json",
         "p196.independent.original196.fresh_constructor.operations_review.v1",
         "PASS_ORIGINAL196_FRESH_CONSTRUCTOR_OPERATIONS_SOURCE_ONLY"),
        ("Root","Root_operations_adoption.json",
         "p196.root.original196.fresh_constructor.operations_adoption.v1",
         "ACCEPTED_ORIGINAL196_FRESH_CONSTRUCTOR_OPERATIONS_SOURCE_ONLY")]:
        raw=read_regular(PACKAGE/name,MiB)
        require(hashlib.sha256(raw).hexdigest()==auth[label+"_review_sha256"],
                "current "+label+" review pin")
        record=json.loads(raw)
        require(record["schema"]==schema and record["status"]==status_value and
                record["reviewed_commit"]==parent,"current "+label+" operations subject")
        fields=record["reviewed_fields"]
        for key,value in plan["required_runtime_review_fields"].items():
            require(key in fields and type(fields[key]) is type(value) and fields[key]==value,
                    label+" literal runtime field "+key)
        require(fields["construction_plan_sha256"]==hashlib.sha256(plan_raw).hexdigest(),
                label+" actual plan identity")
        controls[name]=pin_bytes(raw)
    protection={}
    require(len(plan["frozen_files"])==15,"exact 11 inputs/modules plus four current programs")
    require(len({r["path"] for r in plan["frozen_files"]})==15,"unique frozen paths")
    for row in plan["frozen_files"]:
        name=relative(row["path"])
        got=pin_file(PACKAGE/name,max(2*MiB,row["bytes"]))
        require(exact_pin(got,row),"frozen source/input "+name)
        protection[name]=got
    protection["construction_plan.json"]=pin_bytes(plan_raw)
    protection["Root_construction_reservation.json"]=pin_bytes(auth_raw)
    protection.update(controls)
    require(len(plan["inputs"])==7 and sum(r["bytes"] for r in plan["inputs"])<=4*MiB and
            all(r["bytes"]<=2*MiB for r in plan["inputs"]),"exact seven bounded frozen inputs")
    require(plan["fresh_only"] is True and plan["old_frontier_input"] is None and
            plan["exporter_invocations"]==0 and plan["mathematical_acceptance"] is False,
            "fresh computational-only boundary")
    return plan,auth,protection

def child_limits():
    resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
    resource.setrlimit(resource.RLIMIT_STACK,(262144*1024,262144*1024))
    resource.setrlimit(resource.RLIMIT_FSIZE,(128*MiB,128*MiB))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))

def after_protection(before):
    after={}
    for name,wanted in before.items():
        got=pin_file(PACKAGE/relative(name),max(2*MiB,wanted["bytes"]))
        after[name]=got
    return after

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
    return {"schema":"p196.original196.fresh_constructor.complete_output_inventory.v1",
        "files":rows,"file_count":len(rows),"total_bytes":total,
        "within_aggregate_bound":total<=400*MiB,"aggregate_bound":400*MiB,
        "self_excluded":"output_files.json","mathematical_acceptance":False,
        "always_upload_is_intent_not_custody_proof":True}

def main():
    global ACTUAL,NODE_ATTEMPTED,OUTPUT_OWNED,BEFORE,PLAN
    require(len(sys.argv)==1,"no caller-selected source, inputs, or output")
    ACTUAL,parent=runtime()
    OUTPUT.mkdir(mode=0o700,parents=False,exist_ok=False)
    OUTPUT_OWNED=True
    write_once("actual_context.json",{"schema":"p196.original196.fresh_constructor.actual_context.v1",
        "actual_environment":ACTUAL,"candidate_parent":parent,"workflow":WORKFLOW,
        "workspace":str(WORKSPACE),"provider_numeric_job_id":None,
        "provider_job_id_binding":"PENDING_ROOT_PROVIDER_METADATA","proof_acceptance":False})
    PLAN,auth,BEFORE=admission(ACTUAL,parent)
    write_once("protected_before.json",{"files":BEFORE})
    write_once("operation_claim.json",{"scope":SCOPE,"actual_environment":ACTUAL,
        "operations_commit":parent,"Root_reservation_commit":auth["Root_reservation_commit"],
        "constructor_limit":1,"node_subprocess_limit":1,"automatic_retry":False,
        "exporter_calls":0,"compiler_calls":0,"kernel_calls":0,"axiom_audit_calls":0})
    write_once("node_process_claim.json",{"status":"ONE_NODE_SUBPROCESS_ATTEMPT_RESERVED",
        "actual_environment":ACTUAL,"limit":1,"attempted":True,"automatic_retry":False})
    command=["node","--max-old-space-size=4096",str(PACKAGE/"source/run_constructor_once.mjs"),
             str(PACKAGE/"construction_plan.json"),str(OUTPUT)]
    started=time.monotonic()
    timed_out=False
    NODE_ATTEMPTED=True
    child=None
    with open(OUTPUT/"node_stdout.log","xb") as stdout,open(OUTPUT/"node_stderr.log","xb") as stderr:
        child=subprocess.Popen(command,cwd=PACKAGE,stdout=stdout,stderr=stderr,
            env={k:os.environ[k] for k in ("PATH","LANG","LC_ALL","TZ") if k in os.environ},
            start_new_session=True,preexec_fn=child_limits)
        try:
            returncode=child.wait(timeout=180)
        except subprocess.TimeoutExpired:
            timed_out=True
            try:
                os.killpg(child.pid,signal.SIGKILL)
            except ProcessLookupError:
                pass
            returncode=child.wait(timeout=10)
    wall=time.monotonic()-started
    after=after_protection(BEFORE)
    unchanged=after==BEFORE
    write_once("protected_after.json",{"files":after,"unchanged":unchanged})
    stdout_pin=pin_file(OUTPUT/"node_stdout.log",128*MiB)
    stderr_pin=pin_file(OUTPUT/"node_stderr.log",128*MiB)
    log_bounds=stdout_pin["bytes"]<=4*MiB and stderr_pin["bytes"]<=4*MiB
    result_pin=None
    if (OUTPUT/"construction_result.json").exists():
        result_pin=pin_file(OUTPUT/"construction_result.json",128*MiB)
    driver=None
    if (OUTPUT/"node_receipt.json").exists():
        driver=json.loads(read_regular(OUTPUT/"node_receipt.json",MiB))
    result_complete=bool(driver and result_pin and exact_pin(result_pin,driver.get("result",{})) and
        driver.get("status")=="COMPLETE_UNVERIFIED_CONSTRUCTION_RESULT_WRITTEN" and
        driver.get("proof_acceptance") is False and driver.get("compiled") is False)
    complete=returncode==0 and not timed_out and unchanged and log_bounds and result_complete
    write_once("execution_receipt.json",{
        "schema":"p196.original196.fresh_constructor.execution_receipt.v1",
        "status":"COMPLETE_UNVERIFIED_CONSTRUCTION_OUTPUT" if complete else "FAILED_OR_INCOMPLETE_NO_ACCEPTANCE",
        "actual_environment":ACTUAL,"command":command,"returncode":returncode,
        "hard_timeout":timed_out,"wall_seconds":wall,"hard_seconds":180,
        "max_rss_kib":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        "node_subprocess_invocations":1,"constructor_invocation_claim_present":(OUTPUT/"constructor_entered.json").exists(),
        "protected_inputs_unchanged":unchanged,"protected_input_count":len(BEFORE),
        "stdout":stdout_pin,"stderr":stderr_pin,"stdout_stderr_soft_bounds_pass":log_bounds,
        "complete_result_file":result_pin,"result_whole_pin_matches_driver":result_complete,
        "constructor_status_reported":None if driver is None else driver.get("result_status"),
        "Numeric11_FULL":None,"Sink_FULL":None,
        "exporter_calls":0,"compiler_calls":0,"kernel_calls":0,"axiom_audit_calls":0,
        "proof_acceptance":False,"original196_resolved":False,"automatic_retry":False})
    inventory=output_inventory()
    write_once("output_files.json",inventory)
    require(complete and inventory["within_aggregate_bound"],
            "current execution or complete output bound failed; raw files retained")
    return 0

if __name__=="__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        if OUTPUT_OWNED:
            try:
                write_once("coordinator_failure.json",{
                    "schema":"p196.original196.fresh_constructor.coordinator_failure.v1",
                    "error_class":type(exc).__name__,"message":str(exc)[:8192],
                    "actual_environment":ACTUAL,"node_subprocess_attempted":NODE_ATTEMPTED,
                    "automatic_retry":False,"complete_result_not_inferred":True,
                    "proof_acceptance":False,"compiler_calls":0,"kernel_calls":0,
                    "axiom_audit_calls":0,"exporter_calls":0})
            except Exception:
                pass
        print(type(exc).__name__+": "+str(exc)[:8192],file=sys.stderr)
        raise SystemExit(1)
