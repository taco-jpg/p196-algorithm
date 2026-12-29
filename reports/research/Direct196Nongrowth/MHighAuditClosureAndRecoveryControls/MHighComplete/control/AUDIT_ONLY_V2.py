#!/usr/bin/env python3
"""Disabled MHigh audit-only continuation. No launch without a separate explicit allocation."""
import argparse, hashlib, json, os, re, resource, signal, subprocess, sys, time
from pathlib import Path
from datetime import datetime, timezone
from decimal import Decimal

def utc():
    return datetime.now(timezone.utc).isoformat()
def pin(path):
    path=Path(path); size=path.stat().st_size
    sh=hashlib.sha256(); gh=hashlib.sha1(b"blob "+str(size).encode()+b"\0")
    total=0
    with path.open("rb") as f:
        while True:
            b=f.read(1048576)
            if not b: break
            total+=len(b); sh.update(b); gh.update(b)
    if total!=size or path.stat().st_size!=size:
        raise RuntimeError("File changed during read: "+str(path))
    return {"path":str(path),"bytes":size,"sha256":sh.hexdigest(),"git_blob":gh.hexdigest()}
def verify(expected):
    got=pin(expected["path"])
    for key in ("bytes","sha256","git_blob"):
        if key in expected and got[key]!=expected[key]:
            raise RuntimeError("Exact pin mismatch: "+expected["path"]+" "+key)
    return got
def write(path,value):
    path=Path(path)
    with path.open("x",encoding="utf-8",newline="\n") as f:
        f.write(json.dumps(value,indent=2,ensure_ascii=False)+"\n")
        f.flush(); os.fsync(f.fileno())
    directory=os.open(str(path.parent),os.O_RDONLY|os.O_DIRECTORY)
    try: os.fsync(directory)
    finally: os.close(directory)
def require(ok,message):
    if not ok: raise RuntimeError(message)

def child_resource_guard():
    resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})

def interrupt_as_exception(signum,frame):
    raise RuntimeError("Controller interrupted by signal "+str(signum))

def cleanup_child(child):
    """Best-effort group cleanup; leader exit does not prove descendant exit."""
    start=time.monotonic();errors=[];code=None;signals=[]
    previous={s:signal.getsignal(s) for s in (signal.SIGINT,signal.SIGTERM)}
    def request(sig):
        entry={"signal":int(sig),"pgid":child.pid}
        try:os.killpg(child.pid,sig);entry["status"]="sent"
        except ProcessLookupError:entry["status"]="no_such_process_group"
        except Exception as exc:entry["status"]="error";entry["error"]=repr(exc);errors.append(repr(exc))
        signals.append(entry)
    try:
        for s in previous:
            try:signal.signal(s,signal.SIG_IGN)
            except Exception as exc:errors.append(repr(exc))
        request(signal.SIGTERM)
        try:code=child.poll()
        except Exception as exc:errors.append(repr(exc))
        if code is None:
            try:code=child.wait(timeout=0.5)
            except Exception as exc:
                if not isinstance(exc,subprocess.TimeoutExpired):errors.append(repr(exc))
    finally:
        # Always target the retained PGID, including when its leader already exited.
        request(signal.SIGKILL)
        if code is None:
            try:code=child.wait(timeout=4.5)
            except Exception as exc:errors.append(repr(exc))
        try:
            polled=child.poll()
            if polled is not None:code=polled
        except Exception as exc:errors.append(repr(exc))
        for s,h in previous.items():
            try:signal.signal(s,h)
            except Exception as exc:errors.append(repr(exc))
    return {"seconds":time.monotonic()-start,"returncode":code,
            "termination_observed":code is not None,"termination_scope":"leader_only",
            "group_final_sigkill_attempted":True,"group_exhaustion_verified":False,
            "signals":signals,"errors":errors,"action":"term_then_unconditional_group_kill",
            "qualification":"No unconditional group-exhaustion or duration bound is claimed under host loss, SIGKILL, uninterruptible kernel state, or filesystem failure."}

def exact_standard_axioms(text,endpoints):
    require(len(endpoints)==2 and len(set(endpoints))==2,"Exact full5/12 endpoint pair required")
    allowed={"propext","Classical.choice","Quot.sound"}
    records={}
    for name in endpoints:
        hits=re.findall(r"^'?" + re.escape(name) + r"'? depends on axioms:\s*\[([^\]]*)\]\s*$",text,re.M)
        require(len(hits)==1,"Missing or duplicate exact axiom query: "+name)
        values=[x.strip() for x in hits[0].split(",") if x.strip()]
        require(len(values)==len(set(values)),"Duplicate axiom entry: "+name)
        require(set(values)<=allowed,"Nonstandard axiom: "+name)
        records[name]=values
    require(text.count("depends on axioms:")==2,"Unexpected axiom query output")
    return records

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("directory")
    ap.add_argument("--allocation",required=True)
    args=ap.parse_args()
    root=Path(args.directory).resolve()
    plan_path=root/"PLAN.json"
    p=json.loads(plan_path.read_text())
    require(str(root)==str(Path(p["prospective_output_directory"]).resolve()),
            "Only the single frozen continuation directory is allowed")
    allocation_path=Path(args.allocation).resolve()
    require(allocation_path.exists(),"DISABLED: explicit allocation file is absent")
    allocation_pin=pin(allocation_path)
    a=json.loads(allocation_path.read_text())
    require(pin(allocation_path)["sha256"]==allocation_pin["sha256"],"Allocation changed during read")
    plan_pin=pin(plan_path); controller_pin=pin(__file__)
    require(a.get("status")=="APPROVED_UNCHANGED_AUDIT_ONLY","DISABLED: allocation is not approved")
    require(a.get("plan_sha256")==plan_pin["sha256"],"Allocation does not bind this plan")
    require(a.get("controller_sha256")==controller_pin["sha256"],"Allocation does not bind this controller")
    require(controller_pin["sha256"]==p["controller"]["sha256"],"Frozen controller changed")
    require(a.get("holder")==370 and a.get("operator")==387,"Wrong holder/operator")
    require(a.get("approving_agent") in (365,370),"Missing authorized allocation owner")
    receipt=a.get("allocation_receipt")
    require(isinstance(receipt,dict) and isinstance(receipt.get("git_blob"),str) and len(receipt["git_blob"])==40,
            "Missing genuine allocation receipt binding")
    review=a.get("independent_control_review",{})
    require(review.get("decision")=="APPROVED_UNCHANGED_AUDIT_ONLY_V2",
            "DISABLED: independent controller decision is absent")
    require(isinstance(review.get("reviewer"),int) and review["reviewer"]!=387,
            "Controller author cannot supply the independent decision")
    require(review.get("plan_sha256")==plan_pin["sha256"] and
            review.get("controller_sha256")==controller_pin["sha256"],
            "Independent decision does not bind this exact V2 pair")
    review_receipt=review.get("receipt",{})
    require(isinstance(review_receipt,dict) and
            re.fullmatch(r"[0-9a-f]{40}",review_receipt.get("git_blob","")) is not None,
            "Independent review receipt is absent")
    require(p.get("resource_limits")=={"address_space_bytes":8589934592,"cpu_count":1},
            "Exact 8 GiB/one CPU gate is required")
    require(p.get("allowed_axioms")==["propext","Classical.choice","Quot.sound"],
            "Exact standard-three whitelist is required")
    claim=a.get("claim",{})
    require(claim.get("status")=="active","Claim is released, completed, or not active")
    now_ms=int(time.time()*1000)
    require(claim.get("taskId")==p["family_task_id"] and claim.get("agentNumber")==370,
            "Wrong native family claim")
    observed=p["observed_scope_at_preparation"]
    require(isinstance(claim.get("fence"),int) and claim["fence"]>=observed["fence"],
            "Missing current-or-newer genuine fence")
    require(claim.get("updatedAt",0)>=observed["updatedAt"],"Stale claim predates the V2 preparation")
    require(claim.get("updatedAt",now_ms+1)<=now_ms<claim.get("expiresAt",0),"Claim is not currently active")
    prior=Decimal(p["historical_family_active_seconds_decimal"])
    prior_cleanup=Decimal(p["historical_family_cleanup_seconds_decimal"])
    extra=Decimal(str(a.get("additional_active_seconds")))
    maximum=Decimal(str(a.get("audit_stage_max_seconds")))
    family_cap=Decimal(str(a.get("family_cap_seconds_decimal")))
    require(str(a.get("prior_active_seconds_decimal"))==str(prior),"Historical active charge changed")
    require(str(a.get("prior_cleanup_seconds_decimal"))==str(prior_cleanup),"Historical cleanup charge changed")
    require(extra==Decimal("240") and maximum==Decimal("240"),"Only the proposed 240-second audit is allowed")
    require(family_cap==Decimal(p["proposed_family_cap_seconds_decimal"]) and family_cap==prior+extra,
            "Family cap does not retain all old charges")
    require(not (root/"RESULT.json").exists() and not (root/"NATIVE_ATTEMPT_STARTED.json").exists(),
            "Existing continuation attempt; no implicit replay")
    historical=[]
    for h in p["historical_results"]:
        verify(h["pin"])
        r=json.loads(Path(h["pin"]["path"]).read_text())
        historical.append(r)
        require(r["status"]==h["status"],"Historical result changed")
    r0,r1=historical
    require(r0["status"]=="FAILED_COMPILE","Original failure is not preserved")
    require(r1["stages"][0]["status"]=="PASS" and r1["stages"][1]["status"]=="PASS",
            "Selected source lacks previous compile/checker success")
    require(r1["stages"][2]["status"]=="FAIL" and r1["stages"][2]["timed_out"],
            "Previous incomplete audit is not preserved")
    require(r1["outputs"]["olean"]["sha256"]==p["selected"]["olean"]["sha256"],
            "Wrong previously checked object")
    require(r1["stages"][1]["same_object_unchanged"] and
            r1["stages"][1]["same_object_after"]["olean"]["sha256"]==p["selected"]["olean"]["sha256"],
            "Prior default checker object mismatch")
    exact=[p["selected"]["source"],p["selected"]["audit"],p["selected"]["olean"],
           p["selected"]["ilean"],p["runtime"]["compiler"]]
    for row in p["accepted_closure"]:
        exact.extend([row["source"],row["object"]])
    current=[verify(v) for v in exact]
    stage=p["audit_stage"]
    require(stage["name"]=="imported_full_audit","Only the imported audit stage is allowed")
    require(stage["argv"]==[p["runtime"]["compiler"]["path"],"-j1","-DautoImplicit=false",
            "-DwarningAsError=true","-DElab.async=false","ImportedAudit.lean"],"Audit command changed")
    require(str(Path(stage["cwd"])/"ImportedAudit.lean")==p["selected"]["audit"]["path"],
            "Audit working directory mismatch")
    require(p["environment"]["LEAN_PATH"]==p["checked_object_directory"],
            "Object search path changed")
    # Final controller/source/audit/object readback immediately before any native invocation.
    require(pin(__file__)["sha256"]==controller_pin["sha256"],"Controller changed after preflight")
    for v in exact: verify(v)
    require(pin(plan_path)["sha256"]==plan_pin["sha256"],"Plan changed after preflight")
    require(pin(allocation_path)["sha256"]==allocation_pin["sha256"],"Allocation changed after preflight")
    cap=float(min(extra,maximum,family_cap-prior))
    require(cap>0,"No allocated active allowance remains")
    require(int(time.time()*1000)+int((cap+5.0)*1000)<claim["expiresAt"],
            "Fresh live claim must cover the complete proposed audit and managed cleanup window")
    logs=root/"logs"; logs.mkdir(exist_ok=True)
    out=logs/"1-imported_full_audit.stdout"; err=logs/"1-imported_full_audit.stderr"
    started={"started":utc(),"holder":370,"operator":387,"claim":claim,
             "plan":plan_pin,"controller":controller_pin,"allocation":allocation_pin,
             "prior_active_seconds_decimal":str(prior),"prior_cleanup_seconds_decimal":str(prior_cleanup),
             "stage_cap_seconds":cap,"accepted_provider_execution":0,"source_compilation":0,"default_checker_execution":0,
             "resource_limits":p["resource_limits"],"independent_control_review":review,
             "exact_preflight_snapshot":current,"stage":stage,
             "liveness_qualification":"This start record is evidence of a prospective invocation, not a guarantee after host destruction."}
    write(root/"NATIVE_ATTEMPT_STARTED.json",started)
    env=os.environ.copy(); env.update(p["environment"])
    env.update(LEAN_NUM_THREADS="1",OMP_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1")
    code=None; timed_out=False; error=None; cleanup=0.0; active=0.0; child=None
    child_snapshot=None; child_snapshot_pin=None
    cleanup_record={"seconds":0.0,"returncode":None,"termination_observed":False,
                    "errors":[],"action":"not_needed"}
    handlers={s:signal.getsignal(s) for s in (signal.SIGINT,signal.SIGTERM)}
    begin=time.monotonic()
    try:
        for s in handlers: signal.signal(s,interrupt_as_exception)
        with out.open("xb") as so,err.open("xb") as se:
            require(int(time.time()*1000)+int((cap+5.0)*1000)<claim["expiresAt"],
                    "Live claim window became insufficient during durable setup; no child launch")
            child=subprocess.Popen(stage["argv"],cwd=stage["cwd"],env=env,stdout=so,stderr=se,
                                   start_new_session=True,preexec_fn=child_resource_guard)
            # Popen(start_new_session=True) binds the new PGID to the child PID.
            # Persist and fsync this complete record before any wait call.
            child_snapshot={"pid":child.pid,"pgid":child.pid,
                            "pgid_binding":"Popen(start_new_session=True)",
                            "parent_pid":os.getpid(),"popen_returned_utc":utc(),
                            "monotonic_start":begin,"stage":stage,"started":started,
                            "resource_limits":p["resource_limits"],
                            "wait_started":False}
            write(root/"CHILD_STARTED.json",child_snapshot)
            child_snapshot_pin=pin(root/"CHILD_STARTED.json")
            wait_remaining=cap-(time.monotonic()-begin)
            if wait_remaining<=0: raise subprocess.TimeoutExpired(stage["argv"],cap)
            code=child.wait(timeout=wait_remaining)
            active=time.monotonic()-begin
            cleanup_record.update(returncode=code,termination_observed=True)
            so.flush();se.flush();os.fsync(so.fileno());os.fsync(se.fileno())
    except BaseException as exc:
        active=time.monotonic()-begin
        timed_out=isinstance(exc,subprocess.TimeoutExpired)
        error=None if timed_out else repr(exc)
        if child is not None:
            cleanup_record=cleanup_child(child)
            cleanup=cleanup_record["seconds"];code=cleanup_record["returncode"]
            if cleanup_record["errors"]:
                error=(error+"; " if error else "")+"cleanup: "+"; ".join(cleanup_record["errors"])
            if not cleanup_record["termination_observed"]:
                error=(error+"; " if error else "")+"CHILD_TERMINATION_NOT_OBSERVED"
    finally:
        for s,h in handlers.items(): signal.signal(s,h)
    active_decimal=Decimal(str(active))
    family=prior+active_decimal
    limit=None
    if active_decimal>maximum or active>cap: limit="AUDIT_STAGE_LIMIT"
    if family>family_cap: limit="FAMILY_CUMULATIVE_LIMIT"
    unchanged=True; after=[]
    try:
        after=[verify(v) for v in exact]
    except Exception as exc:
        unchanged=False; error=(error+"; " if error else "")+repr(exc)
    text=""
    if out.exists(): text+=out.read_text(errors="replace")
    if err.exists(): text+="\n"+err.read_text(errors="replace")
    queries={n:[line for line in text.splitlines() if n in line] for n in p["endpoints"]}
    axiom_records={};axiom_error=None
    try: axiom_records=exact_standard_axioms(text,p["endpoints"])
    except Exception as exc: axiom_error=repr(exc)
    axioms_ok=axiom_error is None and "sorryAx" not in text
    passed=code==0 and not timed_out and error is None and limit is None and unchanged and axioms_ok
    result={"schema":"p196-387-MHigh-audit-only-continuation-result-v2",
      "status":"AUDIT_ONLY_PASS_ON_PREVIOUS_COMPILED_CHECKED_OBJECT" if passed else "AUDIT_ONLY_FAIL",
      "started":started,"finished":utc(),"stage":stage,"pid":child.pid if child else None,
      "pgid":child.pid if child else None,"child_start_snapshot":child_snapshot,
      "child_start_snapshot_pin":child_snapshot_pin,"cleanup_record":cleanup_record,
      "resource_limits":p["resource_limits"],"allocation_independent_review":review,
      "liveness_qualification":"No unconditional process-duration or cleanup bound is claimed after host destruction or uncatchable termination.",
      "exit_code":code,"timed_out":timed_out,"error":error,"post_exit_limit_reason":limit,
      "active_seconds":active,"cleanup_seconds":cleanup,
      "family_active_seconds_decimal":str(family),
      "family_cleanup_seconds_decimal":str(prior_cleanup+Decimal(str(cleanup))),
      "historical_results":p["historical_results"],"historical_failed_attempts_retained":2,
      "same_object_source_audit_unchanged":unchanged,"exact_after":after,
      "axiom_query_output":queries,"all_axiom_queries_present":all(queries.values()),
      "sorryAx_present":"sorryAx" in text,
      "axioms":axiom_records,"axiom_error":axiom_error,
      "standard_three_whitelist_passed":axioms_ok,
      "stdout":pin(out) if out.exists() else None,"stderr":pin(err) if err.exists() else None,
      "native_processes_created":1 if child else 0,
      "source_compilation":0,"default_checker_execution":0,"accepted_provider_execution":0,
      "source_audit_changes":0,"registry_mutation":False,"admission_decision_owner":365}
    write(root/"RESULT.json",result)
    print(json.dumps({"status":result["status"],"result":pin(root/"RESULT.json"),
                     "active_seconds":active,"family_active_seconds_decimal":str(family)},indent=2))
    return 0 if passed else 1
if __name__=="__main__":
    raise SystemExit(main())
