#!/usr/bin/env python3
"""Disabled MHigh audit-only continuation. No launch without a separate explicit allocation."""
import argparse, hashlib, json, os, signal, subprocess, sys, time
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
    with Path(path).open("x",encoding="utf-8",newline="\n") as f:
        f.write(json.dumps(value,indent=2,ensure_ascii=False)+"\n")
        f.flush(); os.fsync(f.fileno())
def require(ok,message):
    if not ok: raise RuntimeError(message)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("directory")
    ap.add_argument("--allocation",required=True)
    args=ap.parse_args()
    root=Path(args.directory).resolve()
    plan_path=root/"PLAN.json"
    p=json.loads(plan_path.read_text())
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
    claim=a.get("claim",{})
    now_ms=int(time.time()*1000)
    require(claim.get("taskId")==p["family_task_id"] and claim.get("agentNumber")==370,
            "Wrong native family claim")
    require(isinstance(claim.get("fence"),int) and claim["fence"]>=1,"Missing genuine fence")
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
    logs=root/"logs"; logs.mkdir(exist_ok=True)
    out=logs/"1-imported_full_audit.stdout"; err=logs/"1-imported_full_audit.stderr"
    started={"started":utc(),"holder":370,"operator":387,"claim":claim,
             "plan":plan_pin,"controller":controller_pin,"allocation":allocation_pin,
             "prior_active_seconds_decimal":str(prior),"prior_cleanup_seconds_decimal":str(prior_cleanup),
             "stage_cap_seconds":cap,"accepted_provider_execution":0,"source_compilation":0,"default_checker_execution":0}
    write(root/"NATIVE_ATTEMPT_STARTED.json",started)
    env=os.environ.copy(); env.update(p["environment"])
    code=None; timed_out=False; error=None; cleanup=0.0; active=0.0; child=None
    begin=time.monotonic()
    try:
        with out.open("xb") as so,err.open("xb") as se:
            child=subprocess.Popen(stage["argv"],cwd=stage["cwd"],env=env,stdout=so,stderr=se,start_new_session=True)
            try:
                code=child.wait(timeout=cap); active=time.monotonic()-begin
            except subprocess.TimeoutExpired:
                active=time.monotonic()-begin; timed_out=True; clean=time.monotonic()
                try: os.killpg(child.pid,signal.SIGTERM)
                except ProcessLookupError: pass
                try: code=child.wait(timeout=0.5)
                except subprocess.TimeoutExpired:
                    try: os.killpg(child.pid,signal.SIGKILL)
                    except ProcessLookupError: pass
                    code=child.wait(timeout=4.5)
                cleanup=time.monotonic()-clean
    except Exception as exc:
        error=repr(exc)
        if child is not None: active=time.monotonic()-begin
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
    axioms_ok=all(queries.values()) and "sorryAx" not in text
    passed=code==0 and not timed_out and error is None and limit is None and unchanged and axioms_ok
    result={"schema":"p196-387-MHigh-audit-only-continuation-result-v1",
      "status":"AUDIT_ONLY_PASS_ON_PREVIOUS_COMPILED_CHECKED_OBJECT" if passed else "AUDIT_ONLY_FAIL",
      "started":started,"finished":utc(),"stage":stage,"pid":child.pid if child else None,
      "exit_code":code,"timed_out":timed_out,"error":error,"post_exit_limit_reason":limit,
      "active_seconds":active,"cleanup_seconds":cleanup,
      "family_active_seconds_decimal":str(family),
      "family_cleanup_seconds_decimal":str(prior_cleanup+Decimal(str(cleanup))),
      "historical_results":p["historical_results"],"historical_failed_attempts_retained":2,
      "same_object_source_audit_unchanged":unchanged,"exact_after":after,
      "axiom_query_output":queries,"all_axiom_queries_present":all(queries.values()),
      "sorryAx_present":"sorryAx" in text,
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
