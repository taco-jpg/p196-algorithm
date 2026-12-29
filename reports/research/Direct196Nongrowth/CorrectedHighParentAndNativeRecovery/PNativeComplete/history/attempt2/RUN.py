#!/usr/bin/env python3
import hashlib, json, os, signal, subprocess, sys, time
from pathlib import Path
from datetime import datetime, timezone

if len(sys.argv) != 3 or sys.argv[2] not in ("prepare", "run"):
    raise SystemExit("usage: RUN.py TARGET_DIRECTORY prepare|run")
ROOT = Path(sys.argv[1]).resolve()
MODE = sys.argv[2]
def utc():
    return datetime.now(timezone.utc).isoformat()
def pin(p):
    p=Path(p); size=p.stat().st_size
    sha=hashlib.sha256(); git=hashlib.sha1(b"blob "+str(size).encode()+b"\0")
    total=0
    with p.open("rb") as f:
        while True:
            chunk=f.read(1024*1024)
            if not chunk: break
            total+=len(chunk); sha.update(chunk); git.update(chunk)
    if total!=size or p.stat().st_size!=size: raise RuntimeError("File changed during hash: "+str(p))
    return {"path":str(p),"bytes":size,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
def write(p,v,exclusive=False):
    with Path(p).open("x" if exclusive else "w",encoding="utf-8",newline="\n") as f:
        f.write(json.dumps(v,indent=2,ensure_ascii=False)+"\n"); f.flush(); os.fsync(f.fileno())
def verify(p,sha):
    v=pin(p)
    if v["sha256"]!=sha: raise RuntimeError("SHA256 mismatch: "+str(p))
    return v
def prepare():
    d=json.loads((ROOT/"INPUT.json").read_text())
    m=json.loads((ROOT/"MATERIALIZATION.json").read_text())
    if d["root"]!=str(ROOT) or m["root"]!=str(ROOT): raise RuntimeError("Root mismatch")
    if (ROOT/"PLAN.json").exists() or (ROOT/"RESULT.json").exists(): raise RuntimeError("Existing plan/result")
    selected={}
    for k in ("source","audit"):
        selected[k]=verify(m[k]["path"],d[k+"Pin"]["sha256"])
        if selected[k]["git_blob"]!=d[k+"Pin"]["git_blob"]: raise RuntimeError("Git mismatch: "+k)
        if Path(selected[k]["path"]).read_text()!=d[k]: raise RuntimeError("Literal mismatch: "+k)
    dep={"source":verify(m["dependency_source"]["path"],d["dependency"]["sourceSHA256"]),
         "object":verify(m["dependency_object"]["path"],d["dependency"]["objectSHA256"]),
         "accepted_key":d["dependency"]["acceptedKey"]}
    runtime={"compiler":verify(d["compiler"],d["compilerSHA256"]),
             "checker":verify(d["checker"],d["checkerSHA256"]),"sysroot":d["sysroot"]}
    module=d["module"]; rel=Path(*module.split("."))
    source_rel=str(rel.with_suffix(".lean"))
    if ROOT/"sources"/source_rel != Path(selected["source"]["path"]): raise RuntimeError("Module path mismatch")
    outputs={"olean":str(ROOT/"objects"/rel.with_suffix(".olean")),
             "ilean":str(ROOT/"objects"/rel.with_suffix(".ilean"))}
    if any(Path(x).exists() for x in outputs.values()): raise RuntimeError("Existing target objects; reconcile first")
    Path(outputs["olean"]).parent.mkdir(parents=True,exist_ok=True)
    (ROOT/"logs").mkdir(exist_ok=True)
    flags=["-j1","-DautoImplicit=false","-DwarningAsError=true","-DElab.async=false"]
    stages=[
      {"name":"compile","cwd":str(ROOT/"sources"),"argv":[d["compiler"],*flags,"-o",outputs["olean"],"-i",outputs["ilean"],source_rel]},
      {"name":"same_object_default_kernel_replay","cwd":str(ROOT/"sources"),"argv":[d["checker"],module]},
      {"name":"imported_full_audit","cwd":str(ROOT/"audit"),"argv":[d["compiler"],*flags,"ImportedAudit.lean"]}]
    closure=d.get("closure",{}).get("rows",[])
    for row in closure:
        verify(row["source"]["path"],row["source"]["sha256"])
        verify(row["object"]["path"],row["object"]["sha256"])
    p={"accepted_closure":closure,"schema":"root370-existing-object-native-plan-v1","created":utc(),"holder":370,"operator":387,
       "claim":d["claim"],"module":module,"input":pin(ROOT/"INPUT.json"),"materialization":pin(ROOT/"MATERIALIZATION.json"),
       "runner":pin(__file__),"selected":selected,"accepted_dependency":dep,"runtime":runtime,
       "environment":{"LEAN_SYSROOT":d["sysroot"],"LEAN_PATH":str(ROOT/"objects")},
       "stages":stages,"outputs":outputs,"bounds":d["bounds"],"cleanup_max_seconds_per_timeout":5,
       "endpoints":d["endpoints"],"prior_native_calls":d["prior_native_calls"],
       "accepted_provider_execution":0,"A172_execution":0,"source_changes":0,"audit_changes":0,
       "stop_on_first_failure":True,"same_object_required":True}
    write(ROOT/"PLAN.json",p,True)
    print(json.dumps({"status":"PREPARED","plan":pin(ROOT/"PLAN.json"),"runner":pin(__file__),"stages":stages},indent=2))
def post_exit_limit_reason(stage_index,active,cap,cumulative,bounds):
    if stage_index==1 and active>bounds["replay_seconds"]: return "REPLAY_LIMIT"
    if cumulative>bounds["cumulative_active_seconds"]: return "CUMULATIVE_LIMIT"
    if active>cap: return "STAGE_LIMIT"
    return None
def cleanup_child_group(proc):
    started=time.monotonic()
    issues=[]
    try: os.killpg(proc.pid,signal.SIGTERM)
    except ProcessLookupError: pass
    except Exception as exc: issues.append("TERM:"+repr(exc))
    try: proc.wait(timeout=0.5)
    except subprocess.TimeoutExpired: pass
    except Exception as exc: issues.append("TERM_WAIT:"+repr(exc))
    try: os.killpg(proc.pid,signal.SIGKILL)
    except ProcessLookupError: pass
    except Exception as exc: issues.append("KILL:"+repr(exc))
    code=None
    try: code=proc.wait(timeout=max(0.001,5-(time.monotonic()-started)))
    except Exception as exc: issues.append("FINAL_WAIT:"+repr(exc))
    return code,time.monotonic()-started,issues

def run():
    p=json.loads((ROOT/"PLAN.json").read_text())
    if (ROOT/"RESULT.json").exists(): raise RuntimeError("Existing result; no implicit replay")
    refs=[p["input"],p["materialization"],p["runner"],*p["selected"].values(),
          p["accepted_dependency"]["source"],p["accepted_dependency"]["object"],
          p["runtime"]["compiler"],p["runtime"]["checker"]]
    for row in p.get("accepted_closure",[]):
        refs.extend([row["source"],row["object"]])
    for v in refs: verify(v["path"],v["sha256"])
    write(ROOT/"NATIVE_ATTEMPT_STARTED.json",{"started":utc(),"plan":pin(ROOT/"PLAN.json"),"pid":os.getpid(),"operator":387},True)
    env=os.environ.copy(); env.update(p["environment"])
    total=0.0; cleanup_total=0.0; stages=[]; same_object=None
    result={"schema":"root370-existing-object-native-result-v1","status":"RUNNING","started":utc(),
       "holder":370,"operator":387,"claim":p["claim"],"module":p["module"],"plan":pin(ROOT/"PLAN.json"),
       "input":p["input"],"runner":p["runner"],"selected":p["selected"],"accepted_dependency":p["accepted_dependency"],
       "runtime":p["runtime"],"environment":p["environment"],"stages":stages,
       "source_changes":0,"audit_changes":0,"accepted_provider_execution":0,"A172_execution":0}
    write(ROOT/"RESULT.json",result)
    for i,s in enumerate(p["stages"]):
        remain=p["bounds"]["cumulative_active_seconds"]-total
        if remain<=0: result["status"]="FAILED_CUMULATIVE_BUDGET_EXHAUSTED"; break
        cap=min(remain,p["bounds"]["replay_seconds"]) if i==1 else remain
        out=ROOT/"logs"/(str(i+1)+"-"+s["name"]+".stdout")
        err=ROOT/"logs"/(str(i+1)+"-"+s["name"]+".stderr")
        event={"index":i+1,**s,"start":utc(),"allowed_active_seconds":cap}
        code=None; error=None; timed_out=False; cleanup=0.0; active=0.0
        proc=None; cleanup_issues=[]
        begin=time.monotonic()
        try:
            if i:
                for v in same_object.values(): verify(v["path"],v["sha256"])
            begin=time.monotonic()
            with out.open("wb") as so,err.open("wb") as se:
                proc=subprocess.Popen(s["argv"],cwd=s["cwd"],env=env,stdout=so,stderr=se,start_new_session=True)
                event["pid"]=proc.pid
                event["pgid"]=os.getpgid(proc.pid)
                event["monotonic_start"]=begin
                write(ROOT/("CHILD_"+str(i+1)+"_STARTED.json"),
                      {"stage":event,"plan":pin(ROOT/"PLAN.json"),
                       "claim":p["claim"],"before_wait":True},True)
                try:
                    code=proc.wait(timeout=max(0.001,cap-(time.monotonic()-begin)))
                    active=time.monotonic()-begin
                except subprocess.TimeoutExpired:
                    active=time.monotonic()-begin; timed_out=True
                    code,cleanup,cleanup_issues=cleanup_child_group(proc)
        except BaseException as exc:
            error=repr(exc)
            active=time.monotonic()-begin
            if proc is not None:
                code,cleanup,cleanup_issues=cleanup_child_group(proc)
        if cleanup_issues:
            error=(error or "")+" CLEANUP:"+repr(cleanup_issues)
        event["cleanup_issues"]=cleanup_issues
        event["cleanup_qualification"]="Managed cleanup only; no unconditional bound after host destruction or unobserved process termination."
        total+=active; cleanup_total+=cleanup
        limit_reason=post_exit_limit_reason(i,active,cap,total,p["bounds"])
        passed=code==0 and not timed_out and error is None and limit_reason is None
        if passed:
            try:
                current={k:pin(v) for k,v in p["outputs"].items()}
                if i==0: same_object=current; event["produced_objects"]=current
                else:
                    event["same_object_before"]=same_object; event["same_object_after"]=current
                    passed=all(current[k]["sha256"]==same_object[k]["sha256"] for k in current)
                    event["same_object_unchanged"]=passed
                if i==2:
                    logs=out.read_text(errors="replace")+"\n"+err.read_text(errors="replace")
                    lines={n:[line for line in logs.splitlines() if n in line] for n in p["endpoints"]}
                    event["axiom_query_output"]=lines
                    event["all_axiom_queries_present"]=all(lines.values())
                    event["sorryAx_present"]="sorryAx" in logs
                    passed=passed and all(lines.values()) and "sorryAx" not in logs
            except Exception as exc: error=repr(exc); passed=False
        event.update({"end":utc(),"exit_code":code,"timed_out":timed_out,"error":error,
          "active_seconds":active,"cleanup_seconds":cleanup,"post_exit_limit_reason":limit_reason,
          "cumulative_active_seconds":total,"cumulative_cleanup_seconds":cleanup_total,
          "stdout":pin(out) if out.exists() else None,"stderr":pin(err) if err.exists() else None,
          "status":"PASS" if passed else "FAIL"})
        stages.append(event)
        result.update({"active_seconds":total,"cleanup_seconds":cleanup_total,
          "remaining_active_seconds":max(0.0,p["bounds"]["cumulative_active_seconds"]-total),
          "native_processes_created":sum("pid" in x for x in stages),
          "status":"RUNNING" if passed else "FAILED_"+(limit_reason or s["name"].upper())})
        write(ROOT/"RESULT.json",result)
        print(json.dumps({"stage":s["name"],"status":event["status"],"exit_code":code,
          "active_seconds":active,"cumulative_active_seconds":total,
          "stdout":event["stdout"],"stderr":event["stderr"]}),flush=True)
        if not passed: break
    if len(stages)==3 and all(s["status"]=="PASS" for s in stages): result["status"]="THREEPASS_EXACT_SELECTED_TARGET"
    result["finished"]=utc()
    result["outputs"]={k:pin(v) for k,v in p["outputs"].items() if Path(v).exists()}
    result["selected_source_after"]=pin(p["selected"]["source"]["path"])
    result["selected_audit_after"]=pin(p["selected"]["audit"]["path"])
    result["accepted_dependency_object_after"]=pin(p["accepted_dependency"]["object"]["path"])
    result["selected_and_dependency_unchanged"]=(
      result["selected_source_after"]["sha256"]==p["selected"]["source"]["sha256"] and
      result["selected_audit_after"]["sha256"]==p["selected"]["audit"]["sha256"] and
      result["accepted_dependency_object_after"]["sha256"]==p["accepted_dependency"]["object"]["sha256"])
    if not result["selected_and_dependency_unchanged"]: result["status"]="FAILED_CUSTODY_CHANGED"
    result["accepted_closure_after"]=[{"module":row["module"],"source":verify(row["source"]["path"],row["source"]["sha256"]),"object":verify(row["object"]["path"],row["object"]["sha256"])} for row in p.get("accepted_closure",[])]; result["admission_decision_owner"]=365; result["automatic_registry_mutation"]=False
    write(ROOT/"RESULT.json",result)
    print(json.dumps({"status":result["status"],"result":pin(ROOT/"RESULT.json"),
       "active_seconds":total,"cleanup_seconds":cleanup_total,"outputs":result["outputs"]},indent=2),flush=True)
    return 0 if result["status"]=="THREEPASS_EXACT_SELECTED_TARGET" else 1
if MODE=="prepare": prepare()
else: raise SystemExit(run())
