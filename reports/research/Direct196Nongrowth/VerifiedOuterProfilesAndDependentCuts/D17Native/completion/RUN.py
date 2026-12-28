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
    p=Path(p); expected=p.stat().st_size
    sh=hashlib.sha256(); gh=hashlib.sha1()
    gh.update(b"blob "+str(expected).encode()+b"\0")
    count=0
    with p.open("rb") as f:
        while True:
            block=f.read(1024*1024)
            if not block: break
            count+=len(block); sh.update(block); gh.update(block)
    if count!=expected: raise RuntimeError("File changed during hash: "+str(p))
    return {"path":str(p),"bytes":count,"sha256":sh.hexdigest(),"git_blob":gh.hexdigest()}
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
    additional=[]
    for item in m.get("additional_dependencies",[]):
        additional.append({"module":item["module"],"source":verify(item["source"]["path"],item["source"]["sha256"]),"object":verify(item["object"]["path"],item["object"]["sha256"]),"authority":item["authority"]})
    runtime={"compiler":verify(d["compiler"],d["compilerSHA256"]),
             "checker":verify(d["checker"],d["checkerSHA256"]),"sysroot":d["sysroot"]}
    module=d["module"]; rel=Path(*module.split("."))
    source_rel=str(rel.with_suffix(".lean"))
    if ROOT/"sources"/source_rel != Path(selected["source"]["path"]): raise RuntimeError("Module path mismatch")
    outputs={"olean":str(ROOT/"objects"/rel.with_suffix(".olean")),
             "ilean":str(ROOT/"objects"/rel.with_suffix(".ilean"))}
    existing_target_objects={}
    for k,path in outputs.items():
        expected=d["existing_target_objects"][k]
        got=verify(path,expected["sha256"])
        if got["git_blob"]!=expected["git_blob"]: raise RuntimeError("Existing target Git mismatch")
        existing_target_objects[k]=got
    Path(outputs["olean"]).parent.mkdir(parents=True,exist_ok=True)
    (ROOT/"logs").mkdir(exist_ok=True)
    flags=["-j1","-DautoImplicit=false","-DwarningAsError=true","-DElab.async=false"]
    stages=[
      {"name":"compile","cwd":str(ROOT/"sources"),"argv":[d["compiler"],*flags,"-o",outputs["olean"],"-i",outputs["ilean"],source_rel]},
      {"name":"same_object_default_kernel_replay","cwd":str(ROOT/"sources"),"argv":[d["checker"],module]},
      {"name":"imported_full_audit","cwd":str(ROOT/"audit"),"argv":[d["compiler"],*flags,"ImportedAudit.lean"]}]
    stages=stages[1:]
    p={"schema":"verification387-existing-object-completion-plan-v1","existing_target_objects":existing_target_objects,"compiled_receipt":d["compiled_receipt"],"created":utc(),"holder":370,"operator":387,
       "claim":d["claim"],"module":module,"input":pin(ROOT/"INPUT.json"),"materialization":pin(ROOT/"MATERIALIZATION.json"),
       "runner":pin(__file__),"selected":selected,"accepted_dependency":dep,"accepted_additional_dependencies":additional,"runtime":runtime,
       "environment":{"LEAN_SYSROOT":d["sysroot"],"LEAN_PATH":str(ROOT/"objects")},
       "stages":stages,"outputs":outputs,"bounds":d["bounds"],"cleanup_max_seconds_per_timeout":5,
       "endpoints":d["endpoints"],"prior_native_calls":d["prior_native_calls"],
       "prior_native_charges":d.get("prior_native_charges"),"source_revision":d.get("source_revision"),
       "accepted_provider_execution":0,"A172_execution":0,"source_changes":0,"audit_changes":0,
       "stop_on_first_failure":True,"same_object_required":True}
    write(ROOT/"PLAN.json",p,True)
    print(json.dumps({"status":"PREPARED","plan":pin(ROOT/"PLAN.json"),"runner":pin(__file__),"stages":stages},indent=2))
def run():
    p=json.loads((ROOT/"PLAN.json").read_text())
    if (ROOT/"RESULT.json").exists(): raise RuntimeError("Existing result; no implicit replay")
    refs=[p["input"],p["materialization"],p["runner"],*p["selected"].values(),
          p["accepted_dependency"]["source"],p["accepted_dependency"]["object"],
          p["runtime"]["compiler"],p["runtime"]["checker"],*[ref for dep in p.get("accepted_additional_dependencies",[]) for ref in (dep["source"],dep["object"])]]
    refs.extend(p["existing_target_objects"].values())
    for v in refs: verify(v["path"],v["sha256"])
    write(ROOT/"NATIVE_ATTEMPT_STARTED.json",{"started":utc(),"plan":pin(ROOT/"PLAN.json"),"pid":os.getpid(),"operator":387},True)
    env=os.environ.copy(); env.update(p["environment"])
    total=float(p["prior_native_charges"]["active_seconds"]); cleanup_total=float(p["prior_native_charges"]["cleanup_seconds"]); stages=[]
    same_object={k:verify(v["path"],v["sha256"]) for k,v in p["existing_target_objects"].items()}
    result={"schema":"verification387-direct-native-result-v1","status":"RUNNING","started":utc(),
       "holder":370,"operator":387,"claim":p["claim"],"module":p["module"],"plan":pin(ROOT/"PLAN.json"),
       "input":p["input"],"runner":p["runner"],"selected":p["selected"],"accepted_dependency":p["accepted_dependency"],"accepted_additional_dependencies":p.get("accepted_additional_dependencies",[]),
       "runtime":p["runtime"],"environment":p["environment"],"stages":stages,
       "source_changes":0,"audit_changes":0,"accepted_provider_execution":0,"A172_execution":0,
       "prior_native_charges":p.get("prior_native_charges"),"source_revision":p.get("source_revision")}
    write(ROOT/"RESULT.json",result)
    for i,s in enumerate(p["stages"]):
        remain=p["bounds"]["cumulative_active_seconds"]-total
        if remain<=0: result["status"]="FAILED_CUMULATIVE_BUDGET_EXHAUSTED"; break
        cap=min(remain,p["bounds"]["replay_seconds"]) if s["name"]=="same_object_default_kernel_replay" else remain
        out=ROOT/"logs"/(str(i+1)+"-"+s["name"]+".stdout")
        err=ROOT/"logs"/(str(i+1)+"-"+s["name"]+".stderr")
        event={"index":i+1,**s,"start":utc(),"allowed_active_seconds":cap}
        code=None; error=None; timed_out=False; cleanup=0.0; active=0.0
        try:
            for v in same_object.values(): verify(v["path"],v["sha256"])
            begin=time.monotonic()
            with out.open("wb") as so,err.open("wb") as se:
                proc=subprocess.Popen(s["argv"],cwd=s["cwd"],env=env,stdout=so,stderr=se,start_new_session=True)
                event["pid"]=proc.pid
                memory={"samples":0,"peak_rss_kib":0,"peak_vm_hwm_kib":0,"interval_seconds":0.05,"scope":"own direct child PID only"}
                last_live=0.0
                trace=ROOT/"logs"/(str(i+1)+"-"+s["name"]+".memory.jsonl")
                with trace.open("w",encoding="utf-8") as memlog:
                    while proc.poll() is None:
                        elapsed=time.monotonic()-begin
                        try:
                            status=Path("/proc/"+str(proc.pid)+"/status").read_text()
                            values={}
                            for line in status.splitlines():
                                if line.startswith(("VmRSS:","VmHWM:","VmSize:")):
                                    values[line.split(":")[0]]=int(line.split()[1])
                            memory["samples"]+=1
                            memory["peak_rss_kib"]=max(memory["peak_rss_kib"],values.get("VmRSS",0))
                            memory["peak_vm_hwm_kib"]=max(memory["peak_vm_hwm_kib"],values.get("VmHWM",0))
                            memlog.write(json.dumps({"elapsed_seconds":elapsed,**values})+"\n"); memlog.flush()
                            if elapsed-last_live>=0.5:
                                write(ROOT/"LIVE_RESOURCE.json",{"stage":s["name"],"pid":proc.pid,"elapsed_seconds":elapsed,**memory})
                                last_live=elapsed
                        except OSError:
                            pass
                        remaining=cap-(time.monotonic()-begin)
                        if remaining<=0:
                            timed_out=True
                            break
                        try: code=proc.wait(timeout=min(0.05,remaining))
                        except subprocess.TimeoutExpired: pass
                active=time.monotonic()-begin
                if timed_out and proc.poll() is None:
                    clean=time.monotonic()
                    try: os.killpg(proc.pid,signal.SIGTERM)
                    except ProcessLookupError: pass
                    try: code=proc.wait(timeout=0.5)
                    except subprocess.TimeoutExpired:
                        try: os.killpg(proc.pid,signal.SIGKILL)
                        except ProcessLookupError: pass
                        code=proc.wait(timeout=4.5)
                    cleanup=time.monotonic()-clean
                else:
                    code=proc.wait()
                event["memory"]=memory
                event["memory_trace"]=pin(trace)
        except Exception as exc:
            error=repr(exc)
            if "begin" in locals() and "pid" in event: active=time.monotonic()-begin
        total+=active; cleanup_total+=cleanup
        passed=code==0 and not timed_out and error is None
        if passed:
            try:
                current={k:pin(v) for k,v in p["outputs"].items()}
                event["same_object_before"]=same_object; event["same_object_after"]=current
                passed=all(current[k]["sha256"]==same_object[k]["sha256"] for k in current)
                event["same_object_unchanged"]=passed
                if s["name"]=="imported_full_audit":
                    logs=out.read_text(errors="replace")+"\n"+err.read_text(errors="replace")
                    lines={n:[line for line in logs.splitlines() if n in line] for n in p["endpoints"]}
                    event["axiom_query_output"]=lines
                    event["all_axiom_queries_present"]=all(lines.values())
                    event["sorryAx_present"]="sorryAx" in logs
                    passed=passed and all(lines.values()) and "sorryAx" not in logs
            except Exception as exc: error=repr(exc); passed=False
        event.update({"end":utc(),"exit_code":code,"timed_out":timed_out,"error":error,
          "active_seconds":active,"cleanup_seconds":cleanup,
          "cumulative_active_seconds":total,"cumulative_cleanup_seconds":cleanup_total,
          "stdout":pin(out) if out.exists() else None,"stderr":pin(err) if err.exists() else None,
          "status":"PASS" if passed else "FAIL"})
        stages.append(event)
        result.update({"active_seconds":total,"cleanup_seconds":cleanup_total,
          "remaining_active_seconds":max(0.0,p["bounds"]["cumulative_active_seconds"]-total),
          "native_processes_created":sum("pid" in x for x in stages),
          "status":"RUNNING" if passed else "FAILED_"+s["name"].upper()})
        write(ROOT/"RESULT.json",result)
        print(json.dumps({"stage":s["name"],"status":event["status"],"exit_code":code,
          "active_seconds":active,"cumulative_active_seconds":total,
          "stdout":event["stdout"],"stderr":event["stderr"]}),flush=True)
        if not passed: break
    if len(stages)==2 and all(s["status"]=="PASS" for s in stages): result["status"]="THREEPASS_EXACT_SELECTED_TARGET"
    result["compiled_receipt"]=p["compiled_receipt"]
    result["compile_processes_this_attempt"]=0
    result["existing_target_objects"]=p["existing_target_objects"]
    result["finished"]=utc()
    result["outputs"]={k:pin(v) for k,v in p["outputs"].items() if Path(v).exists()}
    result["selected_source_after"]=pin(p["selected"]["source"]["path"])
    result["selected_audit_after"]=pin(p["selected"]["audit"]["path"])
    result["accepted_dependency_object_after"]=pin(p["accepted_dependency"]["object"]["path"])
    result["selected_and_dependency_unchanged"]=(
      result["selected_source_after"]["sha256"]==p["selected"]["source"]["sha256"] and
      result["selected_audit_after"]["sha256"]==p["selected"]["audit"]["sha256"] and
      result["accepted_dependency_object_after"]["sha256"]==p["accepted_dependency"]["object"]["sha256"])
    result["additional_dependency_objects_after"]=[pin(d["object"]["path"]) for d in p.get("accepted_additional_dependencies",[])]
    result["additional_dependencies_unchanged"]=all(after["sha256"]==before["object"]["sha256"] for after,before in zip(result["additional_dependency_objects_after"],p.get("accepted_additional_dependencies",[])))
    if not result["selected_and_dependency_unchanged"] or not result["additional_dependencies_unchanged"]: result["status"]="FAILED_CUSTODY_CHANGED"
    result["admission_decision_owner"]=365; result["automatic_registry_mutation"]=False
    write(ROOT/"RESULT.json",result)
    print(json.dumps({"status":result["status"],"result":pin(ROOT/"RESULT.json"),
       "active_seconds":total,"cleanup_seconds":cleanup_total,"outputs":result["outputs"]},indent=2),flush=True)
    return 0 if result["status"]=="THREEPASS_EXACT_SELECTED_TARGET" else 1
if MODE=="prepare": prepare()
else: raise SystemExit(run())
