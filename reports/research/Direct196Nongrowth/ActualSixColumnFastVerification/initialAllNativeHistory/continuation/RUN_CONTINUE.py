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
    base=d["basePlan"]; result=d["baseResult"]
    if result["stages"][0]["name"]!="compile" or result["stages"][0]["status"]!="PASS": raise RuntimeError("No successful prior compile")
    if result["status"]!="FAILED_SAME_OBJECT_DEFAULT_KERNEL_REPLAY": raise RuntimeError("Unexpected continuation status")
    refs=[*base["selected"].values(),base["accepted_dependency"]["source"],base["accepted_dependency"]["object"],base["runtime"]["compiler"],base["runtime"]["checker"],*result["outputs"].values()]
    for ref in refs: verify(ref["path"],ref["sha256"])
    if base["selected"]["source"]["sha256"]!=result["selected_source_after"]["sha256"]: raise RuntimeError("Source changed")
    if base["selected"]["audit"]["sha256"]!=result["selected_audit_after"]["sha256"]: raise RuntimeError("Audit changed")
    p=dict(base)
    p.update({"schema":"verification387-same-object-continuation-plan-v1","created":utc(),"input":pin(ROOT/"INPUT.json"),"materialization":pin(ROOT/"MATERIALIZATION.json"),"runner":pin(__file__),
      "stages":base["stages"][1:],"bounds":{"cumulative_active_seconds":d["authority"]["remaining_active_seconds"],"replay_seconds":d["authority"]["extended_replay_ceiling"]},
      "precompiled_objects":result["outputs"],"reused_compile":{"result":d["baseResultPin"],"stage":result["stages"][0]},
      "budget_extension":d["authority"],"prior_native_charges":{"charged_active_seconds":d["authority"]["prior_active_seconds"],"charged_cleanup_seconds":d["authority"]["prior_cleanup_seconds"],"previous_result":d["baseResultPin"],"earlier":result["prior_native_charges"]},
      "prior_native_calls":4,"compile_executions_this_continuation":0})
    (ROOT/"logs").mkdir(exist_ok=True)
    write(ROOT/"PLAN.json",p,True)
    print(json.dumps({"status":"PREPARED_CONTINUATION","plan":pin(ROOT/"PLAN.json"),"runner":pin(__file__),"stages":p["stages"]},indent=2))
def run():
    p=json.loads((ROOT/"PLAN.json").read_text())
    if (ROOT/"RESULT.json").exists(): raise RuntimeError("Existing result; no implicit replay")
    refs=[p["input"],p["materialization"],p["runner"],*p["selected"].values(),
          p["accepted_dependency"]["source"],p["accepted_dependency"]["object"],
          p["runtime"]["compiler"],p["runtime"]["checker"],*p["precompiled_objects"].values()]
    for v in refs: verify(v["path"],v["sha256"])
    write(ROOT/"NATIVE_ATTEMPT_STARTED.json",{"started":utc(),"plan":pin(ROOT/"PLAN.json"),"pid":os.getpid(),"operator":387},True)
    env=os.environ.copy(); env.update(p["environment"])
    total=0.0; cleanup_total=0.0; stages=[]; same_object={k:pin(v) for k,v in p["outputs"].items()}
    result={"schema":"verification387-direct-native-result-v1","status":"RUNNING","started":utc(),
       "holder":370,"operator":387,"claim":p["claim"],"module":p["module"],"plan":pin(ROOT/"PLAN.json"),
       "input":p["input"],"runner":p["runner"],"selected":p["selected"],"accepted_dependency":p["accepted_dependency"],
       "runtime":p["runtime"],"environment":p["environment"],"stages":stages,
       "source_changes":0,"audit_changes":0,"accepted_provider_execution":0,"A172_execution":0,
       "prior_native_charges":p.get("prior_native_charges"),"source_revision":p.get("source_revision"),"reused_compile":p["reused_compile"],"budget_extension":p["budget_extension"],"compile_executions_this_continuation":0}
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
    if len(stages)==2 and all(s["status"]=="PASS" for s in stages): result["status"]="CONTINUATION_TWO_PASS_REUSES_COMPILE"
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
    result["admission_decision_owner"]=365; result["automatic_registry_mutation"]=False
    write(ROOT/"RESULT.json",result)
    print(json.dumps({"status":result["status"],"result":pin(ROOT/"RESULT.json"),
       "active_seconds":total,"cleanup_seconds":cleanup_total,"outputs":result["outputs"]},indent=2),flush=True)
    return 0 if result["status"]=="CONTINUATION_TWO_PASS_REUSES_COMPILE" else 1
if MODE=="prepare": prepare()
else: raise SystemExit(run())
