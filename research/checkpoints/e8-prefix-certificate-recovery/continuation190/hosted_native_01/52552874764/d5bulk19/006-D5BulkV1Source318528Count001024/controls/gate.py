#!/usr/bin/env python3
"""Compile, replay the same object, and audit imported endpoints for new E8 sources."""
from pathlib import Path
import argparse,hashlib,json,os,re,resource,signal,subprocess,time

ROOT=Path(os.environ["P196_ROOT"])
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    temp=path.with_suffix(path.suffix+".tmp")
    temp.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    temp.replace(path)
def before_exec():
    os.setsid()
    os.sched_setaffinity(0,{sorted(os.sched_getaffinity(0))[args.cpu_index]})
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
def run_stage(folder,name,args,cwd,env):
    log=folder/(name+".log")
    record={"stage":name,"argv":args,"cwd":str(cwd),"status":"STARTED",
            "limits":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1260}}
    save(folder/(name+".json"),record)
    start=time.monotonic()
    usage0=resource.getrusage(resource.RUSAGE_CHILDREN)
    with log.open("xb") as out:
        proc=subprocess.Popen(args,cwd=cwd,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=before_exec)
        try:
            record["pid"]=proc.pid
            try:
                record["proc_start_ticks"]=int(Path("/proc/"+str(proc.pid)+"/stat").read_text().rsplit(")",1)[1].split()[19])
            except FileNotFoundError:
                record["proc_start_ticks"]=None
            save(folder/(name+".json"),record)
            while True:
                elapsed=time.monotonic()-start
                if elapsed>=1260: raise subprocess.TimeoutExpired(args,1260)
                try:
                    code=proc.wait(timeout=min(10,1260-elapsed))
                    timed=False
                    break
                except subprocess.TimeoutExpired:
                    heartbeat={"pid":proc.pid,"elapsed_seconds":time.monotonic()-start,"terminal":False}
                    try:
                        status=Path("/proc/"+str(proc.pid)+"/status").read_text()
                        heartbeat["memory_status"]=[line for line in status.splitlines() if line.startswith(("VmRSS:","VmHWM:","VmSize:"))]
                    except (FileNotFoundError,ProcessLookupError): pass
                    save(folder/(name+".heartbeat.json"),heartbeat)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid,signal.SIGKILL)
            code=proc.wait()
            timed=True
        except BaseException:
            try: os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError: pass
            proc.wait()
            raise
    usage1=resource.getrusage(resource.RUSAGE_CHILDREN)
    record.update(status="PASS" if code==0 and not timed else "FAILED",exit_code=code,wall_timeout=timed,
                  seconds=time.monotonic()-start,cpu_user_seconds=usage1.ru_utime-usage0.ru_utime,
                  cpu_system_seconds=usage1.ru_stime-usage0.ru_stime,
                  maxrss_kib=usage1.ru_maxrss,log_sha256=sha(log),log_bytes=log.stat().st_size)
    save(folder/(name+".json"),record)
    print(json.dumps({"stage":name,"module":folder.parent.name,**{k:record[k] for k in ["status","exit_code","seconds"]}}),flush=True)
    return record,log
parser=argparse.ArgumentParser()
parser.add_argument("--plan",default=str(ROOT/"FIVE_PLAN.json"))
parser.add_argument("--start",type=int,default=0)
parser.add_argument("--attempt",default="v01")
parser.add_argument("--resume-build-from")
parser.add_argument("--cpu-index",type=int,default=0)
parser.add_argument("--count",type=int,default=1)
args=parser.parse_args()
plan_path=Path(args.plan)
plan=json.loads(plan_path.read_text())
restored=json.loads((ROOT/"RESTORE_RECEIPT.json").read_text())
assert restored["status"]=="EXACT_ACCEPTED_SOURCE_OBJECT_PAIRS_RESTORED_NO_OLD_PROOF_REPEAT"
assert restored["module_count"]==plan["accepted_module_count"] and len(restored["files"])==2*plan["accepted_module_count"]
for f in restored["files"]:
    assert sha(f["local"])==f["sha256"]
lean=Path(plan["runtime"]["lean"])
checker=Path(plan["runtime"]["checker"])
assert sha(lean)==plan["runtime"]["lean_sha256"] and sha(checker)==plan["runtime"]["checker_sha256"]
objects=ROOT/"objects"
objects.mkdir(exist_ok=True)
env=os.environ.copy()
env["LEAN_PATH"]=str(objects)+":"+str(lean.parent.parent/"lib/lean")
env["LEAN_NUM_THREADS"]="1"
env["LEAN_ABORT_ON_PANIC"]="1"
env["PATH"]=str(lean.parent)+os.pathsep+env.get("PATH","")
for index,row in enumerate(plan["modules"][args.start:args.start+args.count],start=args.start):
    src=ROOT/"sources"/row["relative"]
    assert sha(src)==row["source_pin"]["sha256"] and src.stat().st_size==row["source_pin"]["bytes"]
    text=src.read_text()
    assert not re.search(r"\b(sorry|admit|native_decide)\b",text)
    assert not re.search(r"^\s*(axiom|opaque)\s",text,re.M)
    folder=ROOT/"evidence"/row["short"]/args.attempt
    folder.mkdir(parents=True,exist_ok=False)
    obj=objects/(row["module"].replace(".","/")+".olean")
    obj.parent.mkdir(parents=True,exist_ok=True)
    resume=bool(args.resume_build_from) and index==args.start
    assert resume or not obj.exists()
    result={"schema":"p196.root190.new-module-native.v1","module":row["module"],"source":row["source_pin"],
            "plan_sha256":sha(plan_path),"restoration_sha256":sha(ROOT/"RESTORE_RECEIPT.json"),
            "status":"STARTED","stages":[],"old_proof_repeat":0}
    save(folder/"RESULT.json",result)
    if resume:
        prior_path=Path(args.resume_build_from)
        prior=json.loads(prior_path.read_text())
        assert prior["module"]==row["module"] and prior["source"]==row["source_pin"]
        assert prior["stages"][0]["stage"]=="strict-build" and prior["stages"][0]["status"]=="PASS"
        assert sha(obj)==prior["object"]["sha256"]
        assert sha(prior_path.parent/"strict-build.log")==prior["stages"][0]["log_sha256"]
        result["stages"].append({**prior["stages"][0],"reused_exact_build_receipt":str(prior_path),"receipt_sha256":sha(prior_path),"new_compile":False})
    else:
        stage,log=run_stage(folder,"strict-build",[str(lean),"-j1","-s131072","-Dprofiler=true","-Dprofiler.threshold=100","-o",str(obj),row["relative"]],ROOT/"sources",env)
        result["stages"].append(stage)
        save(folder/"RESULT.json",result)
        if stage["status"]!="PASS":
            result["status"]="STRICT_BUILD_FAILED_NO_ACCEPTANCE";save(folder/"RESULT.json",result)
            print(log.read_text()[-20000:],flush=True)
            raise SystemExit(1)
    before=sha(obj)
    result["object"]={"path":str(obj),"sha256":before,"bytes":obj.stat().st_size}
    result["status"]="STRICT_PASS_REPLAY_PENDING"
    save(folder/"RESULT.json",result)
    stage,log=run_stage(folder,"official-same-object-replay",[str(checker),"-v",row["module"]],ROOT/"sources",env)
    result["stages"].append(stage)
    save(folder/"RESULT.json",result)
    assert sha(obj)==before
    if stage["status"]!="PASS":
        result["status"]="REPLAY_FAILED_NO_ACCEPTANCE";save(folder/"RESULT.json",result)
        print(log.read_text()[-20000:],flush=True)
        raise SystemExit(1)
    result["status"]="REPLAY_PASS_IMPORT_PENDING"
    save(folder/"RESULT.json",result)
    audit=folder/"ImportedAudit.lean"
    audit.write_text("import "+row["module"]+"\n"+"\n".join("#check "+e+"\n#print axioms "+e for e in row["endpoints"])+"\n")
    stage,log=run_stage(folder,"imported-endpoint-audit",[str(lean),"-j1","-s131072",str(audit)],ROOT/"sources",env)
    result["stages"].append(stage)
    save(folder/"RESULT.json",result)
    assert sha(obj)==before
    out=log.read_text()
    found={}
    for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out):
        found[match.group(1)]={x.strip() for x in match.group(2).split(",") if x.strip()}
    for match in re.finditer(r"'([^']+)' does not depend on any axioms",out):
        found[match.group(1)]=set()
    ax_ok=all(e in found and found[e]<={"propext","Classical.choice","Quot.sound"} for e in row["endpoints"])
    result["endpoint_axioms"]={k:sorted(v) for k,v in found.items()}
    result["object_unchanged_after_replay_and_import"]=sha(obj)==before
    result["status"]="PASS_STRICT_REPLAY_IMPORTED_AXIOMS" if stage["status"]=="PASS" and ax_ok else "AUDIT_FAILED_NO_ACCEPTANCE"
    save(folder/"RESULT.json",result)
    print(json.dumps({"module":row["module"],"status":result["status"],"object":result["object"],"endpoints":len(row["endpoints"])}),flush=True)
    if result["status"]!="PASS_STRICT_REPLAY_IMPORTED_AXIOMS":
        print(out[-20000:],flush=True);raise SystemExit(1)
