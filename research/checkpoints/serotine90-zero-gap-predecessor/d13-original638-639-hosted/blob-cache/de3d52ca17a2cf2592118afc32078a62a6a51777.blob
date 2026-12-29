#!/usr/bin/env python3
"""Compile new independent P196 modules and replay each exact object."""
from pathlib import Path
import datetime, hashlib, json, os, re, resource, subprocess, sys, time

ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent
PLAN=json.loads((ROOT/"PLAN.json").read_text())
CLOSURE=json.loads((ROOT/"CLOSURE.json").read_text())
STATE=ROOT/"STATE.json"
def sha(b): return hashlib.sha256(b).hexdigest()
def identity(p):
    b=p.read_bytes()
    return {"sha256":sha(b),"bytes":len(b)}
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
def save(v):
    temp=STATE.with_suffix(".partial")
    temp.write_text(json.dumps(v,indent=2)+"\n")
    temp.replace(STATE)
def verify(p,digest,size):
    x=identity(p)
    assert x["sha256"]==digest and (size is None or x["bytes"]==size), str(p)
    return x

assert not STATE.exists(), "An invocation already exists; inspect it, do not rerun."
assert not CLOSURE["missing_modules"]
compiler=Path(PLAN["compiler"]["path"]); checker=Path(PLAN["checker"]["path"])
for tag in ("compiler","checker"):
    p=PLAN[tag]
    verify(Path(p["path"]),p["sha256"],p["bytes"])
source_root=ROOT/"sources"; lib=ROOT/"lib"; lib.mkdir(exist_ok=True)
# Lean resolves a namespace against its first search root; use one merged lib.
# Accepted objects are immutable copies, never compiler outputs in this retry.
for module,e in CLOSURE["accepted"].items():
    existing=BASE/"payload"/e["object"]
    relative=Path(e["object"]).relative_to("lib")
    dest=lib/relative
    dest.parent.mkdir(parents=True,exist_ok=True)
    verify(existing,e["object_sha256"],e.get("object_bytes"))
    if dest.exists():
        verify(dest,e["object_sha256"],e.get("object_bytes"))
    else:
        try:
            os.link(existing,dest)
        except OSError as exc:
            import errno
            if exc.errno != errno.EXDEV:
                raise
            dest.symlink_to(existing)

for module,e in CLOSURE["accepted"].items():
    for kind in ("source","object"):
        verify(BASE/"payload"/e[kind],e[kind+"_sha256"],e.get(kind+"_bytes"))
for row in PLAN["records"]:
    src=source_root/(row["module"].replace(".","/")+".lean")
    audit=ROOT/"audits"/("Audit"+str(row["index"])+".lean")
    verify(src,row["source"]["sha256"],row["source"]["bytes"])
    verify(audit,row["audit"]["sha256"],row["audit"]["bytes"])
    assert not re.search(r"\b(sorry|admit|sorryAx|native_decide)\b",src.read_text())
    assert not (lib/(row["module"].replace(".","/")+".olean")).exists()

limits=PLAN["limits"]
selected_cpu=max(os.sched_getaffinity(0))
sysroot=compiler.parent.parent
env=os.environ.copy()
env.update({"LEAN_PATH":str(lib),
            "LEAN_SYSROOT":str(sysroot),"LEAN_NUM_THREADS":"1",
            "PATH":str(compiler.parent)+":"+env.get("PATH",""),
            "LD_LIBRARY_PATH":str(sysroot/"lib/lean")+":"+str(sysroot/"lib")+":"+env.get("LD_LIBRARY_PATH","")})
state={"schema":"p196.d13.independent-native-result.v2","status":"NATIVE_ENTERED",
       "started_at":now(),"plan":identity(ROOT/"PLAN.json"),
       "closure":identity(ROOT/"CLOSURE.json"),
       "compiler":identity(compiler),"checker":identity(checker),
       "accepted_dependencies":len(CLOSURE["accepted"]),"selected_cpu":selected_cpu,
       "records":[],"new_targets":len(PLAN["records"]),"new_endpoints":sum(len(r["endpoints"]) for r in PLAN["records"]),
       "accepted_modules_recompiled":0,"required9_native_calls":0}
save(state)
def bound():
    os.setsid()
    resource.setrlimit(resource.RLIMIT_AS,(limits["address_space_bytes"],limits["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU,(limits["cpu_seconds"],limits["cpu_seconds"]))
    resource.setrlimit(resource.RLIMIT_STACK,(limits["stack_bytes"],limits["stack_bytes"]))
    assert selected_cpu in os.sched_getaffinity(0)
    os.sched_setaffinity(0,{selected_cpu})
def run_stage(record,stage,cmd,obj):
    folder=ROOT/"results"/("%02d"%record["index"])
    folder.mkdir(parents=True,exist_ok=True)
    log=folder/(stage+".log")
    item={"stage":stage,"status":"ENTERED","entered_at":now(),
          "command":[str(x) for x in cmd],"cwd":str(source_root),
          "LEAN_PATH":env["LEAN_PATH"],"limits":limits,"selected_cpu":selected_cpu,
          "object_before":identity(obj) if obj.exists() else None}
    record["stages"].append(item);save(state)
    start=time.monotonic()
    prior_usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    with log.open("xb") as fp:
        process=subprocess.Popen([str(x) for x in cmd],cwd=source_root,env=env,
                                 stdout=fp,stderr=subprocess.STDOUT,preexec_fn=bound)
        item["pid"]=process.pid;save(state)
        try:
            code=process.wait(timeout=limits["wall_seconds"]);timed=False
        except subprocess.TimeoutExpired:
            import signal
            os.killpg(process.pid,signal.SIGKILL)
            code=process.wait();timed=True
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    item["resource_usage"]={"user_seconds":usage.ru_utime-prior_usage.ru_utime,"system_seconds":usage.ru_stime-prior_usage.ru_stime,"children_maxrss_kib_cumulative":usage.ru_maxrss}
    item.update({"status":"PASSED" if code==0 else "FAILED","exit_code":code,
                 "wall_timeout":timed,"seconds":time.monotonic()-start,
                 "log":identity(log),"log_path":str(log.relative_to(ROOT)),
                 "object_after":identity(obj) if obj.exists() else None})
    save(state)
    print(json.dumps({"index":record["index"],"module":record["module"],"stage":stage,
                      "exit":code,"seconds":item["seconds"]}),flush=True)
    if code!=0:
        state["status"]="NATIVE_FAILED";state["failed_index"]=record["index"]
        state["failed_stage"]=stage;save(state)
        print(log.read_text(errors="replace")[-14000:],flush=True)
        sys.exit(1)
    return log

for row in PLAN["records"]:
    src=source_root/(row["module"].replace(".","/")+".lean")
    obj=lib/(row["module"].replace(".","/")+".olean")
    obj.parent.mkdir(parents=True,exist_ok=True)
    record={"index":row["index"],"module":row["module"],"source":identity(src),
            "source_blob":row["source"]["blob"],"stages":[],"status":"IN_PROGRESS"}
    state["records"].append(record);save(state)
    run_stage(record,"strict_compile",[compiler,"-j1","-s65536","-DwarningAsError=true","-o",obj,src],obj)
    before=identity(obj)
    run_stage(record,"official_same_object_replay",[checker,row["module"]],obj)
    assert identity(obj)==before,"Replay changed object"
    audit=ROOT/"audits"/("Audit"+str(row["index"])+".lean")
    log=run_stage(record,"imported_types_and_axioms",[compiler,"-j1","-s65536","-DwarningAsError=true",audit],obj)
    assert identity(obj)==before,"Audit changed object"
    raw=log.read_text();axioms={}
    for name in row["endpoints"]:
        m=re.search("'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",raw,re.S)
        if m:
            used=[x.strip() for x in m.group(1).split(",") if x.strip()]
        else:
            assert "'"+name+"' does not depend on any axioms" in raw,name
            used=[]
        assert set(used)<=set(PLAN["accepted_axioms"]),name
        assert "sorryAx" not in used
        axioms[name]=used
    record.update({"status":"STRICT_REPLAY_IMPORTED_AUDIT_PASSED","object":before,
                   "same_object":True,"axioms":axioms,"endpoints":row["endpoints"]})
    obj.chmod(0o444);save(state)
    print(json.dumps({"index":row["index"],"status":record["status"],"object":before,"axioms":axioms}),flush=True)
state["status"]="ALL_TARGETS_PASSED";state["finished_at"]=now();save(state)
print(json.dumps({"status":state["status"],"targets":len(state["records"]),"endpoints":sum(len(r["endpoints"]) for r in state["records"])}),flush=True)
