from pathlib import Path
import hashlib,json,os,resource,signal,subprocess,sys,time
from check_inputs import run_check,ROOT,sha

spec,out=run_check()
allowed=sorted(os.sched_getaffinity(0))
if not allowed: raise RuntimeError("no allowed CPU")
cpu=allowed[0]
env=dict(os.environ,LEAN_NUM_THREADS="1",KERNEL_REPLAY_JOBS="1",
         KERNEL_REPLAY_BATCH_SIZE="1",KERNEL_REPLAY_BUDGET_MIN="270")
def limits():
    os.sched_setaffinity(0,{cpu})
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
report=out/"verification.json"
cmd=[sys.executable,str(ROOT/"tools/verify.py"),"--changed",spec["base"],"--report-json",str(report)]
log=out/"verification.log"

# Read-only observations use actual /proc start ticks, not first-seen time.
# No verifier or compiler command is changed by this resource watchdog.
clock_ticks=os.sysconf("SC_CLK_TCK")
known_descendants={}
native_records={}
def snapshot():
    result={}
    for entry in Path("/proc").iterdir():
        if not entry.name.isdecimal(): continue
        try:
            raw=(entry/"stat").read_text()
        except (FileNotFoundError,ProcessLookupError):
            continue
        values=raw[raw.rfind(")")+2:].split()
        result[int(entry.name)]={"ppid":int(values[1]),"pgrp":int(values[2]),
          "session":int(values[3]),"start_ticks":int(values[19])}
    return result
def watch_native(root_pid):
    rows=snapshot()
    descendants={pid for pid,v in rows.items()
      if pid==root_pid or v["pgrp"]==root_pid or v["session"]==root_pid
      or known_descendants.get(pid)==v["start_ticks"]}
    while True:
        extra={pid for pid,v in rows.items() if v["ppid"] in descendants}
        if extra<=descendants: break
        descendants.update(extra)
    for pid in descendants: known_descendants[pid]=rows[pid]["start_ticks"]
    uptime=float(Path("/proc/uptime").read_text().split()[0])
    next_deadline=2.0
    exceeded=None
    for pid in descendants:
        try:
            exe=Path(os.readlink(Path("/proc")/str(pid)/"exe")).name
        except (FileNotFoundError,ProcessLookupError):
            continue
        if exe not in ("lean","lean4checker"): continue
        v=rows[pid]
        age=uptime-v["start_ticks"]/clock_ticks
        key=str(pid)+":"+str(v["start_ticks"])
        native_records[key]={"pid":pid,"executable":exe,"parent_pid":v["ppid"],
          "process_group":v["pgrp"],"start_ticks":v["start_ticks"],
          "last_observed_wall_seconds":age,"per_process_wall_limit_seconds":1210}
        if age>=1210: exceeded=native_records[key]
        next_deadline=min(next_deadline,max(0.001,1210-age))
    return exceeded,next_deadline
def terminate_group(proc):
    try: os.killpg(proc.pid,signal.SIGKILL)
    except ProcessLookupError: pass
    # Retain descendants even if a child changed its own process group.
    rows=snapshot()
    for pid,start_ticks in known_descendants.items():
        if pid in rows and rows[pid]["start_ticks"]==start_ticks:
            try: os.kill(pid,signal.SIGKILL)
            except ProcessLookupError: pass
    proc.wait()

start=time.monotonic();timeout_status=None;watchdog_error=None;exceeded=None
with log.open("w") as stream:
    p=subprocess.Popen(cmd,cwd=ROOT,env=env,stdout=stream,stderr=subprocess.STDOUT,
                       preexec_fn=limits,start_new_session=True)
    try:
        while True:
            exceeded,poll_seconds=watch_native(p.pid)
            if exceeded is not None:
                timeout_status="UNKNOWN_FILE_WALL_TIMEOUT"
                terminate_group(p);code=124;break
            remaining=19500-(time.monotonic()-start)
            if remaining<=0:
                timeout_status="UNKNOWN_WALL_TIMEOUT"
                terminate_group(p);code=124;break
            try:
                code=p.wait(timeout=min(remaining,poll_seconds))
                break
            except subprocess.TimeoutExpired:
                pass
    except Exception as error:
        watchdog_error=type(error).__name__+": "+str(error)
        timeout_status="UNKNOWN_WATCHDOG_FAILURE"
        terminate_group(p);code=125
    finally:
        if p.poll() is None: terminate_group(p)
(out/"native_process_watchdog.json").write_text(json.dumps({
 "per_process_wall_limit_seconds":1210,"clock_ticks_per_second":clock_ticks,
 "exceeded":exceeded,"observation_error":watchdog_error,
 "processes":native_records},indent=2)+"\n")
actual=json.loads(report.read_text()) if report.is_file() else None
phases=("rules","build","kernel_replay","axioms")
accepted=code==0 and actual is not None and actual.get("status")=="passed" and all(
    actual.get("phases",{}).get(x,{}).get("status")=="passed" for x in phases)
artifacts={}
for module in ["P196.NeutralNineOddAbsorption.Core","P196.NeutralNineOddAbsorption.Route"]:
    rel=Path(*module.split(".")).with_suffix(".olean")
    source=ROOT/"lean"/Path(*module.split(".")).with_suffix(".lean")
    artifact=ROOT/"lean/.lake/build/lib/lean"/rel
    artifacts[module]={"source_sha256":sha(source),"object_exists":artifact.is_file()}
    if artifact.is_file():
        artifacts[module].update(object_sha256=sha(artifact),object_bytes=artifact.stat().st_size)
        dst=out/"objects"/rel;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(artifact.read_bytes())
        if artifact.stat().st_size==0: accepted=False
    else: accepted=False
record={"status":"PASS" if accepted else timeout_status if timeout_status else "NOT_ACCEPTED",
 "exit_code":code,"seconds":time.monotonic()-start,"command":cmd,
 "cpu_affinity":[cpu],"virtual_memory_limit_bytes":8*1024**3,
 "per_process_cpu_limit_seconds":1200,"per_native_process_wall_limit_seconds":1210,
 "whole_gate_wall_limit_seconds":19500,
 "official_verifier_sha256":sha(ROOT/"tools/verify.py"),
 "official_report_sha256":sha(report) if report.is_file() else None,
 "log_sha256":sha(log),"objects":artifacts,
 "native_attempt_status":spec["native_attempt_status"]}
print(json.dumps(record,indent=2),flush=True)
print(log.read_text(errors="replace")[-12000:],flush=True)
(out/"wrapper_receipt.json").write_text(json.dumps(record,indent=2)+"\n")
raise SystemExit(0 if accepted else code if code else 1)
