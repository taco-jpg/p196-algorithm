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
start=time.monotonic();timed_out=False
with log.open("w") as stream:
    p=subprocess.Popen(cmd,cwd=ROOT,env=env,stdout=stream,stderr=subprocess.STDOUT,
                       preexec_fn=limits,start_new_session=True)
    try:
        code=p.wait(timeout=19500)
    except subprocess.TimeoutExpired:
        timed_out=True
        os.killpg(p.pid,signal.SIGKILL)
        p.wait()
        code=124
    finally:
        if p.poll() is None:
            os.killpg(p.pid,signal.SIGKILL)
            p.wait()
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
record={"status":"PASS" if accepted else "UNKNOWN_WALL_TIMEOUT" if timed_out else "NOT_ACCEPTED",
 "exit_code":code,"seconds":time.monotonic()-start,"command":cmd,
 "cpu_affinity":[cpu],"virtual_memory_limit_bytes":8*1024**3,
 "per_process_cpu_limit_seconds":1200,"whole_gate_wall_limit_seconds":19500,
 "official_verifier_sha256":sha(ROOT/"tools/verify.py"),
 "official_report_sha256":sha(report) if report.is_file() else None,
 "log_sha256":sha(log),"objects":artifacts,
 "native_attempt_status":spec["native_attempt_status"]}
print(json.dumps(record,indent=2),flush=True)
print(log.read_text(errors="replace")[-12000:],flush=True)
(out/"wrapper_receipt.json").write_text(json.dumps(record,indent=2)+"\n")
raise SystemExit(0 if accepted else code if code else 1)
