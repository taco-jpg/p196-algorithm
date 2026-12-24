"""Finite reduction cost diagnostics, separate from the acceptance gate."""
import json,os,signal,subprocess,time,resource
from pathlib import Path
out=Path(os.environ["RUNNER_TEMP"])/"x07-finite-probe"
out.mkdir(parents=True,exist_ok=True)
probes={"point":"frontTripleCheckPoint 8 13 7 9 1 1=true",
"line":"(List.range 19).all (fun t => ([0,1] : List Nat).all (fun d => ([0,1] : List Nat).all (fun u => frontTripleCheckPoint 8 13 7 t d u)))=true",
"row":"frontTripleCheckRow 8 13=true"}
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8388608*1024,8388608*1024))
    resource.setrlimit(resource.RLIMIT_CPU,(180,185))
results=[]
for label,statement in probes.items():
    source="import P196.X07AdaptiveZeros.FrontTripleChecks\nset_option maxRecDepth 100000\nset_option maxHeartbeats 20000000\nopen X07AdaptiveZeros\ntheorem probe : "+statement+" := by decide\n#print axioms probe\n"
    path=out/(label+".lean");path.write_text(source)
    start=time.monotonic();before=resource.getrusage(resource.RUSAGE_CHILDREN)
    p=subprocess.Popen(["lake","env","lean","-j1","-D","Elab.async=false",str(path)],
        cwd="lean",stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,
        start_new_session=True,preexec_fn=limits)
    timed_out=False
    try:log,_=p.communicate(timeout=180)
    except subprocess.TimeoutExpired:
        timed_out=True;os.killpg(p.pid,signal.SIGKILL);log,_=p.communicate()
    after=resource.getrusage(resource.RUSAGE_CHILDREN)
    (out/(label+".log")).write_text(log)
    record={"probe":label,"compiler_returncode":p.returncode,"timeout":timed_out,
        "wall_seconds":time.monotonic()-start,
        "cpu_seconds":after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,
        "maxrss_kib":after.ru_maxrss,"status":"diagnostic_only; no fresh replay or endpoint audit"}
    results.append(record);print(json.dumps(record),flush=True);print(log,flush=True)
(out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
