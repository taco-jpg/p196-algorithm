"""Actual source-bound controller for independent controls only; no solver."""
from pathlib import Path
import hashlib,json,os,resource,subprocess,sys,time
ROOT=Path(__file__).resolve().parent
HERE=ROOT/"neutral_band_boundary_work/sat36_width12"
OUT=Path(os.environ["RUNNER_TEMP"])/"adb-transparent-controls"
OUT.mkdir(parents=True,exist_ok=False)
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(name,value):
    p=OUT/name
    temporary=p.with_suffix(p.suffix+".tmp")
    with temporary.open("w") as f:
        json.dump(value,f,indent=2)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    os.replace(temporary,p)
files=[p for p in ROOT.rglob("*") if p.is_file()]
pins={str(p.relative_to(ROOT)):sha(p) for p in files}
save("input.json",{"commit":os.environ["GITHUB_SHA"],"sources":pins,"solver_calls":0,"word_census_roots":0})
assert sha(ROOT/"neutral_band_boundary_work/probe36/width5_charge/width5_model.py")=="233d04b21c28ea086f0fd0cac3e11e799b600eb4874526db509c9b4af5e933bf"
assert sha(HERE/"converter12_model.py")=="beaf1408479bba5fc52682d9ff88d748ee62ab9d9e303d20a0f7c4d426d6ea54"
assert sha(HERE/"check_converter_cnf_independent.py")=="84b8a0618080b343ecf9e2343ec28bf2e460b3b207d481dee1bdc348684ee6ce"
guard="    if any(type(x) is not int for x in assignment):\n        raise ValueError('SAT literals must be exact integers')\n"
s=(HERE/"converter_cnf.py").read_text()
assert s.count(guard)==1
assert hashlib.sha256(s.replace(guard,"").encode()).hexdigest()=="e69c423a07ed245b4a57144fa7973876a8d3b9742ed301e1832b39c6d7bf6ae7"
save("reconstruction.json",{"status":"EXACT_OLD_ENCODER_PLUS_REVIEWED_TYPE_GUARD","no_solver":True})
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1024**3,1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(180,185))
    os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
command=[sys.executable,"-B",str(HERE/"check_converter_cnf_independent.py")]
start=time.monotonic()
before=resource.getrusage(resource.RUSAGE_CHILDREN)
exit_code,error,watchdog,child=None,None,False,None
try:
    with (OUT/"stdout.log").open("xb") as stdout,(OUT/"stderr.log").open("xb") as stderr:
        child=subprocess.Popen(command,cwd=ROOT,stdout=stdout,stderr=stderr,preexec_fn=limits)
        try: exit_code=child.wait(timeout=240)
        except subprocess.TimeoutExpired:
            watchdog=True
            child.kill()
            exit_code=child.wait()
except BaseException as exc:
    error=type(exc).__name__+": "+str(exc)
finally:
    if child is not None and child.poll() is None:
        child.kill()
        exit_code=child.wait()
after=resource.getrusage(resource.RUSAGE_CHILDREN)
receipt={"command":command,"actual_exit_code":exit_code,"error":error,"watchdog":watchdog,
    "seconds":time.monotonic()-start,"cpu_seconds":after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,
    "rss_kib":after.ru_maxrss,"address_limit_bytes":1024**3,"cpu_count":1,"sources":pins,
    "solver_calls":0,"word_census_roots":0}
save("process_receipt.json",receipt)
for name in ("stdout.log","stderr.log"):
    p=OUT/name
    if p.exists(): print(name+"\n"+p.read_text(),flush=True)
print("ACTUAL_CONTROL_RECEIPT "+json.dumps(receipt),flush=True)
assert exit_code==0 and error is None and not watchdog
report=json.loads((HERE/"INDEPENDENT_ENCODER_CONTROLS.json").read_text())
assert report["raw_clause_body_sha256"]=="cd331a6a3ce52475da21bdc9db04ff4a5774a63dd907a1f558df4f6d768ff3ce"
assert (report["layout_variables"],report["clause_count"],report["literal_count"])==(17785,221456,564068)
assert pins=={str(p.relative_to(ROOT)):sha(p) for p in files}
save("INDEPENDENT_ENCODER_CONTROLS.json",report)
save("final.json",{"status":"PASS_CONTROL_ONLY_NO_SOLVER_NO_LEAN_GATE",
    "control_receipt_sha256":sha(OUT/"INDEPENDENT_ENCODER_CONTROLS.json"),
    "process_receipt_sha256":sha(OUT/"process_receipt.json"),"unchanged_raw_clause_bytes":True})
print("CONTROL_RESULT "+(OUT/"final.json").read_text(),flush=True)
