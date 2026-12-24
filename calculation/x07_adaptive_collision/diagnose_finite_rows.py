"""Ordinary-kernel proof reduction diagnostics. No result is a replay acceptance."""
import json,os,signal,subprocess,time,resource
from pathlib import Path
out=Path(os.environ["RUNNER_TEMP"])/"x07-finite-probe";out.mkdir(parents=True,exist_ok=True)
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8388608*1024,8388608*1024))
    resource.setrlimit(resource.RLIMIT_CPU,(300,305))
results=[]
def run(label,source,obj=None):
    path=out/(label+".lean");path.write_text(source)
    start=time.monotonic();before=resource.getrusage(resource.RUSAGE_CHILDREN)
    command=["lake","env","lean","-j1","-D","Elab.async=false"]
    if obj:
        pth=Path("lean/.lake/build/lib/lean")/obj;pth.parent.mkdir(parents=True,exist_ok=True)
        command += ["-o",str(pth.resolve())]
    command.append(str(path))
    p=subprocess.Popen(command,cwd="lean",stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
         text=True,start_new_session=True,preexec_fn=limits)
    timed_out=False
    try:log,_=p.communicate(timeout=300)
    except subprocess.TimeoutExpired:
        timed_out=True;os.killpg(p.pid,signal.SIGKILL);log,_=p.communicate()
    after=resource.getrusage(resource.RUSAGE_CHILDREN);(out/(label+".log")).write_text(log)
    r={"probe":label,"compiler_returncode":p.returncode,"timeout":timed_out,
       "wall_seconds":time.monotonic()-start,
       "cpu_seconds":after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,
       "maxrss_kib":after.ru_maxrss,"status":"diagnostic_only; fresh replay pending"}
    results.append(r);print(json.dumps(r),flush=True);print(log,flush=True)
    (out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
    return p.returncode==0
prefix="import P196.X07AdaptiveZeros.FrontTripleChecks\nset_option maxRecDepth 100000\nset_option maxHeartbeats 20000000\nopen X07AdaptiveZeros\n"
run("row_kernel",prefix+"theorem probe : frontTripleCheckRow 8 13=true := by decide +kernel\n#print axioms probe\n")
chunk=Path("research/checkpoints/x07-triple-budget-5c8c/lean/P196/X07AdaptiveZeros/FrontTripleCertificate/Chunk0.lean").read_text()
run("chunk_kernel",chunk.replace("  decide\n","  decide +kernel\n"))
rankroot=Path("research/checkpoints/x07-coupled-rank-5c8c/lean/P196/X07AdaptiveZeros")
if run("rank_data", (rankroot/"CoupledRankData.lean").read_text(),"P196/X07AdaptiveZeros/CoupledRankData.olean"):
    if run("rank_checks",(rankroot/"CoupledRankChecks.lean").read_text(),"P196/X07AdaptiveZeros/CoupledRankChecks.olean"):
        rp="import P196.X07AdaptiveZeros.CoupledRankChecks\nset_option maxRecDepth 100000\nset_option maxHeartbeats 20000000\nopen X07AdaptiveZeros.CoupledRank\n"
        run("rank_base_row",rp+"theorem probe : baseLineCheck 8 13=true := by decide +kernel\n#print axioms probe\n")
        run("rank_local_row",rp+"theorem probe : localLineCheck 18=true := by decide +kernel\n#print axioms probe\n")
