#!/usr/bin/env python3
"""Bounded single invocation; never retries or runs a Lean tool."""
from pathlib import Path
import hashlib,json,os,signal,subprocess,sys,time
ROOT=Path(__file__).resolve().parent
def main():
    spec=json.loads((ROOT/"spec.json").read_text())
    scope={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in
           ["spec.json","FORMULATION.md","proposed_predicate.lean.txt","solve_model.py","verify_candidate.py","run_once.py"]}
    with (ROOT/"attempt.lock").open("x") as stream:
        json.dump({"schema":1,"scope":scope,"solver_process_starts":1},stream,indent=2)
    start=time.monotonic();timed_out=False
    with (ROOT/"solver_stdout.txt").open("xb") as out,(ROOT/"solver_stderr.txt").open("xb") as err:
        process=subprocess.Popen([sys.executable,str(ROOT/"solve_model.py")],cwd=ROOT,
                 stdout=out,stderr=err,start_new_session=True)
        try:code=process.wait(timeout=spec["solver"]["external_wall_limit_seconds"])
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(process.pid,signal.SIGKILL);code=process.wait()
    actual_calls=1 if (ROOT/"milp_invocation.json").exists() else 0
    receipt={"schema":1,"status":"EXTERNAL_WALL_TIMEOUT" if timed_out else ("PROCESS_EXITED" if code==0 else "PROCESS_ERROR"),
             "returncode":code,"wall_seconds":time.monotonic()-start,"wall_timeout":timed_out,"scope":scope,
             "solver_process_starts":1,"actual_milp_calls":actual_calls,"solver_retries":0,
             "result_exists":(ROOT/"milp_result.json").exists(),"candidate_exists":(ROOT/"candidate.json").exists(),
             "lean_calls":0,"git_actions":0}
    (ROOT/"execution_receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    print(json.dumps(receipt))
if __name__=="__main__":main()
