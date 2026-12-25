"""Execute the two new reviewed unit-control groups exactly once."""
import ast, base64, hashlib, json, os, subprocess, sys, time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
BRANCH="research/41ada-init-cutoff-first-controls"
WORKFLOW=".github/workflows/research-41ada-init-cutoff-first-controls.yml"
def need(v,m):
    if not v: raise RuntimeError(m)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,v):
    with p.open("x") as h: json.dump(v,h,indent=2,sort_keys=True); h.write("\n")
def pins():
    return {str(p.relative_to(ROOT)):{"bytes":p.stat().st_size,"sha256":sha(p)}
            for p in sorted(ROOT.rglob("*")) if p.is_file()}
def main():
    need(os.environ.get("GITHUB_REPOSITORY")=="taco-jpg/p196-algorithm" and
         os.environ.get("GITHUB_RUN_ATTEMPT")=="1" and
         os.environ.get("GITHUB_EVENT_NAME")=="push" and
         os.environ.get("GITHUB_REF")=="refs/heads/"+BRANCH,"One authorized first attempt required")
    out=Path(os.environ["RUNNER_TEMP"])/"p196_init_cutoff_first_controls"
    need(not out.exists(),"Fresh output required"); out.mkdir()
    record={"schema":"p196-first-init-cutoff-control-invocation-v1","status":"INCOMPLETE",
            "run":os.environ["GITHUB_RUN_ID"],"source":os.environ["GITHUB_SHA"],
            "attempt":1,"control_program_invocations":0,"P196":"UNRESOLVED"}
    error=None
    try:
        review=json.loads((ROOT/"execution_review.json").read_text())
        need(review["status"]=="PASS_INIT_CUTOFF_FIRST_CONTROL_EXECUTION_REVIEW" and
             review["runner_sha256"]==sha(Path(__file__)) and
             review["workflow_sha256"]==sha(Path(os.environ["GITHUB_WORKSPACE"])/WORKFLOW) and
             review["workflow_sha256"]==sha(ROOT/"workflow_draft.yml") and
             review["control_review_sha256"]==sha(ROOT/"independent_review.json"),
             "Exact independent execution review required")
        before=pins(); write(out/"inputs_before.json",before)
        for p in [ROOT/"controls.py",*sorted((ROOT/"sources").glob("*.py"))]:
            ast.parse(p.read_text(),filename=str(p))
        command=[sys.executable,"-B",str(ROOT/"controls.py"),"--output",str(out/"control_output")]
        record["command"]=command; record["control_program_invocations"]=1
        write(out/"control_started.json",record)
        started=time.monotonic()
        env=os.environ.copy()
        for key in ("PYTHONOPTIMIZE","PYTHONPATH","GITHUB_TOKEN","GH_TOKEN"):
            env.pop(key,None)
        env["PYTHONDONTWRITEBYTECODE"]="1"
        with (out/"controls.log").open("xb") as log:
            done=subprocess.run(command,cwd=ROOT,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=180)
        record.update(exit_code=done.returncode,seconds=time.monotonic()-started)
        after=pins(); write(out/"inputs_after.json",after); need(after==before,"Control sources changed")
        receipt=out/"control_output/receipt.json"; value=json.loads(receipt.read_bytes())
        need(done.returncode==0 and value["status"]=="PASS_FIRST_FUNCTIONAL_CONTROLS" and
             len(value["positive_cases"])==7 and len(value["refusals"])==75 and
             value["adapter_calls"]=={"init":49,"cutoff":33} and value["historical_calls"]=={},
             "First controls did not pass")
        need(all(value[x]==0 for x in ("solver_queries","Lean_calls","proof_replays",
             "old_controls_repeated","native_census_calls","native_query_calls")),"Execution scope differs")
        record.update(status="PASS_FIRST_UNIT_CONTROL_INVOCATION",receipt_sha256=sha(receipt),
                      receipt_bytes=receipt.stat().st_size,solver_calls=0,Lean_calls=0,native_queries=0)
    except Exception as e:
        error=e; record.update(error_type=type(e).__name__,error=str(e))
    finally:
        write(out/"invocation.json",record)
        for p in (out/"invocation.json",out/"control_output/receipt.json"):
            if p.is_file():
                raw=p.read_bytes(); need(len(raw)<=1024*1024,"Bounded receipt output")
                print("P196_CONTROL_RECEIPT "+json.dumps({"name":p.name,"bytes":len(raw),
                    "sha256":hashlib.sha256(raw).hexdigest(),"base64":base64.b64encode(raw).decode("ascii")},sort_keys=True))
    if error is not None: raise error
if __name__=="__main__": main()
