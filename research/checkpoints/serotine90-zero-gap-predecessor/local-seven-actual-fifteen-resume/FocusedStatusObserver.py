#!/usr/bin/env python3
import hashlib, json, pathlib, sys
p,q=map(pathlib.Path,sys.argv[1:3])
D=json.loads(p.read_text())
M=json.loads(D["selected"]["manifest_text"])
R=json.loads(D["original_result"]["text"])
ST=json.loads(D["original_stages"]["text"])
checks=[]
def check(name,value):
    checks.append({"check":name,"pass":bool(value)})
check("Exact original status and66plus1 partition",
      R["status"]==M["prior_run"]["required_status"]=="FAILED_OR_INTERRUPTED"
      and len(R["accepted_providers"])==66 and len(R["modules"])==1)
check("All six original stage rows retained literally",
      ST==M["prior_run"]["original_all_stage_receipts"] and len(ST)==6)
native=[x for x in ST if x["target_stage"]]
check("Exact three-success one-failure native subsequence",
      native==R["native_stages"] and len(native)==4
      and [x["returncode"] for x in native]==[0,0,0,1]
      and [x["stage"] for x in native]==M["prior_run"]["native_stage_sequence"])
check("Original execution identity retained",
      R["execution_id"]==M["prior_run"]["execution_id"]
      and R["source_commit"]==M["prior_run"]["source_commit"])
out={"schema":"p196.local-seven-status-observer-completion.v1",
     "status":"PASS" if all(x["pass"] for x in checks) else "FAILED",
     "passed":sum(x["pass"] for x in checks),"total":len(checks),"checks":checks,
     "original_first":"9c75eab5b381eeb4325c3e770b942e90947de3ce",
     "correction":"Original observer expected generic FAILED; actual receipt and unchanged selected manifest both use FAILED_OR_INTERRUPTED. Only this observer assumption is corrected.",
     "candidate_changes":0,"controller_execution":0,"native_execution":0}
q.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
print(json.dumps({"status":out["status"],"passed":out["passed"],"total":out["total"]}))
