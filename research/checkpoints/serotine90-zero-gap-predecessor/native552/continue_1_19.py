#!/usr/bin/env python3
import json,pathlib,subprocess,sys,time,hashlib
R=pathlib.Path("/workspace/shared/p196-root838-recovery549")
H=R/"remaining20-551/prepare_local_remaining20.py"
D=R/"three_gate_original.py"
COMMIT="1d8ed441eec7d63757bc77d8f99c7cf91aafcded"
def git(p):
 b=p.read_bytes()
 return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
assert git(H)=="08ea1252db5108c97e92a2cf357593abe1af9a17"
assert git(D)=="fc6315a812dd8905164073197ae289cf51a753ba"
ledger=R/"remaining20-551/CONTINUATION-1-19.json"
assert not ledger.exists()
state={"schema":"p196.remaining20-original-sequential-continuation.v1","source_commit":COMMIT,"start_index":1,"end_index":19,"status":"RUNNING","entries":[],"automatic_retry":False}
def save():
 tmp=ledger.with_suffix(".tmp")
 tmp.write_text(json.dumps(state,indent=2)+"\n")
 tmp.replace(ledger)
save()
for i in range(1,20):
 prep=subprocess.run([sys.executable,"-B",str(H),"next","--index",str(i),"--commit",COMMIT],capture_output=True,text=True)
 row={"index":i,"preparation_returncode":prep.returncode,"preparation_stdout":prep.stdout,"preparation_stderr":prep.stderr}
 state["entries"].append(row);save()
 if prep.returncode:
  state["status"]="STOPPED_PREPARATION_FAILURE";save();sys.exit(prep.returncode)
 plan=R/"remaining20-551/plans"/("PLAN-"+str(i).zfill(3)+".json")
 out=R/"native-remaining20-551"/str(i)
 run=subprocess.run([sys.executable,str(D),"--plan",str(plan),"--out",str(out)],capture_output=True,text=True)
 row.update({"driver_returncode":run.returncode,"driver_stdout":run.stdout,"driver_stderr":run.stderr})
 p=out/"RESULT.json"
 if p.exists():
  q=json.loads(p.read_text())
  row.update({"receipt_git":git(p),"module":q.get("module"),"native_status":q.get("status"),"stages":[{"stage":x["stage"],"returncode":x["returncode"],"elapsed_seconds":x["elapsed_seconds"]} for x in q.get("stages",[])]})
 save()
 print(json.dumps(row),flush=True)
 if run.returncode or row.get("native_status")!="PASS":
  state["status"]="STOPPED_FIRST_ORIGINAL_NATIVE_FAILURE";save();sys.exit(run.returncode or 1)
state["status"]="COMPLETED_ORIGINAL_TARGETS_1_TO_19"
save()
