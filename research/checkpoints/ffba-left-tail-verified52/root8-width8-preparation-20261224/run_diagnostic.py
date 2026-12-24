#!/usr/bin/env python3
"""Run the frozen new width8 physical diagnostic exactly once."""
import argparse,hashlib,importlib.util,json,os,pathlib,sys
ROOT=pathlib.Path(__file__).resolve().parent
QUERY_SHA="42217424452f24685224c6e8ce59df8bf9ca7bacef59f2b49c8ec70c1239768e"
LEAN_SHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
BASE_SHA="f2a628135df09649756aae6dca000d999f6c0e6e42ba2e2a2d490617ae82640d"
MODULE="P196.UniformCapLeftTailDynamics.RootEightWidthEightCandidates"
def sha(p): return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def load(p,want,name):
    assert sha(p)==want,str(p)
    spec=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(spec)
    old=sys.argv
    try:
        sys.argv=[str(p)];spec.loader.exec_module(m)
    finally: sys.argv=old
    return m
p=argparse.ArgumentParser();p.add_argument("--lean",required=True);a=p.parse_args()
lean=pathlib.Path(a.lean).resolve();assert sha(lean)==LEAN_SHA
assert sha(ROOT/"diagnostic.lean")==QUERY_SHA and sha(ROOT/"accepted235.json")==BASE_SHA
proof=json.loads((ROOT/"candidate_proof/receipt.json").read_text())
assert proof["status"]=="PASSED" and proof["module"]==MODULE
assert sha(ROOT/"lean"/(MODULE.replace(".","/")+".olean"))==proof["object_sha256"]
assert sha(ROOT/"lean"/(MODULE.replace(".","/")+".lean"))==proof["source_sha256"]
rows=json.loads((ROOT/"accepted235.json").read_text())
for r in rows:
    assert sha(ROOT/"lean"/r["source_relative"])==r["source_sha256"]
    assert sha(ROOT/"lean"/r["object_relative"])==r["object_sha256"]
original=load(ROOT/"original_runner.py","09f1e888ebbe9944a0f15f5961e22e12b5bcad1da23cf5fd097fd32d100e5221","root8_diag_original")
builder=load(ROOT/"build.py","28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00","root8_diag_limits")
builder.ROOT=ROOT/"lean";builder.LEAN=lean
builder.ENV=dict(os.environ,LEAN_PATH=str(builder.ROOT),LEAN_SYSROOT=str(lean.parent.parent),LEAN_NUM_THREADS="1")
out=ROOT/"diagnostic_run";out.mkdir(exist_ok=False)
record={"schema":"p196-once-only-root8-width8-diagnostic/v1","status":"STARTED_ONCE_OUTCOME_PENDING",
 "query_sha256":QUERY_SHA,"candidate_proof_receipt_sha256":sha(ROOT/"candidate_proof/receipt.json"),
 "candidate_object_sha256":proof["object_sha256"],"accepted235_manifest_sha256":BASE_SHA,
 "scope":"Actual physical LEFT root[8,6,2] width8; computational evidence only","p196_decided":False}
original.atomic_json(out/"receipt.json",record)
step=original.run_process(builder,[str(lean),"-j1","--run",str(ROOT/"diagnostic.lean"),"0"],out/"journal.log")
record["process"]=step
events=[]
for line in (out/"journal.log").read_text().splitlines():
    if line.startswith("{"):
        try: events.append(json.loads(line))
        except json.JSONDecodeError: pass
roots=[e for e in events if e.get("kind")=="ROOT"]
record["completed_root_records"]=len(roots)
if step["exit_code"]==0 and step["error_class"] is None:
    begins=[e for e in events if e.get("kind")=="BEGIN"];ends=[e for e in events if e.get("kind")=="COMPLETE"]
    assert len(begins)==len(ends)==1 and begins[0]["start"]==0
    assert begins[0]["roots"]==ends[0]["roots"]==len(roots)
    assert [r["index"] for r in roots]==list(range(len(roots)))
    assert len({tuple(r["root"]) for r in roots})==len(roots)
    histogram={}
    for r in roots:
        k=str(r["first_failure"]);histogram[k]=histogram.get(k,0)+1
    record.update(status="COMPLETE_COMPUTATIONAL_ONLY",roots=len(roots),histogram=histogram,
       survivors=[r["root"] for r in roots if r["survives228"]],
       returns=[r["root"] for r in roots if r["returns"]],
       max_first_failure=max((r["first_failure"] for r in roots if r["first_failure"] is not None),default=None))
else:
    record.update(status="FAILED_OR_INTERRUPTED_NO_AUTOMATIC_RESTART",
       query_started=any(e.get("kind")=="BEGIN" for e in events))
original.atomic_json(out/"receipt.json",record)
print(json.dumps(record),flush=True)
if record["status"]!="COMPLETE_COMPUTATIONAL_ONLY": raise SystemExit(1)
