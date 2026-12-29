#!/usr/bin/env python3
"""Prospective activation/resource guard around the unchanged existing RUN.py."""
import hashlib,json,os,re,resource,runpy,sys,time,decimal
from pathlib import Path
r=Path(sys.argv[1]).resolve()
def sha(p):
 h=hashlib.sha256()
 with Path(p).open("rb") as f:
  for b in iter(lambda:f.read(1048576),b""):h.update(b)
 return h.hexdigest()
def need(ok,msg):
 if not ok:raise RuntimeError(msg)
a=json.loads((r/"ACTIVATION.json").read_text())
p=json.loads((r/"PLAN.json").read_text())
fam=json.loads((r/"FAMILY_HISTORY.json").read_text())
D=decimal.Decimal
prior=D(fam["prior_active_seconds_decimal"])
remaining=float(D(fam["original_family_cap_decimal"])-prior)
for previous in fam["prior_results"]:
 need(sha(previous["path"])==previous["sha256"],"Original failed receipt changed")
need(a.get("enabled") is True and a.get("reviewer")==370,"DISABLED: concrete Root activation absent")
need(a.get("claim")==p["claim"] and p["claim"]["agentNumber"]==370,"Exact claim differs")
need(p["claim"]["taskId"]=="p196-root370-R9091040-same-S4104520-six-column-parents","Wrong target scope")
need(p["claim"].get("status")=="active","Scope is not active")
need(int(time.time()*1000)+305000<p["claim"]["expiresAt"],"Scope does not cover full active and managed cleanup window")
need(a.get("review_receipt"),"Concrete Root review receipt absent")
need(a.get("family_active_seconds")==float(prior) and a.get("additional_active_seconds")==remaining
     and a.get("replay_cap_seconds")==120,"Exact fresh allocation differs")
for name,key in [("PLAN.json","plan_sha256"),("INPUT.json","input_sha256"),
                 ("RUN.py","runner_sha256"),("GUARD.py","guard_sha256"),("FAMILY_HISTORY.json","family_history_sha256")]:
 need(a.get(key)==sha(r/name),"Final controller/source readback mismatch: "+name)
need(not (r/"RESULT.json").exists() and not (r/"NATIVE_ATTEMPT_STARTED.json").exists(),
     "Prior attempt exists; implicit replay forbidden")
need(p["bounds"]=={"cumulative_active_seconds":remaining,"replay_seconds":120},"Budget differs")
need(len(p["accepted_closure"])==2 and p["accepted_provider_execution"]==0,"Provider scope differs")
resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
os.environ["LEAN_NUM_THREADS"]="1";os.environ["OMP_NUM_THREADS"]="1"
start={"status":"ROOT_REVIEWED_ACTIVATION","time_ms":int(time.time()*1000),
       "activation_sha256":sha(r/"ACTIVATION.json"),"claim":p["claim"],
       "guard_sha256":sha(r/"GUARD.py"),"address_space_bytes":8589934592,
       "cpu_affinity":sorted(os.sched_getaffinity(0)),"operator":387,"holder":370}
with (r/"GUARD_STARTED.json").open("x") as f:json.dump(start,f,indent=2);f.write("\n");f.flush();os.fsync(f.fileno())
sys.argv=[str(r/"RUN.py"),str(r),"run"]
code=0
try:runpy.run_path(sys.argv[0],run_name="__main__")
except SystemExit as exc:code=exc.code or 0
result=json.loads((r/"RESULT.json").read_text())
checks={"base_threepass":result["status"]=="THREEPASS_EXACT_SELECTED_TARGET",
        "active_cap":result.get("active_seconds",301)<=remaining and prior+D(str(result.get("active_seconds",301)))<=D(300),
        "unchanged_guard":a["guard_sha256"]==sha(r/"GUARD.py"),
        "unchanged_runner":a["runner_sha256"]==sha(r/"RUN.py")}
axioms={}
if checks["base_threepass"]:
 audit=result["stages"][2]
 text=Path(audit["stdout"]["path"]).read_text()+Path(audit["stderr"]["path"]).read_text()
 for name in p["endpoints"]:
  matches=re.findall(r"^'?" + re.escape(name) + r"'? depends on axioms:\s*\[([^\]]*)\]",text,re.M)
  need(len(matches)==1,"Missing or duplicate exact axiom query")
  values=[x.strip() for x in matches[0].split(",") if x.strip()]
  axioms[name]=values
  checks["standard_axioms:"+name]=set(values)<={"propext","Classical.choice","Quot.sound"}
 checks["two_queries"]=text.count("depends on axioms:")==2
out={"status":"THREEPASS_EXACT_SELECTED_TARGET" if code==0 and all(checks.values()) else "FAILED_GUARDED_NATIVE",
     "base_result_sha256":sha(r/"RESULT.json"),"checks":checks,"axioms":axioms,
     "active_seconds":result.get("active_seconds"),"cleanup_seconds":result.get("cleanup_seconds"),
     "prior_active_seconds_decimal":str(prior),"family_active_seconds_decimal":str(prior+D(str(result.get("active_seconds",0)))),"family_history_sha256":sha(r/"FAMILY_HISTORY.json"),
     "operator":387,"holder":370,"new_provider_execution":0}
with (r/"GUARD_RESULT.json").open("x") as f:json.dump(out,f,indent=2);f.write("\n");f.flush();os.fsync(f.fileno())
print(json.dumps(out),flush=True)
raise SystemExit(0 if out["status"]=="THREEPASS_EXACT_SELECTED_TARGET" else 1)
