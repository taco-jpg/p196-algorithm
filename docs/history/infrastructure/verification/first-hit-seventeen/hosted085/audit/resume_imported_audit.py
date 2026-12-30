#!/usr/bin/env python3
"""Resume imported audit only on exact original085 objects; no source build or replay."""
from pathlib import Path
import hashlib,json,os,sys,traceback
import native162_driver as d

def resume(cfg,key):
 spec=next(x for x in cfg["resumptions"] if x["key"]==key)
 run=d.OUT/key
 assert not run.exists()
 run.mkdir(parents=True)
 state={"schema":"p196.native085.audit-only-result.v1","status":"PREFLIGHT","spec":spec,
  "configuration":d.pin(d.CONFIG.read_bytes()),"continuation_driver":d.pin(Path(__file__).read_bytes()),
  "original_driver":cfg["original_driver"],"source_compilations":0,"official_replays":0,
  "provider_compilations":0,"provider_replays":0,"audit_invocations":0,"stages":[]}
 snapshot={}
 d.save(run/"result.json",state)
 try:
  assert d.pin(Path(d.__file__).read_bytes())==cfg["original_driver"]
  original_raw=d.get_blob(spec["original_result"])
  d.write_exact(run/"original-result.json",original_raw,spec["original_result"])
  original=json.loads(original_raw)
  assert original["target"]["module"]==spec["module"] and original["target"]["source"]==spec["source"]
  assert original["target"]["imports"]==spec["imports"] and original["target"]["endpoints"]==spec["endpoints"]
  assert original["configuration"]==cfg["original_configuration"]
  assert original["status"]==spec["original_status"] and original["object"]==spec["object"]
  assert original["stages"]==spec["prior_stages"] and original["input_files_unchanged"]
  assert original["terminal_identity_errors"]==[] and original["proof_invocations"]==3
  assert original["imported_audit_identity"]==spec["original_audit"]
  for i,name in enumerate(("strict-build","official-replay","imported-audit")):
   row=original["stages"][i]
   assert row["name"]==name and row["limits"]==d.LIMIT
   if i<2:assert row["status"]=="passed" and row["exit_code"]==0 and not row["wall_timeout"]
   log=d.get_blob(row["log_pin"])
   d.write_exact(run/("original-"+name+".log"),log,row["log_pin"])
  assert original["stages"][1]["command"][1:]==[spec["module"]]
  assert original["stages"][1]["command"][0].endswith("/lean4checker")
  assert "-j1" in original["stages"][0]["command"] and "-DwarningAsError=true" in original["stages"][0]["command"]
  assert d.axioms((run/"original-strict-build.log").read_text(),spec["endpoints"])==original["build_axioms"]
  mat=json.loads((d.OUT/"materialization.json").read_bytes())
  assert mat["status"]=="PASSED" and mat["provider_compilations"]==0 and mat["provider_replays"]==0
  expected=[{k:r[k] for k in ("module","source","object","imports")} for r in cfg["parents"]]
  assert mat["rows"]==expected
  by={x["module"]:x for x in cfg["parents"]}
  needed=set()
  def visit(n):
   if n in ("Lean","Std") or n.startswith("Init."):return
   if n in needed:return
   assert n in by
   for m in by[n]["imports"]:visit(m)
   needed.add(n)
  for n in spec["imports"]:visit(n)
  for n in sorted(needed):
   row=by[n];rel=n.replace(".","/")
   for kind,root,suffix in (("source",d.SOURCES,".lean"),("object",d.LIB,".olean")):
    path=root/(rel+suffix)
    d.exact(path.read_bytes(),row[kind]);snapshot[str(path)]=row[kind]
  source=d.SOURCES/(spec["module"].replace(".","/")+".lean")
  obj=d.LIB/(spec["module"].replace(".","/")+".olean")
  raw=d.get_blob(spec["source"]);assert d.imports(raw.decode())==spec["imports"]
  d.write_exact(source,raw,spec["source"])
  d.write_exact(obj,d.restore(spec["object_locator"],spec["object"]),spec["object"])
  snapshot[str(source)]=spec["source"];snapshot[str(obj)]=spec["object"]
  audit=run/"ImportedAudit.lean"
  d.write_exact(audit,d.get_blob(spec["audit_source"]),spec["audit_source"])
  snapshot[str(audit)]=spec["audit_source"]
  runtime=json.loads((d.OUT/"runtime.json").read_bytes());assert runtime["status"]=="PASSED"
  for label in ("compiler","checker"):
   row=runtime[label];b=Path(row["path"]).read_bytes()
   assert hashlib.sha256(b).hexdigest()==row["sha256"] and len(b)==row["bytes"]
  compiler=runtime["compiler"]["path"]
  env=dict(os.environ,LEAN_PATH=str(d.LIB),LEAN_NUM_THREADS="1")
  env["PATH"]=str(Path(compiler).parent)+os.pathsep+env["PATH"]
  for k in ("GH_TOKEN","GITHUB_TOKEN","LEAN_SYSROOT"):env.pop(k,None)
  cpu=min(os.sched_getaffinity(0))
  command=[compiler,"-j1","-DwarningAsError=true","-Dpp.deepTerms=true","-Dpp.maxSteps=1000000",str(audit)]
  plan={"source":spec["source"],"object":spec["object"],"audit":spec["audit_source"],
   "original_result":spec["original_result"],"original_successful_stages":original["stages"][:2],
   "input_files":snapshot,"runtime":runtime,"limits":d.LIMIT,"command":command,
   "new_source_compilations":0,"new_official_replays":0,"new_imported_audits":1}
  d.save(run/"plan.json",plan);state["plan"]=d.pin((run/"plan.json").read_bytes())
  state["status"]="RUNNING";d.save(run/"result.json",state)
  row=d.stage(run,"imported-audit",command,env,run,cpu)
  state["stages"].append(row);state["audit_invocations"]+=1
  if row["status"]!="passed":state["status"]="FAILED_IMPORTED_AUDIT";return
  log=(run/"imported-audit.log").read_text()
  assert "⋯" not in log and "…" not in log,"Truncated imported type"
  for n in spec["endpoints"]:assert n+" :" in log
  state["imported_axioms"]=d.axioms(log,spec["endpoints"])
  assert state["imported_axioms"]==original["build_axioms"]
  d.exact(obj.read_bytes(),spec["object"])
  state["same_original_object_unchanged"]=True
  state["original_successful_stages_reused"]=[r["name"] for r in original["stages"][:2]]
  state["complete_type_output_no_ellipsis"]=True
  state["status"]="PASSED"
 except BaseException as error:
  state["status"]="CONTINUATION_EXCEPTION"
  state["error"]={"type":type(error).__name__,"message":str(error),"traceback":traceback.format_exc()}
 finally:
  failures=[]
  for path,p in snapshot.items():
   try:d.exact(Path(path).read_bytes(),p)
   except BaseException as error:failures.append({"path":path,"error":str(error)})
  state["terminal_identity_errors"]=failures
  state["input_files_unchanged"]=not failures
  if failures:state["prior_status"]=state["status"];state["status"]="FAILED_TERMINAL_IDENTITY"
  d.save(run/"result.json",state)
  print(json.dumps({"audit_only":key,"status":state["status"],"audit_invocations":state["audit_invocations"],"error":state.get("error")}),flush=True)

def main():
 assert os.environ["GITHUB_REPOSITORY"]==d.REPO
 cfg=json.loads(d.CONFIG.read_bytes())
 assert cfg["operation_id"]=="original085-imported-audit-continuation" and cfg["targets"]==[]
 for root in (d.BASE,d.CACHE,d.OUT):root.mkdir(parents=True,exist_ok=True)
 if sys.argv[1]=="resume":
  resume(cfg,sys.argv[2])
  r=json.loads((d.OUT/sys.argv[2]/"result.json").read_bytes())
  if r["status"]!="PASSED":raise SystemExit(1)
 elif sys.argv[1]=="summary":
  rows=[]
  for spec in cfg["resumptions"]:
   path=d.OUT/spec["key"]/"result.json"
   rows.append(json.loads(path.read_bytes()) if path.exists() else {"spec":spec,"status":"UNSTARTED"})
  out={"schema":"p196.native085.audit-only-summary.v1","status":"PASSED" if all(r["status"]=="PASSED" for r in rows) else "INCOMPLETE_OR_FAILED",
   "targets":rows,"source_compilations":0,"official_replays":0,"provider_compilations":0,"provider_replays":0,"actual196_resolved":False}
  d.save(d.OUT/"summary.json",out)
  print(json.dumps({"status":out["status"],"targets":[{"key":r["spec"]["key"],"status":r["status"]} for r in rows]}),flush=True)
  if out["status"]!="PASSED":raise SystemExit(1)
 else:raise ValueError(sys.argv[1])
if __name__=="__main__":main()
