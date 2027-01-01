#!/usr/bin/env python3
"""Continue only the corrected imported audit of the exact original150 scalar object."""
from pathlib import Path
import hashlib, importlib.util, json, os, re, sys, traceback
HERE=Path(__file__).parent
spec=importlib.util.spec_from_file_location("original_native_driver",HERE/"native162_driver.py")
D=importlib.util.module_from_spec(spec);spec.loader.exec_module(D)
CONFIG=HERE/"native162-inputs.json"
def main():
 assert os.environ["GITHUB_REPOSITORY"]==D.REPO and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 for p in (D.BASE,D.CACHE,D.OUT):p.mkdir(parents=True,exist_ok=True)
 cfg=json.loads(CONFIG.read_bytes())
 assert cfg["operation"]=="IMPORTED_AUDIT_ONLY_SAME_ORIGINAL150_OBJECT"
 assert cfg["targets"]==[] and len(cfg["parents"])==155
 original=cfg["original"];candidate=cfg["candidate"]
 result=json.loads(D.get_blob(original["result"]))
 assert result["status"]=="FAILED_IMPORTED_AUDIT"
 assert result["target"]["source"]==candidate["source"] and result["target"]["module"]==candidate["module"]
 assert result["configuration"]==original["configuration"] and result["driver"]==original["driver"]
 assert result["object"]==candidate["object"] and result["input_files_unchanged"] is True and not result["terminal_identity_errors"]
 assert len(result["stages"])==3 and result["proof_invocations"]==3
 assert [s["status"] for s in result["stages"]]==["passed","passed","failed"]
 assert [s["name"] for s in result["stages"]]==["strict-build","official-replay","imported-audit"]
 assert result["stages"]==original["stages"]
 for stage in result["stages"]:
  assert stage["limits"]==D.LIMIT
  assert not stage["wall_timeout"]
  D.get_blob(stage["log_pin"])
 replay=result["stages"][1]["command"]
 assert len(replay)==2 and replay[0].endswith("/lean4checker") and replay[1]==candidate["module"]
 assert result["stages"][0]["exit_code"]==result["stages"][1]["exit_code"]==0
 assert result["stages"][2]["exit_code"]==1
 assert candidate["module"] not in {p["module"] for p in cfg["parents"]}
 assert all(m=="Lean" or m in {p["module"] for p in cfg["parents"]} for m in candidate["imports"])
 D.materialize(cfg)
 run=D.OUT/"upper-fourth-audit-only";run.mkdir(exist_ok=False)
 state={"schema":"p196.original150.same-object-audit-continuation.v1","status":"PREFLIGHT",
        "configuration":D.pin(CONFIG.read_bytes()),"runner":D.pin(Path(__file__).read_bytes()),
        "candidate":candidate,"original":original,"stages":[],"strict_builds":0,
        "official_replays":0,"provider_compilations":0,"provider_replays":0,
        "new_object_encodings":0,"imported_audit_invocations":0,"actual196_resolved":False}
 snapshot={}
 try:
  D.write_exact(run/"original-result.json",D.get_blob(original["result"]),original["result"])
  for old in result["stages"]:
   D.write_exact(run/("original-"+old["name"]+".log"),D.get_blob(old["log_pin"]),old["log_pin"])
  rel=candidate["module"].replace(".","/")
  source=D.SOURCES/(rel+".lean");obj=D.LIB/(rel+".olean")
  D.write_exact(source,D.get_blob(candidate["source"]),candidate["source"])
  assert D.imports(source.read_text())==candidate["imports"]
  D.write_exact(obj,D.restore(candidate["object_locator"],candidate["object"]),candidate["object"])
  audit=run/"ImportedAudit.lean"
  literal=D.get_blob(cfg["literal_audit"])
  original_literal=D.get_blob(cfg["original_literal_audit"])
  expected_literal=original_literal
  removed0="open CapActualFourFourTwoFiveThirdEleven\n".encode()
  assert expected_literal.count(removed0)==1
  expected_literal=expected_literal.replace(removed0,b"",1)
  removed1="open CapActualEightEightSelectedGrowingCorrelation\n".encode()
  assert expected_literal.count(removed1)==1
  expected_literal=expected_literal.replace(removed1,b"",1)
  assert literal==expected_literal
  expected=literal+b"\n"+"".join("#check @"+n+"\n" for n in cfg["endpoints"]).encode()
  D.exact(expected,cfg["executed_audit"])
  D.write_exact(audit,expected,cfg["executed_audit"])
  assert result["target"]["ordered_public_endpoints"]==cfg["endpoints"]
  assert re.findall(r"^import\s+(\S+)\s*$",audit.read_text(),re.M)==[candidate["module"]]
  for directory in (D.LIB,D.SOURCES):
   for p in directory.rglob("*"):
    if p.is_file():snapshot[str(p)]=D.pin(p.read_bytes())
  snapshot[str(audit)]=D.pin(audit.read_bytes())
  runtime=json.loads((D.OUT/"runtime.json").read_bytes());assert runtime["status"]=="PASSED"
  compiler=runtime["compiler"];compiler_path=Path(compiler["path"])
  raw=compiler_path.read_bytes()
  assert len(raw)==compiler["bytes"] and hashlib.sha256(raw).hexdigest()==compiler["sha256"]
  env=dict(os.environ,LEAN_PATH=str(D.LIB),LEAN_NUM_THREADS="1")
  env["PATH"]=str(compiler_path.parent)+os.pathsep+env["PATH"]
  for key in ("GH_TOKEN","GITHUB_TOKEN","LEAN_SYSROOT","LD_LIBRARY_PATH"):env.pop(key,None)
  cpu=min(os.sched_getaffinity(0))
  work=D.BASE/"audit-only-work";work.mkdir(exist_ok=False)
  D.save(run/"plan.json",{"runtime":runtime,"original_result":original["result"],
      "source":candidate["source"],"same_original_object":candidate["object"],
      "literal_audit":cfg["literal_audit"],"executed_audit":cfg["executed_audit"],
      "endpoints":cfg["endpoints"],"input_files":snapshot,"limits":D.LIMIT,
      "strict_builds":0,"official_replays":0,"provider_compilations":0,"provider_replays":0})
  state["status"]="RUNNING_IMPORTED_AUDIT";D.save(run/"result.json",state)
  state["imported_audit_invocations"]=1
  row=D.stage(run,"imported-audit",[str(compiler_path),"-j1","-DwarningAsError=true",
      "-Dpp.deepTerms=true","-Dpp.maxSteps=1000000",str(audit)],env,work,cpu)
  state["stages"].append(row)
  if row["status"]!="passed":state["status"]="FAILED_CORRECTED_IMPORTED_AUDIT";return 1
  log=(run/"imported-audit.log").read_text()
  assert "⋯" not in log and "…" not in log
  state["imported_axioms"]=D.axioms(log,cfg["endpoints"])
  assert state["imported_axioms"]==result["build_axioms"]
  assert all(n+" :" in log or n.split(".")[-1]+" :" in log for n in cfg["endpoints"])
  state["complete_type_output_no_ellipsis"]=True
  state["status"]="PASSED_CORRECTED_AUDIT_SAME_ORIGINAL_OBJECT"
 except BaseException as error:
  state["status"]="FAILED_CONTINUATION"
  state["error"]={"type":type(error).__name__,"message":str(error),"traceback":traceback.format_exc()}
  raise
 finally:
  errors=[]
  for path,p in snapshot.items():
   try:D.exact(Path(path).read_bytes(),p)
   except BaseException as error:errors.append({"path":path,"error":str(error)})
  state["terminal_identity_errors"]=errors
  state["input_files_unchanged"]=not errors and bool(snapshot)
  state["same_original_object_unchanged"]=not errors and bool(snapshot) and str(D.LIB/(candidate["module"].replace(".","/")+".olean")) in snapshot
  if errors:state["status"]="FAILED_INPUT_IDENTITY"
  D.save(run/"result.json",state)
  print(json.dumps({k:state[k] for k in ("status","strict_builds","official_replays","imported_audit_invocations","same_original_object_unchanged")}),flush=True)
 return 0 if state["status"]=="PASSED_CORRECTED_AUDIT_SAME_ORIGINAL_OBJECT" else 1
if __name__=="__main__":sys.exit(main())
