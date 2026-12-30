#!/usr/bin/env python3
"""Local custody for unchanged native162 proof gates; no accepted proof rebuild."""
from pathlib import Path
import os,sys,json,hashlib,importlib.util,subprocess,traceback,time
ROOT=Path(__file__).resolve().parent
RUN=ROOT/"run"
os.environ["RUNNER_TEMP"]=str(RUN)
os.environ["P196_PACKET"]=str(ROOT)
os.environ["GITHUB_REPOSITORY"]="taco-jpg/p196-algorithm"
os.environ["LEAN_NUM_THREADS"]="1"
def pin(b):
 return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def exact(b,p):
 assert pin(b)=={k:p[k] for k in ("blob","sha256","bytes")},("identity",p,pin(b))
 return b
def read(n):return json.loads((ROOT/n).read_bytes())
def write(p,v):
 p.parent.mkdir(parents=True,exist_ok=True)
 b=(json.dumps(v,indent=2)+"\n").encode()
 tmp=p.with_name(p.name+".tmp");tmp.write_bytes(b);tmp.replace(p)
driver=ROOT/"native162_driver.py"
assert pin(driver.read_bytes())["blob"]=="26cba655829a0c4b45ae26cd4f9b99f78fc19b7a"
spec=importlib.util.spec_from_file_location("original_native162",driver)
D=importlib.util.module_from_spec(spec);spec.loader.exec_module(D)
def wires(loc,want):
 k=loc["kind"]
 if k=="public_git_utf8_source_blob":
  assert loc["pin"]==want
  return [want]
 if k=="literal_utf8":
  exact(loc["text"].encode(),want);return []
 if k=="existing_archive_descriptor":
  d=json.loads(exact(loc["complete_descriptor_text"].encode(),loc["descriptor_pin"]))
  return [{"blob":p.get("blob",p.get("git_blob_sha1_computed")),"sha256":p["sha256"],"bytes":p["bytes"]} for p in d["compressed_transport"]["parts"]]
 if k=="existing_exporter04_record_segments":return [x["part"] for x in loc["complete_record_locator"]["segments"]]
 if k=="existing_original_encoded_record":
  return [loc["packet"]] if isinstance(loc["packet"],dict) else [x["pin"] for x in loc["resolved_packet"]["literal_parts"]]
 if k in ("existing_gzip_base64_literal_parts","existing_raw_base64_literal_parts"):return [x["pin"] for x in loc["literal_parts"]]
 if k=="existing_native_zlib_json_packet":return [loc["packet"]]
 raise ValueError(k)
def plan():
 cfg=read("native162-inputs.json");authority=read("local-authorities.json")
 exact((ROOT/"native162-inputs.json").read_bytes(),authority["configuration"])
 ledger=read("acceptance-through072.json")
 assert len(ledger["accepted"])==301
 accepted={x["source"]["blob"] for x in ledger["accepted"]}
 assert len(cfg["targets"])==21 and sum(len(x["endpoints"]) for x in cfg["targets"])==46
 assert all(x["source"]["blob"] not in accepted and x["prior_source_invocation_count"]==0 for x in cfg["targets"])
 available={"Std","Lean"}
 for row in cfg["parents"]+cfg["targets"]:
  assert row["module"] not in available
  assert all(x in available or x.startswith("Init.") for x in row["imports"])
  available.add(row["module"])
 discovery=read("existing-provider-matches.json")
 matches={(x["module"],x["kind"]):x for x in discovery["matched"]}
 copied=[];needed={}
 def add(p):
  p={k:p[k] for k in ("blob","sha256","bytes")}
  if p["blob"] in needed:assert needed[p["blob"]]==p
  needed[p["blob"]]=p
 for row in cfg["parents"]:
  for kind in ("source","object"):
   m=matches.get((row["module"],kind))
   if m and m["pin"]==row[kind]:
    exact(Path(m["path"]).read_bytes(),row[kind]);copied.append(m)
   else:
    for p in wires(row["locators"][kind],row[kind]):add(p)
 for row in cfg["targets"]:add(row["source"])
 out={"schema":"p196.local073.exact-local-provider-plan.v1","status":"PASSED","configuration":pin((ROOT/"native162-inputs.json").read_bytes()),"accepted_ledger":pin((ROOT/"acceptance-through072.json").read_bytes()),"copied_original_files":copied,"required_wire":list(needed.values()),"wire_count":len(needed),"wire_bytes":sum(x["bytes"] for x in needed.values()),"provider_pairs":len(cfg["parents"]),"target_count":len(cfg["targets"]),"native_calls":0,"new_object_encodings":0,"route":"LOCAL_EXECUTOR_NOT_GITHUB_ACTIONS"}
 write(ROOT/"local-provider-plan.json",out)
 print(json.dumps({k:out[k] for k in ("status","wire_count","wire_bytes","provider_pairs","target_count")}|{"copied_original_files":len(copied)}))
def runtime():
 r=read("runtime-member-validation.json");assert r["status"]=="PASSED" and not r["failures"]
 old=read("original070-runtime.json");base=Path("/workspace/shared/p196-d13-recovery644/runtime")
 comp=base/"lean4/bin/lean";checker=base/"checker/.lake/build/bin/lean4checker"
 actual={}
 for label,path in (("compiler",comp),("checker",checker)):
  b=path.read_bytes();assert len(b)==old[label]["bytes"] and hashlib.sha256(b).hexdigest()==old[label]["sha256"]
  actual[label]={"path":str(path),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
 ver=subprocess.check_output([str(comp),"--version"],text=True).strip();assert ver==old["compiler_version"]
 out={"schema":"p196.local073.matched-original-tool-members.v1","status":"PASSED","execution_environment":"local executor; not GitHub Actions","toolchain":old["toolchain"],"checker_revision":old["checker_revision"],"original_runtime_receipt":pin((ROOT/"original070-runtime.json").read_bytes()),"original_manifest":old["original_manifest"],"local_member_validation":pin((ROOT/"runtime-member-validation.json").read_bytes()),"verified_local_members":r["checked_members"],"compiler_version":ver,"tool_builds":0,"provider_compilations":0,"provider_replays":0,**actual}
 write(D.OUT/"runtime.json",out)
 print(json.dumps({"runtime":out["status"],"verified_local_members":out["verified_local_members"]}))
def materialize():
 cfg=read("native162-inputs.json");pl=read("local-provider-plan.json")
 exact((ROOT/"native162-inputs.json").read_bytes(),pl["configuration"])
 assert not (D.OUT/"materialization.json").exists()
 D.CACHE.mkdir(parents=True,exist_ok=True)
 for p in pl["required_wire"]:exact((D.CACHE/p["blob"]).read_bytes(),p)
 matches={(x["module"],x["kind"]):x for x in pl["copied_original_files"]}
 state={"schema":"p196.local073.exact-provider-materialization.v1","status":"RUNNING","configuration":pl["configuration"],"local_provider_plan":pin((ROOT/"local-provider-plan.json").read_bytes()),"rows":[],"provider_compilations":0,"provider_replays":0,"new_object_encodings":0,"copied_original_files":0,"source_decodes":0,"object_decodes":0,"completed_modules":[],"copied_sources":[]}
 D.save(D.OUT/"materialization.json",state)
 try:
  seen=set()
  for row in cfg["parents"]:
   assert all(x in seen or x in ("Std","Lean") or x.startswith("Init.") for x in row["imports"])
   rel=row["module"].replace(".","/")
   for kind,directory,suffix in (("source",D.SOURCES,".lean"),("object",D.LIB,".olean")):
    m=matches.get((row["module"],kind))
    if m:
     raw=exact(Path(m["path"]).read_bytes(),row[kind]);state["copied_original_files"]+=1;state["copied_sources"].append(m)
    else:
     raw=D.restore(row["locators"][kind],row[kind])
     if row["locators"][kind]["kind"] not in ("public_git_utf8_source_blob","literal_utf8"):state[kind+"_decodes"]+=1
    D.write_exact(directory/(rel+suffix),raw,row[kind])
    if kind=="source":assert D.imports(raw.decode())==row["imports"]
   state["rows"].append({k:row[k] for k in ("module","source","object","imports")});state["completed_modules"].append(row["module"]);seen.add(row["module"]);D.save(D.OUT/"materialization.json",state)
  state["status"]="PASSED"
 except BaseException as error:
  state.update(status="FAILED",error={"type":type(error).__name__,"message":str(error),"traceback":traceback.format_exc()})
  raise
 finally:D.save(D.OUT/"materialization.json",state)
 print(json.dumps({"materialization":state["status"],"pairs":len(state["rows"]),"copied_original_files":state["copied_original_files"],"proof_invocations":0}))
def run():
 cfg=read("native162-inputs.json");authority=read("local-authorities.json")
 exact((ROOT/"native162-inputs.json").read_bytes(),authority["configuration"])
 assert read("local-provider-plan.json")["status"]=="PASSED"
 lease=ROOT/"native073-started.json"
 with lease.open("x") as f:json.dump({"schema":"p196.local073.first-native-local-lease.v1","configuration":authority["configuration"],"source_commit":authority["source_commit"],"execution_environment":"local executor","pid":os.getpid(),"started_unix":time.time(),"targets":[x["source"] for x in cfg["targets"]]},f,indent=2)
 results=[]
 for t in cfg["targets"]:
  cp=subprocess.run([sys.executable,str(driver),"target",t["key"]],env=dict(os.environ),check=False)
  p=D.OUT/t["key"]/"result.json";r=json.loads(p.read_bytes()) if p.exists() else {"status":"UNSTARTED"}
  results.append({"key":t["key"],"status":r["status"],"driver_exit":cp.returncode,"result":pin(p.read_bytes()) if p.exists() else None})
  write(ROOT/"native073-progress.json",{"schema":"p196.local073.progress.v1","results":results})
  print(json.dumps(results[-1]),flush=True)
 write(ROOT/"native073-complete.json",{"schema":"p196.local073.complete.v1","status":"PASSED" if all(x["status"]=="PASSED" for x in results) else "INCOMPLETE_OR_FAILED","results":results,"native_provider_calls":0,"execution_environment":"local executor"})
def export():
 cfg=read("native162-inputs.json");authority=read("local-authorities.json")
 spec=importlib.util.spec_from_file_location("original_export073",ROOT/"hosted071_export.py");E=importlib.util.module_from_spec(spec);spec.loader.exec_module(E)
 E.R=RUN/"p196-hosted073-export"
 E.R.mkdir(parents=True,exist_ok=True)
 E.write_once(E.R/"local073-source-commit.json",E.json_bytes({"commit":authority["source_commit"],"config":pin((ROOT/"native162-inputs.json").read_bytes()),"execution_environment":"LOCAL_EXECUTOR_NOT_GITHUB_ACTIONS","local_lease":pin((ROOT/"native073-started.json").read_bytes())}))
 report=E.verify("073",False)
 print(json.dumps(report))
if __name__=="__main__":
 {"plan":plan,"runtime":runtime,"materialize":materialize,"run":run,"export":export}[sys.argv[1]]()
