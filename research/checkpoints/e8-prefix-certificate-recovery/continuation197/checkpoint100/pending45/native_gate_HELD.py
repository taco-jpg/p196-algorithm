from pathlib import Path
import argparse, fcntl, importlib.util, json, math, os, re, time
def main():
 ap=argparse.ArgumentParser();ap.add_argument("--root",required=True);a=ap.parse_args();root=Path(a.root).resolve();ctl=root/"controls"
 c=json.loads((ctl/"CONTROL.json").read_bytes())
 spec=importlib.util.spec_from_file_location("root197_original_stage_helpers",ctl/"strict_original01.py")
 g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
 for name,p in c["files"].items():assert g.pin(ctl/name)==p
 lock=(root/"native.lock").open("a");fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 with (root/"evidence/NATIVE_ENTRY_EXCLUSIVE").open("x") as f:f.write("Original45; no automatic reentry\n")
 bound=json.loads((root/"evidence/preentry/ACTIVATION_BOUND.json").read_bytes());assert bound["status"]=="EXACT_ACTIVATION_BOUND_NO_NATIVE_ENTRY"
 restore=json.loads((root/"evidence/PROVIDERS_RESTORED.json").read_bytes());assert restore["status"]=="EXACT_ACCEPTED_OBJECT_COPY_ONLY" and restore["provider_count"]==167
 rt=json.loads((root/"evidence/RUNTIME_COPY_AUTHORITY.json").read_bytes());assert rt["status"]=="PASSED"
 lean=Path(rt["compiler"]["path"]);checker=Path(rt["checker"]["path"])
 assert g.pin(lean)["sha256"]==c["runtime"]["lean_sha256"] and g.pin(checker)["sha256"]==c["runtime"]["checker_sha256"]
 prior=c["original_budget"];start=json.loads((root/"evidence/PREPARATION_START.json").read_bytes())["monotonic"]
 assert prior["original_seconds"]==19800 and prior["next_remaining_seconds"]==None
 deadline=start+prior["next_remaining_seconds"]
 providers=[{"module":x["module"],"source":x["source"],"object":x["object"],"path":str(root/"providers/objects"/(x["module"].replace(".","/")+".olean"))} for x in restore["providers"]]
 result={"schema":"root197-remote-native45-result-v1","status":"RUNNING","head":bound["head"],"run_id":bound["run_id"],"run_attempt":1,"control":g.pin(ctl/"CONTROL.json"),"budget_prior":prior,"cases":[],"provider_compile_calls":0,"provider_replay_calls":0,"P196":"OPEN"}
 def budget():
  elapsed=time.monotonic()-start;debit=math.ceil(prior["next_debit_seconds"]+elapsed)
  return {**prior,"next_debit_seconds":debit,"next_remaining_seconds":19800-debit,"known_measured_subtotal_seconds":prior["known_measured_subtotal_seconds"]+elapsed,"cumulative_actual_elapsed_seconds":None,"previous_run_id":bound["run_id"],"previous_local_case":None,"previous_original_result":None}
 try:
  for x in c["cases"]:
   g.need(deadline-time.monotonic()>=3780,"BUDGET_STOP_BEFORE_NEW_CASE")
   case=root/"cases"/x["id"];module=x["module"];g.ROOT=case;records=[]
   src=case/"sources"/x["source_file"];aud=case/"audits"/x["audit_file"]
   assert g.pin(src)==x["source"] and g.pin(aud)==x["audit"]
   assert not (case/"evidence/ENTRY_INTENT.json").exists()
   for p in providers:
    source=Path(p["path"]);assert g.pin(source)==p["object"]
    dest=case/"objects"/(p["module"].replace(".","/")+".olean");dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists();os.link(source,dest)
   target=case/"objects"/(module+".olean");assert not target.exists()
   intent={"status":"ENTRY_INTENT_NO_AUTOMATIC_REENTRY","module":module,"case":g.pin(case/"CASE.json"),"source":x["source"],"audit":x["audit"],"providers":providers,"provider_compile_calls":0,"provider_replay_calls":0,"budget":budget(),"control":g.pin(ctl/"CONTROL.json"),"runtime":g.pin(root/"evidence/RUNTIME_COPY_AUTHORITY.json")}
   g.save(case/"evidence/ENTRY_INTENT.json",intent)
   row={"id":x["id"],"module":module,"source":x["source"],"audit":x["audit"],"case":g.pin(case/"CASE.json"),"status":"NOT_ACCEPTED","stages":records,"provider_count":len(providers),"provider_compile_calls":0,"provider_replay_calls":0,"budget_prior":budget(),"P196":"OPEN"}
   folder=case/"evidence"/module;env=g.child_env({"lean":{"path":str(lean)}})
   try:
    rec=g.stage(folder,"strict-build",[str(lean),"-j1","-s131072","-Dprofiler=true","-Dprofiler.threshold=100","-DElab.async=false","-o",str(target),module+".lean"],env,deadline);records.append(rec);g.need(rec["status"]=="PASS","Strict compilation failed")
    obj=g.pin(target);row["object"]=obj;g.need("sorryAx" not in (folder/"strict-build.log").read_text(),"Unjustified proof dependency")
    rec=g.stage(folder,"official-same-object-replay",[str(checker),"-v",module],env,deadline);records.append(rec);g.need(rec["status"]=="PASS","Official same-object replay failed");g.need(g.pin(target)==obj,"Object changed")
    rec=g.stage(folder,"imported-full-type-axiom-audit",[str(lean),"-j1","-s131072",str(aud)],env,deadline);records.append(rec);g.need(rec["status"]=="PASS","Full imported audit failed");g.need(g.pin(target)==obj,"Object changed")
    output=(folder/"imported-full-type-axiom-audit.log").read_text();g.need("sorryAx" not in output,"Unjustified proof dependency");found={}
    for name,body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",output,re.S):
     names=sorted(z.strip() for z in body.split(",") if z.strip());g.need(set(names)<={"Classical.choice","Quot.sound","propext"},"Unapproved axiom");found[name]=names
    for name in re.findall(r"\'([^\']+)\' does not depend on any axioms",output):
     g.need(name not in found or found[name]==[],"Conflicting axiom reports");found[name]=[]
    for name in x["endpoints"]:g.need(name in found,"Missing endpoint axioms "+name);g.need(name.split(".")[-1] in aud.read_text(),"Missing full type audit")
    row.update(status="PASS_STRICT_REPLAY_FULL_AUDIT",endpoint_axioms={n:found[n] for n in x["endpoints"]});target.chmod(0o444)
    providers.append({"module":module,"source":x["source"],"object":obj,"path":str(target),"accepted_in_this_original_run":True})
   except BaseException as err:
    row.update(status="STOPPED_NO_ACCEPTANCE",error_type=type(err).__name__,error=str(err))
    for name in ("strict-build","official-same-object-replay","imported-full-type-axiom-audit"):
     p=folder/(name+".json")
     if p.exists() and not any(r["stage"]==name for r in records):records.append(json.loads(p.read_bytes()))
   finally:
    row["budget_after"]=budget();g.save(case/"evidence/RESULT.json",row);row["result_pin"]=g.pin(case/"evidence/RESULT.json");result["cases"].append(row)
    g.save(root/"evidence/RESULT.json",{**result,"budget_after":budget()})
   print(json.dumps({"module":module,"status":row["status"],"object":row.get("object"),"error":row.get("error")}),flush=True)
   if row["status"]!="PASS_STRICT_REPLAY_FULL_AUDIT":continue
  result["status"]="PASS_ALL_ORIGINAL_CASES" if all(row["status"]=="PASS_STRICT_REPLAY_FULL_AUDIT" for row in result["cases"]) else "COMPLETED_WITH_ORIGINAL_FAILURES"
 except BaseException as err:
  result.update(status="STOPPED_WITH_EXACT_CASE_RESULTS",error_type=type(err).__name__,error=str(err))
 finally:
  result.update(budget_after=budget(),elapsed_from_preparation_seconds=time.monotonic()-start)
  g.save(root/"evidence/RESULT.json",result)
 print(json.dumps({"status":result["status"],"accepted":[x["module"] for x in result["cases"] if x["status"]=="PASS_STRICT_REPLAY_FULL_AUDIT"],"budget_remaining":result["budget_after"]["next_remaining_seconds"]}),flush=True)
 if result["status"]!="PASS_ALL_ORIGINAL_CASES":raise SystemExit(1)
if __name__=="__main__":main()
