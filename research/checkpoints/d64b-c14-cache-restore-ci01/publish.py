#!/usr/bin/env python3
"""Publish exact completed evidence as immutable Git blobs; never execute proof sources."""
from pathlib import Path
import argparse,base64,gzip,io,json,os,sys,time,urllib.request,urllib.error
from preflight import CASE,identity,exact,same_pin,safe,module_path
REPO="taco-jpg/p196-algorithm"
LIMIT=512
published=[]
class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,req,fp,code,msg,headers,newurl):return None
def rawjson(value):
 return (json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode()
def blob(data):
 assert len(data)<=2000000 and len(published)<LIMIT
 p=identity(data)
 req=urllib.request.Request("https://api.github.com/repos/"+REPO+"/git/blobs",data=json.dumps({"content":base64.b64encode(data).decode(),"encoding":"base64"}).encode(),headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","Content-Type":"application/json","X-GitHub-Api-Version":"2022-11-28"})
 with urllib.request.build_opener(NoRedirect).open(req,timeout=120) as response:
  b=response.read(8388609);assert len(b)<=8388608
  value=json.loads(b)
 assert value["sha"]==p["git_blob"]
 published.append(p)
 print("D64B_C14_CACHE_CI01_DURABLE_BLOB "+json.dumps(p,separators=(",",":")),flush=True)
 time.sleep(0.9)
 return p
def preserve(data,label):
 return {"label":label,"pin":identity(data),"parts":[blob(data[i:i+1500000]) for i in range(0,len(data),1500000)],"join":"concatenate exact decoded Git blob bytes in this order"}
def main():
 a=argparse.ArgumentParser();a.add_argument("--bundle",required=True);a.add_argument("--work",required=True);args=a.parse_args()
 bundle=Path(args.bundle).resolve();work=Path(args.work).resolve();evidence=work/"evidence"
 assert os.environ["GITHUB_REPOSITORY"]==REPO and os.environ["GITHUB_EVENT_NAME"]=="push" and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 raw=(bundle/"ci_input.json").read_bytes();p=json.loads(raw)
 assert p["case_id"]==CASE and os.environ["GITHUB_REF"]=="refs/heads/"+p["branch"]
 exact(Path(__file__).read_bytes(),p["controls"]["publish.py"])
 release=json.loads((bundle/"root_ci_release.json").read_bytes())
 assert release["execution_authorized"] is True and same_pin(release["input"],identity(raw))
 assert evidence.is_dir()
 paths=sorted(x for x in evidence.rglob("*") if x.is_file())
 assert len(paths)<=500 and sum(x.stat().st_size for x in paths)<=536870912
 records={};objects=[];existing=[];saved_envelope=None
 for path in paths:
  rel=path.relative_to(evidence).as_posix();assert ".." not in Path(rel).parts
  if rel in ("durable_manifest.json","durable_manifest_pointer.json"):continue
  assert path.stat().st_size<=134217728
  data=path.read_bytes()
  if rel.startswith("records/control/"):
   source=safe(bundle,rel[len("records/control/"):]);assert source.read_bytes()==data
   existing.append({"path":rel,"pin":identity(data),"existing_repo_path":str(source.relative_to(bundle.parents[2]))})
  elif rel=="evidence_envelope.json":
   saved_envelope=preserve(data,rel)
  elif rel.startswith("objects/") or rel.startswith("quarantined/"):
   item=json.loads(data)
   assert item["module"] in p["fresh_modules"] and same_pin(item["source"],p["sources"][item["module"]]["pin"])
   assert item["Lean_returncode"]==0 and (item["audit_passed"] is True or rel.startswith("quarantined/"))
   assert item["new_mathematical_credit"]==0 and same_pin(item["prior_object"],p["prior_outputs"][item["module"]])
   if item["audit_passed"] is True:assert item["matches_prior_object"] is True and same_pin(item["object"],item["prior_object"])
   objects.append({"path":rel,"record":preserve(data,rel),"module":item["module"],"source":item["source"],"object":item["object"],"compressed":item["compressed"],"part":item["part"],"parts":item["parts"],"audit_passed":item["audit_passed"],"dependency_rebuild":item["dependency_rebuild"],"prior_object":item["prior_object"],"matches_prior_object":item["matches_prior_object"],"new_mathematical_credit":0})
  else:
   records[rel]={"pin":identity(data),"body":data.decode("utf-8")}
 for path in sorted((work/"run").glob("*")):
  assert path.is_file() and path.suffix in (".json",".log") and path.stat().st_size<=134217728
  name="records/run/"+path.name;data=path.read_bytes();row={"pin":identity(data),"body":data.decode("utf-8")}
  if name in records:assert records[name]==row
  else:records[name]=row
 saved_records=preserve(rawjson({"schema":"d64b-c14-cache-ci01-complete-noncontrol-records-v1","records":records}),"complete_records.json")
 result=json.loads(records["records/run/result.json"]["body"]) if "records/run/result.json" in records else {"status":"NO_FINAL_DRIVER_RESULT"}
 raw_outputs=[]
 rawroot=work/"raw_outputs"
 if rawroot.is_dir():
  for module in p["fresh_modules"]:
   path=safe(rawroot,module_path(module,".olean"))
   if not path.is_file():continue
   assert path.stat().st_size<=134217728
   data=path.read_bytes();index=p["order"].index(module)+1
   rawname="records/run/"+str(index).zfill(3)+"_"+module+"_raw_result.json"
   assert rawname in records
   rawresult=json.loads(records[rawname]["body"]);exact(data,rawresult["output"])
   pieces=[x for x in objects if x["module"]==module]
   complete=bool(pieces) and len(pieces)==pieces[0]["parts"] and sorted(x["part"] for x in pieces)==list(range(1,pieces[0]["parts"]+1))
   if complete:
    raw_outputs.append({"module":module,"object":identity(data),"body_preserved_in_object_parts":True})
   else:
    out=io.BytesIO()
    with gzip.GzipFile(filename="",mode="wb",fileobj=out,mtime=0,compresslevel=9) as g:g.write(data)
    raw_outputs.append({"module":module,"source":p["sources"][module]["pin"],"object":identity(data),"encoding":"gzip-mtime0","compressed":preserve(out.getvalue(),module+".olean.gz"),"audit_acceptance":False,"reason":"Fallback preserves raw compiler output only; this is not an axiom audit."})
 logs={name:row["body"] for name,row in records.items() if name.endswith(".log")}
 manifest={"schema":"d64b-c14-cache-ci01-durable-evidence-manifest-v1","case_id":CASE,"status":"EXACT_EVIDENCE_PRESERVED","candidate":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"input":identity(raw),"publisher":identity(Path(__file__).read_bytes()),"envelope":saved_envelope,"records":saved_records,"existing_controls":existing,"object_files":objects,"raw_output_preservation":raw_outputs,"result":result,"full_compiler_logs":logs,"blob_creates_before_manifest":len(published),"compiler_invocations_by_publisher":0,"source_evaluations":0,"new_mathematical_credit":0,"canonical_acceptance":False,"P196_status":"UNRESOLVED"}
 data=rawjson(manifest);assert len(data)<2000000
 q=blob(data)
 (evidence/"durable_manifest.json").write_bytes(data)
 (evidence/"durable_manifest_pointer.json").write_bytes(rawjson(q))
 print("D64B_C14_CACHE_CI01_DURABLE_MANIFEST "+json.dumps(q,separators=(",",":")),flush=True)
 print("D64B_C14_CACHE_CI01_RESULT "+json.dumps({"status":result["status"],"compiler_invocations":result.get("compiler_invocations"),"failed_module":result.get("failed_module"),"manifest":q},separators=(",",":")),flush=True)
 return 0
if __name__=="__main__":
 try:sys.exit(main())
 except Exception as exc:
  print("D64B_C14_CACHE_CI01_PUBLICATION_FAILURE "+json.dumps({"type":type(exc).__name__,"code":getattr(exc,"code",None),"published_parts":published,"compiler_invocations":0}),flush=True)
  sys.exit(1)
