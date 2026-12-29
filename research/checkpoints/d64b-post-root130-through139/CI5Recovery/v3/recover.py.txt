#!/usr/bin/env python3
"""Preserve the exact completed CI evidence; never execute Lean or source code."""
from pathlib import Path
import base64,hashlib,io,json,os,sys,time,urllib.request,urllib.error,urllib.parse,zipfile
REPO="taco-jpg/p196-algorithm"
ROOT="research/checkpoints/d64b-ci5-evidence-recover01"
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def same(a,b):
 return all(a[k]==b[k] for k in ("bytes","sha256","git_blob"))
def rawjson(v):
 return (json.dumps(v,ensure_ascii=False,indent=2)+"\n").encode()
def check(b,p):
 assert same(pin(b),p),"identity mismatch"
def request(path,data=None):
 assert path.startswith("/repos/"+REPO+"/")
 token=os.environ["GH_TOKEN"]
 headers={"Authorization":"Bearer "+token,"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"}
 if data is not None:headers["Content-Type"]="application/json"
 req=urllib.request.Request("https://api.github.com"+path,data=None if data is None else json.dumps(data).encode(),headers=headers)
 with urllib.request.build_opener(NoRedirect).open(req,timeout=120) as r:
  b=r.read(8388609);assert len(b)<=8388608,"API JSON too large"
 return json.loads(b)
class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,req,fp,code,msg,headers,newurl):return None
def download(path,limit):
 assert path.startswith("/repos/"+REPO+"/")
 req=urllib.request.Request("https://api.github.com"+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"})
 opener=urllib.request.build_opener(NoRedirect)
 try:
  r=opener.open(req,timeout=120)
 except urllib.error.HTTPError as e:
  if e.code not in (301,302,303,307,308):raise
  loc=e.headers["Location"];u=urllib.parse.urlsplit(loc)
  assert u.scheme=="https" and u.hostname and any(u.hostname==d or u.hostname.endswith("."+d) for d in ("blob.core.windows.net","githubusercontent.com","github.com")),"unexpected download host"
  r=urllib.request.urlopen(urllib.request.Request(loc),timeout=120)
 with r:
  b=r.read(limit+1);assert len(b)<=limit,"download size bound"
 return b
published=[]
def blob(b):
 assert len(b)<=2000000,"blob chunk too large"
 assert len(published)<160,"publication count bound before write"
 q=pin(b)
 value=request("/repos/"+REPO+"/git/blobs",{"content":base64.b64encode(b).decode(),"encoding":"base64"})
 assert value["sha"]==q["git_blob"],"remote blob identity"
 published.append(q);assert len(published)<=160,"publication count bound"
 print("D64B_CI5_RECOVERY_BLOB "+json.dumps(q,separators=(",",":")),flush=True)
 time.sleep(0.9)
 return q
def preserve(b,label):
 parts=[]
 for i in range(0,len(b),1500000):parts.append(blob(b[i:i+1500000]))
 return {"label":label,"pin":pin(b),"parts":parts,"join":"concatenate exact decoded Git blob bytes in this order"}
def main():
 root=Path(ROOT);raw=(root/"input.json").read_bytes();p=json.loads(raw)
 assert p["schema"]=="d64b-ci5-evidence-recovery-input-v1" and p["repository"]==REPO
 assert os.environ["GITHUB_EVENT_NAME"]=="push" and os.environ["GITHUB_REPOSITORY"]==REPO
 assert os.environ["GITHUB_REF"]=="refs/heads/"+p["branch"] and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 check(Path(__file__).read_bytes(),p["script"])
 check(Path(p["workflow_path"]).read_bytes(),p["workflow"])
 release=json.loads((root/"root_release.json").read_bytes())
 assert release["status"]=="PASS_ROOT_EVIDENCE_ONLY_RECOVERY" and release["execution_authorized"] is True
 assert same(release["input"],pin(raw)) and release["compiler_invocations"]==0
 run=request("/repos/"+REPO+"/actions/runs/"+str(p["run_id"]))
 assert run["head_sha"]==p["candidate"] and run["event"]=="push" and run["run_attempt"]==1
 assert run["status"]=="completed" and run["conclusion"]=="failure"
 job=request("/repos/"+REPO+"/actions/jobs/"+str(p["job_id"]))
 assert job["run_id"]==p["run_id"] and job["status"]=="completed"
 art=request("/repos/"+REPO+"/actions/artifacts/"+str(p["artifact_id"]))
 assert art["name"]==p["artifact_name"] and art["size_in_bytes"]==p["artifact_bytes"] and art["digest"]=="sha256:"+p["artifact_sha256"]
 assert art["workflow_run"]["id"]==p["run_id"] and art["workflow_run"]["head_sha"]==p["candidate"] and art["expired"] is False
 archive=download("/repos/"+REPO+"/actions/artifacts/"+str(p["artifact_id"])+"/zip",p["artifact_bytes"])
 assert len(archive)==p["artifact_bytes"] and hashlib.sha256(archive).hexdigest()==p["artifact_sha256"],"artifact ZIP identity"
 saved_archive=preserve(archive,"original_artifact.zip")
 z=zipfile.ZipFile(io.BytesIO(archive));names=z.namelist()
 assert len(names)==len(set(names)) and len(names)<=500
 assert sum(i.file_size for i in z.infolist())<=536870912
 files={}
 for n in names:
  path=Path(n);assert not path.is_absolute() and ".." not in path.parts
  if n.endswith("/"):continue
  info=z.getinfo(n);assert info.file_size<=134217728
  b=z.read(n);assert len(b)==info.file_size
  files[n]=b
 assert "evidence_envelope.json" in files
 env=files["evidence_envelope.json"];e=json.loads(env)
 assert e["case_id"]=="d64b-phase21-split-ci01" and same(e["input"],p["ci_input"])
 assert e["record_count"]==len(e["records"]) and e["new_successful_object_count"]==len(e["new_successful_objects"])
 result=json.loads(files["records/run/result.json"]) if "records/run/result.json" in files else {"status":"NO_FINAL_DRIVER_RESULT","compiler_invocations":None,"runner_exception":json.loads(files["records/runner_exception.json"]) if "records/runner_exception.json" in files else None}
 saved_env=preserve(env,"evidence_envelope.json")
 records={};existing=[];object_files=[]
 original=Path(p["original_archive_path"])
 for name,b in sorted(files.items()):
  if name=="evidence_envelope.json":continue
  if name.startswith("records/control/"):
   rel=name[len("records/control/"):];actual=(original/rel).read_bytes()
   assert actual==b,"original control mismatch"
   existing.append({"path":name,"pin":pin(b),"existing_repo_path":str(original/rel)})
  elif name.startswith("objects/"):
   assert len(b)<4194304
   item=json.loads(b);assert item["module"] in p["fresh_modules"]
   assert same(item["source"],p["new_sources"][item["module"]]) and item["Lean_returncode"]==0 and item["audit_passed"] is True
   object_files.append({"path":name,"record":preserve(b,name),"module":item["module"],"source":item["source"],"object":item["object"],"compressed":item["compressed"],"part":item["part"],"parts":item["parts"]})
  else:
   records[name]={"pin":pin(b),"body":b.decode("utf-8")}
 saved_records=preserve(rawjson({"schema":"d64b-ci5-complete-noncontrol-records-v1","records":records}),"complete_records.json")
 try:
  log=download("/repos/"+REPO+"/actions/jobs/"+str(p["job_id"])+"/logs",134217728)
  saved_log=preserve(log,"original_complete_job.log")
 except Exception as exc:
  saved_log={"status":"JOB_LOG_DOWNLOAD_UNAVAILABLE","type":type(exc).__name__,"code":getattr(exc,"code",None),"complete_compiler_logs_preserved_in_artifact":True}
 logs={n:v["body"] for n,v in records.items() if n.endswith(".log")}
 manifest={"schema":"d64b-ci5-durable-evidence-recovery-manifest-v1","status":"PRESERVED_COMPLETE_EXISTING_EVIDENCE_NO_COMPILER_REPLAY","original_run_id":p["run_id"],"original_job_id":p["job_id"],"candidate":p["candidate"],"artifact_id":p["artifact_id"],"artifact_digest":p["artifact_sha256"],"zip":saved_archive,"envelope":saved_env,"records":saved_records,"existing_controls":existing,"new_object_files":object_files,"job_log":saved_log,"original_result":result,"full_compiler_logs":logs,"recovery_input":pin(raw),"recovery_script":pin(Path(__file__).read_bytes()),"recovery_run_id":os.environ["GITHUB_RUN_ID"],"recovery_commit":os.environ["GITHUB_SHA"],"published_blobs":len(published),"compiler_invocations":0,"source_evaluations":0,"original_evidence_producer_replays":0,"canonical_acceptance":False,"P196_status":"UNRESOLVED"}
 mb=rawjson(manifest);assert len(mb)<2000000
 mp=blob(mb)
 print("D64B_CI5_RECOVERY_MANIFEST "+json.dumps(mp,separators=(",",":")),flush=True)
 print("D64B_CI5_RECOVERY_RESULT "+json.dumps({"status":result["status"],"compiler_invocations":result.get("compiler_invocations"),"failed_module":result.get("failed_module"),"new_objects":e["new_successful_object_count"],"manifest":mp},separators=(",",":")),flush=True)
 return 0
if __name__=="__main__":
 try:sys.exit(main())
 except Exception as exc:
  print("D64B_CI5_RECOVERY_FAILURE "+json.dumps({"type":type(exc).__name__,"code":getattr(exc,"code",None),"published_parts":published,"compiler_invocations":0}),flush=True)
  sys.exit(1)
