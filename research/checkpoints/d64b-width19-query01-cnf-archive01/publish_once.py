#!/usr/bin/env python3
"""Preserve an exact existing artifact. No query, solver, compiler, or reference mutation."""
from pathlib import Path, PurePosixPath
import argparse, base64, hashlib, json, os, re, resource, signal, stat, sys, time
import urllib.request, urllib.error, urllib.parse, zipfile

CASE="d64b-width19-query01-cnf-archive01"
REPO="taco-jpg/p196-algorithm"

class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,req,fp,code,msg,headers,newurl):return None

def identity(data):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
         "sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data)}

def exact(data,pin):
 q=identity(data)
 assert all(q[k]==pin[k] for k in ("git_blob","sha256","bytes")),"identity mismatch"
 return q

def rawjson(value):
 return (json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode()

def once(path,data):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open("xb") as out:out.write(data);out.flush();os.fsync(out.fileno())

def record(path,value):
 once(path,rawjson(value))

def checked_path(root,name):
 assert re.fullmatch(r"[A-Za-z0-9._/-]+",name),"unsafe local filename"
 rel=PurePosixPath(name)
 assert not rel.is_absolute() and all(x not in ("",".","..") for x in name.split("/")),"unsafe local path"
 p=root.joinpath(*rel.parts)
 p.resolve().relative_to(root.resolve())
 assert not p.is_symlink(),"symlink path"
 return p

def file_identity(path):
 size=path.stat().st_size
 a=hashlib.sha1(b"blob "+str(size).encode()+b"\0");b=hashlib.sha256();seen=0
 with path.open("rb") as f:
  while True:
   data=f.read(1048576)
   if not data:break
   seen+=len(data);a.update(data);b.update(data)
 assert seen==size,"file changed during hashing"
 return {"git_blob":a.hexdigest(),"sha256":b.hexdigest(),"bytes":size}

def same_pin(a,b):
 return all(a[k]==b[k] for k in ("git_blob","sha256","bytes"))

def timed_out(signum,frame):
 raise TimeoutError("bounded preservation wall limit")

def context(bundle,work,program):
 assert sys.version_info>=(3,11),"Python3.11+ required"
 assert os.environ.get("GITHUB_REPOSITORY")==REPO
 assert os.environ.get("GITHUB_EVENT_NAME")=="push"
 assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"
 assert os.environ.get("GITHUB_JOB")=="preserve-cnf"
 assert re.fullmatch(r"[0-9a-f]{40}",os.environ.get("GITHUB_SHA",""))
 assert re.fullmatch(r"[1-9][0-9]*",os.environ.get("GITHUB_RUN_ID",""))
 assert os.environ.get("GITHUB_REF")=="refs/heads/research/"+CASE
 runtime=Path(os.environ["RUNNER_TEMP"]).resolve()
 work.relative_to(runtime);assert work!=runtime and not work.is_symlink()
 raw=(bundle/"archive_input.json").read_bytes();p=json.loads(raw)
 assert p["schema"]=="d64b-width19-query01-cnf-archive-input-v1"
 assert p["case_id"]==CASE and p["repository"]==REPO
 assert p["branch"]=="research/"+CASE and p["root_release_file"]=="root_archive_release.json"
 workspace=Path(os.environ["GITHUB_WORKSPACE"]).resolve()
 assert bundle==workspace/p["archive_path"]
 exact(checked_path(workspace,p["workflow_path"]).read_bytes(),p["controls"]["workflow.yml.txt"])
 assert p["artifact"]=={
  "id":17980806068,"name":"d64b-first228-w19-phase41-52120406480","bytes":40737860,
  "sha256":"c003ef2ae3a50b3de7ae08e651730d2b3ba90bed862ee7a9abb86ae810cbc8d4",
  "api_path":"/repos/taco-jpg/p196-algorithm/actions/artifacts/17980806068/zip",
  "expected_member":"predicate.cnf","metadata_is_historical":True,"fresh_release_required":True}
 assert p["cnf"]=={"bytes":40383512,"sha256":"6e7e6aa154988f06f850060d197023f3c1c8024e9215f4f37c96742736412798",
                  "git_blob":"ff4d8c47f6282f07b27d73817f9399c586d08a05"}
 assert p["request_budget"]=={"artifact_api_gets":1,"signed_binary_gets":1,"original_joblog_gets":0,
  "original_artifact_metadata_gets":0,"solver_calls":0,"query_builds":0,"compiler_calls":0,
  "ref_mutations":0,"retries":0,"fallbacks":0}
 assert p["limits"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,
  "http_timeout_seconds":60,"max_archive_bytes":67108864,"max_zip_members":128,
  "max_total_uncompressed_bytes":67108864,"max_zip_member_bytes":67108864,
  "max_metadata_bytes":2097152,"max_work_bytes":134217728,"chunk_bytes":1048576,
  "max_container_bytes":2000000,"max_api_response_bytes":4194304,"max_blob_creates":84,"max_blob_readbacks":84}
 assert p["expected_raw_part_counts"]=={"artifact.zip":39,"predicate.cnf":39}
 for name,pin in p["controls"].items():exact(checked_path(bundle,name).read_bytes(),pin)
 exact(Path(__file__).read_bytes(),p["controls"][program])
 release_raw=(bundle/"root_archive_release.json").read_bytes();release=json.loads(release_raw)
 assert release["status"].startswith("PASS") and release["execution_authorized"] is True
 assert release["case_id"]==CASE and release["branch"]==p["branch"] and release["repository"]==REPO
 exact(raw,release["input"])
 assert release["controls"]==p["controls"] and release["artifact"]==p["artifact"] and release["cnf"]==p["cnf"]
 assert release["request_budget"]==p["request_budget"] and release["limits"]==p["limits"]
 assert release["sole_parent"]==p["sole_parent"] and release["sole_parent_tree"]==p["sole_parent_tree"]
 assert release["prior_original_artifact_downloads"]==0
 assert release["publisher_blob_writes_authorized"] is True and release["ref_mutations"]==0
 old=json.loads((bundle/"query_outcome.json").read_bytes())
 kept=json.loads((bundle/"query_retention.json").read_bytes())
 exact((bundle/"query_outcome.json").read_bytes(),p["source_query"]["outcome"])
 exact((bundle/"query_retention.json").read_bytes(),p["source_query"]["retention"])
 assert old["candidate"]==kept["candidate"]==p["source_query"]["candidate"]==p["sole_parent"]
 assert old["tree"]==p["sole_parent_tree"]
 assert old["run_id"]==kept["run_id"]==p["source_query"]["run_id"]==52120406480
 assert old["job_id"]==kept["job_id"]==p["source_query"]["job_id"]==161163711312
 assert old["status"]=="OBSERVED_UNSAT_NOT_LEAN_EXCLUSION_CONSUMED_NO_REPLAY"
 assert old["run_attempt"]==1 and old["worker"]["solve_calls"]==1
 assert same_pin(old["cnf"],p["cnf"]) and same_pin(kept["artifact_only_files"]["predicate.cnf"],p["cnf"])
 assert kept["artifact_downloads"]==0 and kept["record_count"]==26
 assert same_pin(kept["envelope"],p["source_query"]["envelope"])
 assert kept["artifact"]["id"]==p["artifact"]["id"] and kept["artifact"]["size_in_bytes"]==p["artifact"]["bytes"]
 assert kept["artifact"]["digest"]=="sha256:"+p["artifact"]["sha256"]
 resource.setrlimit(resource.RLIMIT_AS,(p["limits"]["memory_bytes"],p["limits"]["memory_bytes"]))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1201))
 signal.signal(signal.SIGALRM,timed_out);signal.alarm(1200)
 meta={k:os.environ[k] for k in ("GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_REF","GITHUB_JOB")}
 return p,raw,release_raw,meta

def main():
 a=argparse.ArgumentParser();a.add_argument("--bundle",required=True);a.add_argument("--work",required=True)
 x=a.parse_args();bundle=Path(x.bundle).resolve();work=Path(x.work).resolve()
 p,raw,release,meta=context(bundle,work,"publish_once.py")
 assert work.is_dir() and not work.is_symlink(),"no artifact preservation evidence"
 output=work/"publication";assert not output.exists(),"publication already attempted"
 output.mkdir()
 logpath=output/"attempts.jsonl";created=[];readbacks=0
 token=os.environ["GH_TOKEN"];assert token,"missing token"
 opener=urllib.request.build_opener(NoRedirect)
 def journal(row):
  with logpath.open("ab") as f:f.write(rawjson(row).replace(b"\n",b"")+b"\n");f.flush();os.fsync(f.fileno())
 def blob(data,label):
  nonlocal readbacks
  assert len(data)<=p["limits"]["max_container_bytes"] and len(created)<p["limits"]["max_blob_creates"]
  pin=identity(data);attempt=len(created)+1
  journal({"stage":"BEFORE_CREATE_NO_RETRY","number":attempt,"label":label,"pin":pin})
  req=urllib.request.Request("https://api.github.com/repos/"+REPO+"/git/blobs",
    data=json.dumps({"encoding":"base64","content":base64.b64encode(data).decode()}).encode(),
    headers={"Authorization":"Bearer "+token,"Accept":"application/vnd.github+json","Content-Type":"application/json",
             "X-GitHub-Api-Version":"2022-11-28","User-Agent":CASE})
  with opener.open(req,timeout=60) as r:
   assert r.status==201
   response=r.read(p["limits"]["max_api_response_bytes"]+1)
  assert len(response)<=p["limits"]["max_api_response_bytes"]
  answer=json.loads(response);assert answer["sha"]==pin["git_blob"]
  created.append({"label":label,"pin":pin})
  journal({"stage":"CREATED_READBACK_PENDING","number":attempt,"label":label,"pin":pin})
  assert readbacks<p["limits"]["max_blob_readbacks"];readbacks+=1
  req=urllib.request.Request("https://api.github.com/repos/"+REPO+"/git/blobs/"+pin["git_blob"],
    headers={"Authorization":"Bearer "+token,"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","User-Agent":CASE})
  with opener.open(req,timeout=60) as r:
   assert r.status==200
   response=r.read(p["limits"]["max_api_response_bytes"]+1)
  assert len(response)<=p["limits"]["max_api_response_bytes"]
  answer=json.loads(response);assert answer["sha"]==pin["git_blob"] and answer["encoding"]=="base64"
  restored=base64.b64decode("".join(answer["content"].split()),validate=True)
  assert restored==data;exact(restored,pin)
  journal({"stage":"FULL_READBACK_EXACT","number":attempt,"label":label,"pin":pin})
  print("D64B_CNF_ARCHIVE_DURABLE_BLOB "+json.dumps({"label":label,"pin":pin},separators=(",",":")),flush=True)
  time.sleep(0.1)
  return pin
 status={"schema":"d64b-cnf-archive-publication-result-v1","case_id":CASE,"status":"STARTED",
  "ci":meta,"input":identity(raw),"root_release":identity(release),"original_artifact_gets_by_publisher":0,
  "original_joblog_gets":0,"query_builds":0,"solver_calls":0,"compiler_calls":0,"ref_mutations":0,"retries":0}
 code=1;started=time.monotonic()
 try:
  records={}
  for name in ("invoked.json","download_intent.json","zip_inventory.json","result.json"):
   path=work/name
   if path.exists():
    assert path.is_file() and not path.is_symlink() and path.stat().st_size<=p["limits"]["max_metadata_bytes"]
    data=path.read_bytes();records[name]={"encoding":"utf-8","pin":identity(data),"body":data.decode("utf-8")}
  assert "invoked.json" in records
  invocation=json.loads(records["invoked.json"]["body"])
  assert invocation["case_id"]==CASE and invocation["ci"]==meta
  assert same_pin(invocation["input"],identity(raw)) and same_pin(invocation["root_release"],identity(release))
  result=json.loads(records["result.json"]["body"]) if "result.json" in records else {"status":"MISSING_FINAL_ARCHIVE_RESULT"}
  complete=result.get("status")=="PASS_EXACT_ZIP_AND_CNF_BYTE_PRESERVATION"
  for name in ("archive_input.json","root_archive_release.json","archive_once.py","publish_once.py","workflow.yml.txt","query_outcome.json","query_retention.json","README.md","root_release_contract.json"):
   data=checked_path(bundle,name).read_bytes()
   assert len(data)<=p["limits"]["max_metadata_bytes"]
   records["input/"+name]={"encoding":"utf-8","pin":identity(data),"body":data.decode("utf-8")}
  verified={}
  if complete:
   assert result["artifact_api_gets"]==1 and result["signed_binary_gets"]==1
   assert result["original_joblog_gets"]==result["queries"]==result["compiler_calls"]==result["ref_mutations"]==result["retries"]==0
   for name,key in (("artifact.zip","zip"),("predicate.cnf","cnf")):
    path=work/name;assert path.is_file() and not path.is_symlink()
    pin=file_identity(path)
    assert same_pin(pin,result[key]),"post-download bytes changed"
    if key=="zip":assert pin["bytes"]==p["artifact"]["bytes"] and pin["sha256"]==p["artifact"]["sha256"]
    else:assert same_pin(pin,p["cnf"])
    verified[name]=pin
   assert sum(v["bytes"] for v in verified.values())<p["limits"]["max_work_bytes"]
  intent={"schema":"d64b-cnf-archive-publication-intent-v1","case_id":CASE,"ci":meta,"input":identity(raw),
    "root_release":identity(release),"status_to_preserve":result["status"],"verified_files":verified,
    "limits":p["limits"],"source_artifact":p["artifact"],"new_math_credit":0,"retries":0,"ref_mutations":0}
  intent_data=rawjson(intent);record(output/"intent.json",intent)
  intent_pin=blob(intent_data,"publication_intent.json")
  saved={}
  for name,whole in verified.items():
   path=work/name;parts=[];offset=0;number=0
   with path.open("rb") as f:
    while True:
     data=f.read(p["limits"]["chunk_bytes"])
     if not data:break
     number+=1
     item={"schema":"d64b-exact-binary-byte-part-v1","case_id":CASE,"file":name,
       "source_artifact_id":p["artifact"]["id"],"whole":whole,"part":number,
       "parts":p["expected_raw_part_counts"][name],"offset":offset,"raw":identity(data),
       "encoding":"base64","data":base64.b64encode(data).decode()}
     assert base64.b64decode(item["data"],validate=True)==data
     payload=rawjson(item);assert len(payload)<=p["limits"]["max_container_bytes"]
     q=blob(payload,name+"/part"+str(number).zfill(3)+".json")
     parts.append({"part":number,"offset":offset,"raw":item["raw"],"container":q,"encoding":"base64"})
     offset+=len(data)
   assert offset==whole["bytes"] and number==p["expected_raw_part_counts"][name]
   assert same_pin(file_identity(path),whole)
   saved[name]={"pin":whole,"parts":parts,"restoration":p["publication"]["decode_validation"]}
  evidence={"schema":"d64b-cnf-archive-complete-small-records-v1","case_id":CASE,"files":records,
    "existing_query_small_records_reused":p["source_query"]["envelope"],"existing_query_small_record_count":26}
  evidence_data=rawjson(evidence);assert len(evidence_data)<=p["limits"]["max_container_bytes"]
  record(output/"complete_records.json",evidence);evidence_pin=blob(evidence_data,"complete_records.json")
  manifest={"schema":"d64b-width19-query01-cnf-durable-manifest-v1",
    "status":"EXACT_COMPLETE_ZIP_AND_CNF_ARCHIVED" if complete else "FAILURE_EVIDENCE_ONLY_NO_COMPLETE_BYTE_CLAIM",
    "case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release),
    "source_query":p["source_query"],"source_artifact":p["artifact"],"cnf_expected":p["cnf"],
    "archive_result_status":result["status"],"archive_requests":{"artifact_api_gets":result.get("artifact_api_gets"),
    "signed_binary_gets":result.get("signed_binary_gets"),"original_joblog_gets":0,"retries":0},
    "publication_intent":intent_pin,"complete_records":evidence_pin,"files":saved,
    "all_full_byte_hashes_verified":complete,"all_part_blobs_full_readback":True,
    "blob_creates_before_manifest":len(created),"readbacks_before_manifest":readbacks,
    "byte_encoding":"UTF-8 JSON containers with base64 data; no compressed/transformed source bytes",
    "total_raw_preserved_bytes":sum(r["pin"]["bytes"] for r in saved.values()),
    "restore":p["publication"]["decode_validation"],"signed_urls_persisted":False,"credentials_persisted":False,
    "solver_calls":0,"query_builds":0,"compiler_calls":0,"original_joblog_gets":0,"ref_mutations":0,
    "retries":0,"accepted_mathematical_results":0,"First228_status":"UNRESOLVED","P196_status":"UNRESOLVED"}
  payload=rawjson(manifest);assert len(payload)<=p["limits"]["max_metadata_bytes"]
  record(output/"durable_manifest.json",manifest);manifest_pin=blob(payload,"durable_manifest.json")
  record(output/"durable_manifest_pointer.json",manifest_pin)
  status.update({"status":manifest["status"],"manifest":manifest_pin,"complete_records":evidence_pin,
    "raw_file_count":len(saved),"raw_part_count":sum(len(v["parts"]) for v in saved.values())})
  code=0 if complete else 1
  print("D64B_CNF_ARCHIVE_DURABLE_MANIFEST "+json.dumps(manifest_pin,separators=(",",":")),flush=True)
 except Exception as e:
  status["status"]="STOPPED_PUBLICATION_FAILURE_NO_RETRY"
  status["error"]={"type":type(e).__name__,"http_status":getattr(e,"code",None)}
 finally:
  status["seconds"]=time.monotonic()-started;status["created_blobs"]=created;status["readbacks_attempted"]=readbacks
  record(output/"result.json",status);signal.alarm(0)
  print("D64B_CNF_ARCHIVE_PUBLICATION_RESULT "+json.dumps(status,separators=(",",":")),flush=True)
 return code

if __name__=="__main__":
 try:sys.exit(main())
 except Exception as e:
  print("D64B_CNF_ARCHIVE_PUBLICATION_PREFLIGHT_FAILURE "+json.dumps({"type":type(e).__name__,"http_status":getattr(e,"code",None),"retries":0}),flush=True)
  sys.exit(1)
