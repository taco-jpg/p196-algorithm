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

def obtain_zip(p,work,state):
 intent={"schema":"d64b-cnf-artifact-download-intent-v1","case_id":CASE,
  "artifact_id":p["artifact"]["id"],"expected_zip":p["artifact"],"expected_cnf":p["cnf"],
  "request_budget":p["request_budget"],"retries":0,"signed_url_saved":False}
 record(work/"download_intent.json",intent)
 token=os.environ["GH_TOKEN"];assert token,"missing token"
 api="https://api.github.com"+p["artifact"]["api_path"]
 req=urllib.request.Request(api,headers={"Authorization":"Bearer "+token,
  "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","User-Agent":CASE})
 opener=urllib.request.build_opener(NoRedirect)
 state["artifact_api_gets"]=1
 try:
  with opener.open(req,timeout=60) as r:
   state["artifact_api_status"]=r.status
   raise AssertionError("archive API did not return the required redirect")
 except urllib.error.HTTPError as e:
  state["artifact_api_status"]=e.code
  location=e.headers.get("Location","");e.close()
  assert state["artifact_api_status"]==302,"unexpected artifact API response"
 url=urllib.parse.urlsplit(location)
 assert url.scheme=="https" and url.username is None and url.password is None and not url.fragment
 assert url.port in (None,443) and url.hostname
 host=url.hostname.lower()
 assert host.endswith(".blob.core.windows.net") or host.endswith(".githubusercontent.com"),"unapproved artifact host"
 # The redirected request deliberately contains no Authorization or Cookie header.
 binary=urllib.request.Request(location,headers={"Accept":"application/octet-stream","Accept-Encoding":"identity","User-Agent":CASE})
 state["signed_binary_gets"]=1;state["redirect_host_validated"]=True
 temporary=work/"artifact.zip.partial"
 size=p["artifact"]["bytes"];sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(size).encode()+b"\0");seen=0
 with opener.open(binary,timeout=60) as r,temporary.open("xb") as out:
  assert r.status==200 and r.headers.get("Content-Encoding","identity")=="identity"
  header=r.headers.get("Content-Length")
  if header is not None:assert int(header)==size,"unexpected content length"
  while True:
   data=r.read(1048576)
   if not data:break
   seen+=len(data);state["received_zip_bytes"]=seen
   assert seen<=size and seen<=p["limits"]["max_archive_bytes"],"oversized artifact"
   out.write(data);sha.update(data);git.update(data)
  out.flush();os.fsync(out.fileno())
 assert seen==size and sha.hexdigest()==p["artifact"]["sha256"],"artifact identity mismatch"
 pin={"bytes":seen,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
 temporary.rename(work/"artifact.zip");state["zip"]=pin
 return work/"artifact.zip",pin

def extract_cnf(p,work,path):
 inventory=[];seen=set();total=0;target=None
 with zipfile.ZipFile(path,"r") as archive:
  members=archive.infolist();assert len(members)<=p["limits"]["max_zip_members"],"too many ZIP members"
  for item in members:
   name=item.filename
   assert len(name.encode("utf-8"))<=1024,"oversized ZIP member name"
   assert item.orig_filename==name,"hidden ZIP filename truncation"
   assert name and "\0" not in name and "\\" not in name and ":" not in name,"unsafe ZIP name"
   trimmed=name[:-1] if name.endswith("/") else name
   rel=PurePosixPath(trimmed)
   assert not rel.is_absolute() and all(s not in ("",".","..") for s in trimmed.split("/")),"unsafe ZIP path"
   assert name not in seen,"duplicate ZIP member"
   seen.add(name)
   kind=stat.S_IFMT(item.external_attr>>16)
   assert kind in (0,stat.S_IFREG,stat.S_IFDIR),"nonregular ZIP member"
   assert not (item.flag_bits&1),"encrypted ZIP member"
   assert item.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),"unexpected compression"
   assert 0<=item.file_size<=p["limits"]["max_zip_member_bytes"]
   total+=item.file_size;assert total<=p["limits"]["max_total_uncompressed_bytes"]
   inventory.append({"name":name,"bytes":item.file_size,"compressed_bytes":item.compress_size,"crc32":item.CRC,"compression":item.compress_type,"directory":item.is_dir()})
   if name==p["artifact"]["expected_member"]:
    assert not item.is_dir() and target is None and kind in (0,stat.S_IFREG)
    assert item.file_size==p["cnf"]["bytes"];target=item
  record(work/"zip_inventory.json",{"schema":"d64b-exact-artifact-safe-inventory-v1","member_count":len(members),"total_uncompressed_bytes":total,"members":inventory,"extractall_calls":0,"selected_member":p["artifact"]["expected_member"]})
  assert target is not None,"exact CNF member missing"
  seenbytes=0;size=p["cnf"]["bytes"];sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(size).encode()+b"\0")
  tmp=work/"predicate.cnf.partial"
  with archive.open(target,"r") as source,tmp.open("xb") as out:
   while True:
    data=source.read(1048576)
    if not data:break
    seenbytes+=len(data);assert seenbytes<=size
    out.write(data);sha.update(data);git.update(data)
   out.flush();os.fsync(out.fileno())
  result={"bytes":seenbytes,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
  assert same_pin(result,p["cnf"]),"CNF identity mismatch"
  tmp.rename(work/"predicate.cnf")
 return result

def main():
 a=argparse.ArgumentParser();a.add_argument("--bundle",required=True);a.add_argument("--work",required=True)
 x=a.parse_args();bundle=Path(x.bundle).resolve();work=Path(x.work).resolve()
 p,raw,release,meta=context(bundle,work,"archive_once.py")
 assert not work.exists(),"existing preservation workdir"
 work.mkdir()
 record(work/"invoked.json",{"schema":"d64b-cnf-archive-invocation-v1","case_id":CASE,"ci":meta,
  "input":identity(raw),"root_release":identity(release),"program":identity(Path(__file__).read_bytes()),
  "request_budget":p["request_budget"],"source_query":p["source_query"],"retry":False})
 state={"schema":"d64b-cnf-artifact-preservation-result-v1","case_id":CASE,"status":"STARTED",
  "ci":meta,"input":identity(raw),"root_release":identity(release),"artifact_api_gets":0,
  "signed_binary_gets":0,"original_joblog_gets":0,"original_artifact_metadata_gets":0,
  "queries":0,"solver_calls":0,"compiler_calls":0,"ref_mutations":0,"retries":0,"signed_urls_persisted":False}
 started=time.monotonic();code=1
 try:
  path,zpin=obtain_zip(p,work,state)
  cpin=extract_cnf(p,work,path);state["cnf"]=cpin
  assert zpin["bytes"]+cpin["bytes"]<p["limits"]["max_work_bytes"]
  state["status"]="PASS_EXACT_ZIP_AND_CNF_BYTE_PRESERVATION";state["full_bytes_verified"]=True;code=0
 except Exception as e:
  state["status"]="STOPPED_PRESERVATION_FAILURE_NO_RETRY"
  state["error"]={"type":type(e).__name__,"http_status":getattr(e,"code",None)}
 finally:
  state["seconds"]=time.monotonic()-started
  record(work/"result.json",state)
  print("D64B_CNF_ARCHIVE_RESULT "+json.dumps(state,separators=(",",":")),flush=True)
  signal.alarm(0)
 return code

if __name__=="__main__":
 try:sys.exit(main())
 except Exception as e:
  print("D64B_CNF_ARCHIVE_PREFLIGHT_FAILURE "+json.dumps({"type":type(e).__name__,"http_status":getattr(e,"code",None),"retries":0}),flush=True)
  sys.exit(1)
