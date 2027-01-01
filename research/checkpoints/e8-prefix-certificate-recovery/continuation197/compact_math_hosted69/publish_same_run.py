#!/usr/bin/env python3
"""DATA_ONLY custody of the exact original Native69 artifact; no artifact execution."""
import argparse, base64, datetime, hashlib, json, os, re, ssl, stat, sys, time
import urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path

REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO + "/"
ORIGINAL = {}
CONTROL_PIN = None
REPORT_PIN = None
EXPECTED_SUMMARY = None
DEADLINE = 0.0
INNER_NAME = "Root197_Native69_Original_NewCases.zip"
CHUNK_BYTES = 750000
CHUNK_CHARS = 1000000
MAX_JSON = 16*1024*1024
MAX_API = 192*1024*1024
MAX_INNER = 100000000
MAX_EXPANDED = 4*1024*1024*1024
MAX_TEXT_TOTAL = 128*1024*1024
MAX_ENTRIES = 100000

class CustodyError(Exception):
 pass
def need(value, code):
 if not value: raise CustodyError(code)
def pin(data):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
         "bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}
def file_pin(path):
 size=path.stat().st_size
 h1=hashlib.sha1(b"blob "+str(size).encode()+b"\0");h2=hashlib.sha256();count=0
 with path.open("rb") as f:
  while True:
   b=f.read(1024*1024)
   if not b: break
   count+=len(b);h1.update(b);h2.update(b)
 need(count==size,"FILE_SIZE_CHANGED")
 return {"git_blob":h1.hexdigest(),"bytes":size,"sha256":h2.hexdigest()}
def valid_pin(p):
 return (isinstance(p,dict) and set(p)=={"git_blob","bytes","sha256"}
   and type(p["bytes"]) is int and 0<=p["bytes"]<=MAX_EXPANDED
   and isinstance(p["git_blob"],str) and re.fullmatch(r"[0-9a-f]{40}",p["git_blob"]) is not None
   and isinstance(p["sha256"],str) and re.fullmatch(r"[0-9a-f]{64}",p["sha256"]) is not None)
def unique_pairs(pairs):
 out={}
 for k,v in pairs:
  need(k not in out,"DUPLICATE_JSON_KEY");out[k]=v
 return out
def parse(data):
 return json.loads(data.decode("utf-8"),object_pairs_hook=unique_pairs)
def encoded_json(obj):
 return (json.dumps(obj,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
def write_new(path,data):
 with path.open("xb") as f: f.write(data)
def bounded(response,limit):
 out=bytearray()
 while True:
  b=response.read(min(1024*1024,limit+1-len(out)))
  if not b: break
  out.extend(b);need(len(out)<=limit,"HTTP_RESPONSE_TOO_LARGE")
 return bytes(out)
class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,req,fp,code,msg,headers,newurl): return None

class Transport:
 def __init__(self,token,output):
  self.token=token;self.output=output;self.last_post=0.0
  self.opener=urllib.request.build_opener(urllib.request.ProxyHandler({}),NoRedirect(),
    urllib.request.HTTPSHandler(context=ssl.create_default_context()))
 def timeout(self):
  remaining=DEADLINE-time.monotonic();need(remaining>0,"DATA_ONLY_DEADLINE")
  return min(10.0,remaining)
 def api(self,path,method="GET",body=None):
  need(not path.startswith("/") and "://" not in path and "?" not in path,"API_PATH")
  allowed_get = (path in ("actions/artifacts/"+str(ORIGINAL["artifact_id"]),
                         "actions/runs/"+str(ORIGINAL["run_id"]),
                         "actions/runs/"+str(ORIGINAL["run_id"])+"/attempts/1/jobs")
                 or re.fullmatch(r"git/blobs/[0-9a-f]{40}",path) is not None)
  need((method=="GET" and allowed_get) or (method=="POST" and path=="git/blobs"),"API_METHOD_SCOPE")
  headers={"Accept":"application/vnd.github+json","Authorization":"Bearer "+self.token,
    "X-GitHub-Api-Version":"2022-11-28","User-Agent":"p196-native69-data-only-custody"}
  if body is not None: headers["Content-Type"]="application/json"
  req=urllib.request.Request(API+path,data=body,headers=headers,method=method)
  with self.opener.open(req,timeout=self.timeout()) as response:
   need(response.status in ((201,) if method=="POST" else (200,)),"API_STATUS")
   raw=bounded(response,MAX_API)
  return raw,parse(raw)
 def download(self,destination):
  path="actions/artifacts/"+str(ORIGINAL["artifact_id"])+"/zip"
  req=urllib.request.Request(API+path,headers={"Accept":"application/vnd.github+json",
    "Authorization":"Bearer "+self.token,"X-GitHub-Api-Version":"2022-11-28",
    "User-Agent":"p196-native69-data-only-custody"},method="GET")
  try:
   response=self.opener.open(req,timeout=self.timeout())
  except urllib.error.HTTPError as e:
   need(e.code==302,"ARTIFACT_REDIRECT_STATUS")
   location=e.headers.get("Location","");e.close()
  else:
   response.close();raise CustodyError("EXPECTED_SIGNED_REDIRECT")
  u=urllib.parse.urlsplit(location);host=(u.hostname or "").lower()
  allowed=any(host.endswith(suffix) for suffix in
    (".blob.core.windows.net",".actions.githubusercontent.com",".s3.amazonaws.com"))
  need(u.scheme=="https" and not u.username and not u.password and
       u.port in (None,443) and not u.fragment and bool(u.query) and allowed,"SIGNED_LOCATION_HOST")
  # A distinct request carries no Authorization, Cookie, API headers, or proxies.
  request=urllib.request.Request(location,headers={"User-Agent":"p196-native69-data-only-download"},method="GET")
  del location,u
  count=0;digest=hashlib.sha256()
  with self.opener.open(request,timeout=self.timeout()) as response, destination.open("xb") as f:
   need(response.status==200,"SIGNED_DOWNLOAD_STATUS")
   length=response.headers.get("Content-Length")
   if length is not None: need(int(length)==ORIGINAL["artifact_bytes"],"DOWNLOAD_HEADER_SIZE")
   while True:
    self.timeout()
    b=response.read(1024*1024)
    if not b: break
    count+=len(b);need(count<=ORIGINAL["artifact_bytes"],"DOWNLOAD_SIZE_LIMIT")
    digest.update(b);f.write(b)
  need(count==ORIGINAL["artifact_bytes"] and digest.hexdigest()==ORIGINAL["artifact_sha256"],
       "ORIGINAL_ARTIFACT_BYTES_DIGEST")
 def journal(self,item):
  with (self.output/"PUBLISH_JOURNAL.jsonl").open("ab") as f: f.write(encoded_json(item))
 def publish(self,data,role,return_readback=False):
  p=pin(data);self.journal({"status":"INTENT","role":role,"pin":p})
  wait=0.5-(time.monotonic()-self.last_post)
  if wait>0: time.sleep(wait)
  self.last_post=time.monotonic()
  body=json.dumps({"encoding":"base64","content":base64.b64encode(data).decode("ascii")},
                  separators=(",",":")).encode("utf-8")
  _,created=self.api("git/blobs","POST",body)
  need(created.get("sha")==p["git_blob"],"BLOB_CREATE_IDENTITY")
  _,got=self.api("git/blobs/"+p["git_blob"])
  need(got.get("sha")==p["git_blob"] and got.get("size")==len(data)
       and got.get("encoding")=="base64","BLOB_READBACK_HEADER")
  recovered=base64.b64decode("".join(got["content"].split()),validate=True)
  need(recovered==data and pin(recovered)==p,"BLOB_FULL_READBACK")
  self.journal({"status":"FULL_READBACK","role":role,"pin":p})
  return (p,recovered) if return_readback else p

def zip_inventory(z):
 infos=z.infolist();need(len(infos)<=MAX_ENTRIES,"ZIP_ENTRY_COUNT")
 out={};total=0
 for item in infos:
  n=item.filename
  need(n==item.orig_filename and "\0" not in n and "\\" not in n and ":" not in n,"ZIP_NAME_ENCODING")
  core=n[:-1] if item.is_dir() else n
  need(bool(core) and not core.startswith("/") and
       all(p not in ("",".","..") for p in core.split("/")),"ZIP_UNSAFE_PATH")
  need(n not in out and not (item.flag_bits&1),"ZIP_DUPLICATE_OR_ENCRYPTED")
  mode=(item.external_attr>>16)&0xffff;kind=stat.S_IFMT(mode)
  need(kind in (0,stat.S_IFREG,stat.S_IFDIR),"ZIP_NONREGULAR_ENTRY")
  need((not item.is_dir() or kind in (0,stat.S_IFDIR)) and
       (item.is_dir() or kind in (0,stat.S_IFREG)),"ZIP_ENTRY_KIND")
  need(0<=item.file_size<=MAX_EXPANDED and item.compress_size>=0,"ZIP_MEMBER_SIZE")
  total+=item.file_size;need(total<=MAX_EXPANDED,"ZIP_EXPANSION_LIMIT")
  out[n]=item
 return out
def read_member(z,item,limit):
 need(not item.is_dir() and item.file_size<=limit,"ZIP_SELECTED_SIZE")
 with z.open(item,"r") as f:
  raw=bounded(f,limit)
 need(len(raw)==item.file_size,"ZIP_SELECTED_LENGTH")
 return raw
def copy_member(z,item,path,limit):
 need(not item.is_dir() and item.file_size<=limit,"ZIP_INNER_SIZE")
 count=0
 with z.open(item,"r") as f,path.open("xb") as out:
  while True:
   b=f.read(1024*1024)
   if not b: break
   count+=len(b);need(count<=limit,"ZIP_INNER_LIMIT");out.write(b)
 need(count==item.file_size,"ZIP_INNER_LENGTH")
def member_pin(z,item,capture=False):
 h1=hashlib.sha1(b"blob "+str(item.file_size).encode()+b"\0");h2=hashlib.sha256()
 parts=[];count=0
 with z.open(item,"r") as f:
  while True:
   b=f.read(1024*1024)
   if not b: break
   count+=len(b);need(count<=item.file_size,"INNER_MEMBER_LIMIT")
   h1.update(b);h2.update(b)
   if capture: parts.append(b)
 need(count==item.file_size,"INNER_MEMBER_LENGTH")
 return {"git_blob":h1.hexdigest(),"bytes":count,"sha256":h2.hexdigest()},b"".join(parts) if capture else None
def text_selected(name):
 return (name.startswith("cases/") and not name.endswith(".olean")) or name in (
   "evidence/RESULT.json","evidence/DEPENDENCY_GRAPH_VALIDATED.json","evidence/NATIVE_JOB_CLOCK.json","evidence/NATIVE_JOB_API.json")
def validate_original(inner_path,export):
 need(set(export)=={"schema","archive","filename","members"} and
      export["schema"]=="root197-native69-complete-export-v1" and
      export["filename"]==INNER_NAME and valid_pin(export["archive"]),"ORIGINAL_EXPORT_SCHEMA")
 need(file_pin(inner_path)==export["archive"],"ORIGINAL_INNER_ARCHIVE_PIN")
 expected={}
 need(isinstance(export["members"],list) and len(export["members"])<=MAX_ENTRIES,"EXPORT_MEMBER_COUNT")
 for row in export["members"]:
  need(isinstance(row,dict) and set(row)=={"path","pin"} and
       isinstance(row["path"],str) and valid_pin(row["pin"]),"EXPORT_MEMBER_RECORD")
  need(row["path"] not in expected,"EXPORT_DUPLICATE_MEMBER")
  expected[row["path"]]=row["pin"]
 need(list(expected)==sorted(expected),"EXPORT_ORIGINAL_SORT_ORDER")
 must=("controls/CONTROL.json","controls/report.py","evidence/RESULT.json",
       "evidence/DEPENDENCY_GRAPH_VALIDATED.json","evidence/NATIVE_JOB_CLOCK.json","evidence/NATIVE_JOB_API.json")
 need(all(p in expected for p in must),"MISSING_ORIGINAL_KEY_MEMBER")
 records=[];key_bytes={};text_total=0
 with zipfile.ZipFile(inner_path,"r") as z:
  infos=zip_inventory(z)
  need(list(infos)==list(expected) and all(not i.is_dir() for i in infos.values()),"COMPLETE_INNER_MEMBER_JOIN")
  for name,item in infos.items():
   chosen=text_selected(name)
   if chosen:
    text_total+=item.file_size;need(text_total<=MAX_TEXT_TOTAL,"TEXT_BUNDLE_LIMIT")
   actual,data=member_pin(z,item,chosen or name in must)
   need(actual==expected[name],"ORIGINAL_MEMBER_PIN")
   if name in must: key_bytes[name]=data
   if chosen:
    text=data.decode("utf-8")
    need(text.encode("utf-8")==data,"ORIGINAL_TEXT_ROUNDTRIP")
    records.append({"path":name,"pin":actual,"text":text})
 need(pin(key_bytes["controls/CONTROL.json"])==CONTROL_PIN,"ORIGINAL_CONTROL_PIN")
 need(pin(key_bytes["controls/report.py"])==REPORT_PIN,"ORIGINAL_REPORTER_PIN")
 result=parse(key_bytes["evidence/RESULT.json"])
 graph=parse(key_bytes["evidence/DEPENDENCY_GRAPH_VALIDATED.json"])
 need(result.get("head")==ORIGINAL["head"] and result.get("run_id")==ORIGINAL["run_id"]
      and result.get("run_attempt")==1 and result.get("control")==CONTROL_PIN,"ORIGINAL_RESULT_IDENTITY")
 need(result.get("dependency_graph")==pin(key_bytes["evidence/DEPENDENCY_GRAPH_VALIDATED.json"])
      and graph.get("control")==CONTROL_PIN
      and graph.get("schema")=="root197-native69-dependency-graph-v1"
      and graph.get("status")=="EXACT_DIRECT_IMPORTS_TOPOLOGICAL_NO_CASE_ENTRY","ORIGINAL_GRAPH_IDENTITY")
 return records,text_total,{n:pin(b) for n,b in key_bytes.items()}
def publish_chunks(transport,path,label):
 chunks=[];total_chars=0;decoded=0
 with path.open("rb") as f:
  while True:
   block=f.read(CHUNK_BYTES)
   if not block: break
   encoded=base64.b64encode(block)
   need(len(encoded)<=CHUNK_CHARS and len(encoded)%4==0,"BASE64_CHUNK_SIZE")
   need(base64.b64decode(encoded,validate=True)==block,"BASE64_CHUNK_ROUNDTRIP")
   p=transport.publish(encoded,label+"-"+str(len(chunks)))
   chunks.append({"index":len(chunks),"pin":p,"base64_characters":len(encoded),
                  "decoded_bytes":len(block),"decoded_sha256":hashlib.sha256(block).hexdigest()})
   total_chars+=len(encoded);decoded+=len(block)
 original=file_pin(path)
 need(decoded==original["bytes"],"CHUNK_WHOLE_LENGTH")
 return {"encoding":"concatenated-standard-base64-ASCII-no-newlines",
         "original":original,"chunk_characters_max":CHUNK_CHARS,
         "base64_characters":total_chars,"decoded_bytes":decoded,"chunks":chunks}

def main():
 global ORIGINAL,CONTROL_PIN,REPORT_PIN,EXPECTED_SUMMARY,DEADLINE
 process_start=time.monotonic();DEADLINE=process_start+20
 ap=argparse.ArgumentParser()
 ap.add_argument("--output-dir",required=True)
 ap.add_argument("--publication-control",required=True)
 ap.add_argument("--binding",required=True)
 args=ap.parse_args()
 need(os.environ.get("GITHUB_REPOSITORY")==REPO,"PUBLICATION_REPOSITORY")
 need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1" and os.environ.get("GITHUB_JOB")=="native","PUBLICATION_ATTEMPT_JOB")
 head=os.environ.get("GITHUB_SHA","");run=os.environ.get("GITHUB_RUN_ID","")
 need(re.fullmatch(r"[0-9a-f]{40}",head) is not None and run.isdigit() and int(run)>0,"SAME_RUN_IDENTITY")
 pub_raw=Path(args.publication_control).read_bytes();need(len(pub_raw)<=MAX_JSON,"PUBLICATION_CONTROL_LIMIT");pub=parse(pub_raw)
 bound_raw=Path(args.binding).read_bytes();need(len(bound_raw)<=MAX_JSON,"BINDING_LIMIT");bound=parse(bound_raw)
 need(pub.get("schema")=="root197-native69-single-job-publication-control-v1" and pub.get("repository")==REPO
      and pub.get("repository_id")==1417407400,"PUBLICATION_CONTROL_SCHEMA")
 need(pub.get("native_job_name")==pub.get("publisher_job_name")=="native"
      and pub.get("native_job_seconds")==pub.get("publisher_job_seconds")==120
      and pub.get("publisher_child_seconds")==20 and pub.get("after_child_reserve_seconds")==12
      and pub.get("publication_bind_seconds")==3,"PUBLICATION_TIMING")
 prior=pub.get("original_budget",{})
 need(prior.get("original_seconds")==19800 and prior.get("next_debit_seconds")==19652
      and prior.get("next_remaining_seconds")==148,"SETTLED_ORIGINAL_ALLOWANCE")
 need(os.environ.get("GITHUB_REF")=="refs/heads/"+pub["branch"],"OWNED_REF")
 CONTROL_PIN=pub.get("native_control");REPORT_PIN=pub.get("native_reporter")
 need(valid_pin(CONTROL_PIN) and valid_pin(REPORT_PIN) and pub.get("publisher_source")==file_pin(Path(__file__).resolve()),"FROZEN_INPUT_PINS")
 need(bound.get("schema")=="root197-native69-single-job-bound-v1"
      and bound.get("status")=="EXACT_NATIVE_AND_PUBLICATION_CONTROLS_BOUND"
      and bound.get("repository")==REPO and bound.get("head")==head and bound.get("run_id")==int(run)
      and bound.get("run_attempt")==1 and bound.get("publication_control")==pin(pub_raw)
      and bound.get("native_control")==CONTROL_PIN and bound.get("publisher_source")==pub["publisher_source"]
      and valid_pin(pub.get("publication_binder")) and bound.get("binder")==pub["publication_binder"],"EXACT_SAME_WORKFLOW_BINDING")
 need(valid_pin(bound.get("workflow")) and valid_pin(bound.get("activation"))
      and re.fullmatch(r"[0-9a-f]{40}",bound.get("preparation_commit","")) is not None,"BOUND_PROVENANCE_PINS")
 raw_summary=os.environ.get("P196_NATIVE_SUMMARY","").encode("utf-8");need(0<len(raw_summary)<=32768,"NATIVE_SUMMARY_BOUND")
 EXPECTED_SUMMARY=parse(raw_summary)
 need(EXPECTED_SUMMARY.get("schema")=="root197-native-bounded-summary-v1"
      and EXPECTED_SUMMARY.get("purpose")=="REPORTED_OUTCOMES_NOT_ACCEPTANCE"
      and type(pub.get("queued_case_count")) is int and pub["queued_case_count"]==2
      and EXPECTED_SUMMARY.get("queued_case_count")==pub["queued_case_count"] and EXPECTED_SUMMARY.get("cases_omitted")==0
      and EXPECTED_SUMMARY.get("summary_error") is None,"ORIGINAL_SUMMARY_SCHEMA")
 need(EXPECTED_SUMMARY.get("reported_head")==head and EXPECTED_SUMMARY.get("reported_run_id")==int(run)
      and EXPECTED_SUMMARY.get("reported_run_attempt")==1
      and EXPECTED_SUMMARY.get("archive_filename")==INNER_NAME,"ORIGINAL_SUMMARY_IDENTITY")
 need(all(valid_pin(EXPECTED_SUMMARY.get(k)) for k in ("archive","export","original_result","original_graph"))
      and type(EXPECTED_SUMMARY.get("member_count")) is int and 0<EXPECTED_SUMMARY["member_count"]<=MAX_ENTRIES,"ORIGINAL_SUMMARY_PINS")
 artifact_id=os.environ.get("P196_NATIVE_ARTIFACT_ID","");digest=os.environ.get("P196_NATIVE_ARTIFACT_DIGEST","").removeprefix("sha256:")
 need(artifact_id.isdigit() and int(artifact_id)>0 and re.fullmatch(r"[0-9a-f]{64}",digest) is not None,"UPLOAD_OUTPUT_IDENTITY")
 ORIGINAL={"artifact_id":int(artifact_id),"artifact_name":"root197-compact-math-original69-"+run+"-attempt-1",
           "artifact_sha256":digest,"run_id":int(run),"head":head,"run_attempt":1}
 token=os.environ.get("P196_RECOVERY_TOKEN","")
 need(bool(token) and "\r" not in token and "\n" not in token,"PUBLICATION_TOKEN")
 output=Path(args.output_dir).absolute()
 need(not output.exists() and not output.is_symlink(),"FRESH_OUTPUT_DIRECTORY")
 output.mkdir(parents=True,exist_ok=False)
 t=Transport(token,output)
 jobs_raw,jobs=t.api("actions/runs/"+run+"/attempts/1/jobs")
 need(type(jobs.get("total_count")) is int and jobs["total_count"]==1 and len(jobs.get("jobs",[]))==1,"EXACT_SINGLE_JOB_WORKFLOW")
 native=jobs["jobs"][0]
 need(native.get("name")=="native" and type(native.get("id")) is int and native["id"]>0
      and native.get("run_id")==int(run) and native.get("head_sha")==head,"SAME_JOB_RUN_HEAD")
 need(native.get("status")=="in_progress" and native.get("conclusion") is None
      and native.get("completed_at") is None,"SAME_NATIVE_JOB_IN_PROGRESS")
 def exact_step(name,status,conclusions):
  found=[s for s in native.get("steps",[]) if s.get("name")==name]
  need(len(found)==1,"UNIQUE_ACTUAL_STEP:"+name);s=found[0]
  need(s.get("status")==status and s.get("conclusion") in conclusions
       and type(s.get("number")) is int and s["number"]>0,"ACTUAL_STEP_STATE:"+name)
  return s
 proof=exact_step("Verify the original cases once in dependency order","completed",("success","failure"))
 report=exact_step("Preserve original bytes and expose the bounded summary","completed",("success",))
 upload=exact_step("Preserve the complete original compact artifact","completed",("success",))
 publication=exact_step("Publish complete original bytes as ordinary data blobs","in_progress",(None,))
 need(proof["conclusion"]==os.environ.get("P196_NATIVE_RESULT"),"ORIGINAL_PROOF_STEP_RESULT")
 need(proof["number"]<report["number"]<upload["number"]<publication["number"],"ORIGINAL_STEP_ORDER")
 def timestamp(value):
  need(isinstance(value,str),"JOB_TIMESTAMP")
  dt=datetime.datetime.fromisoformat(value.replace("Z","+00:00"));need(dt.tzinfo is not None,"JOB_TIMESTAMP_ZONE");return dt
 native_start=timestamp(native.get("started_at"));pub_start=timestamp(publication.get("started_at"))
 now_utc=datetime.datetime.now(datetime.timezone.utc);previous=native_start
 for completed_step in (proof,report,upload):
  started=timestamp(completed_step.get("started_at"));ended=timestamp(completed_step.get("completed_at"))
  need(previous<=started<=ended<=pub_start,"COMPLETED_STEP_TIMESTAMP_ORDER");previous=ended
 need(pub_start<=now_utc,"PUBLICATION_STEP_TIMESTAMP_ORDER")
 remaining_global=148-(now_utc-native_start).total_seconds()-1
 remaining_job=120-(now_utc-native_start).total_seconds()-1
 available=min(remaining_global-12,remaining_job-12,20-(time.monotonic()-process_start))
 need(available>0,"NO_DATA_ONLY_PUBLICATION_WINDOW")
 DEADLINE=min(DEADLINE,time.monotonic()+available)
 ORIGINAL.update(native_job_id=native["id"],native_job_name="native",native_job_started_at=native["started_at"],
                 native_job_completed_at=None,native_job_conclusion=None,proof_step=proof,
                 report_step=report,upload_step=upload,publication_step=publication)
 artifact_raw,artifact=t.api("actions/artifacts/"+str(ORIGINAL["artifact_id"]))
 run_raw,original_run=t.api("actions/runs/"+run)
 need(artifact.get("id")==ORIGINAL["artifact_id"] and artifact.get("name")==ORIGINAL["artifact_name"]
      and type(artifact.get("size_in_bytes")) is int and 0<artifact["size_in_bytes"]<=100000000
      and artifact.get("expired") is False,"ARTIFACT_METADATA_IDENTITY")
 ORIGINAL["artifact_bytes"]=artifact["size_in_bytes"]
 need(artifact.get("digest")=="sha256:"+ORIGINAL["artifact_sha256"],"ARTIFACT_METADATA_DIGEST")
 wr=artifact.get("workflow_run",{})
 need(wr.get("id")==int(run) and wr.get("head_sha")==head and wr.get("repository_id")==1417407400
      and wr.get("head_repository_id")==1417407400,"ARTIFACT_SAME_RUN_HEAD")
 expiry=timestamp(artifact.get("expires_at"));need(expiry>datetime.datetime.now(datetime.timezone.utc),"ARTIFACT_EXPIRED")
 need(original_run.get("id")==int(run) and original_run.get("head_sha")==head and original_run.get("run_attempt")==1
      and original_run.get("status")=="in_progress" and original_run.get("conclusion") is None
      and original_run.get("path")==pub["workflow_path"]
      and original_run.get("repository",{}).get("full_name")==REPO
      and original_run.get("repository",{}).get("id")==1417407400,"SAME_WORKFLOW_STILL_IN_PROGRESS")
 provenance={"repository":REPO,"head":head,"run_id":int(run),"run_attempt":1,"native_job_id":native["id"],
             "publisher_job_id":native["id"],"source":file_pin(Path(__file__).resolve()),
             "mode":"DATA_ONLY_AFTER_SAME_JOB_COMPLETED_PROOF_REPORT_UPLOAD_STEPS","publication_control":pin(pub_raw),"binding":pin(bound_raw),
             "whole_workflow_terminal":False,"whole_lifecycle_settlement":"ROOT_AFTER_PUBLICATION_AND_CLEANUP",
             "native_summary_output":pin(raw_summary),"publication_deadline_monotonic":DEADLINE}
 write_new(output/"RECOVERY_CONTEXT.json",encoded_json(provenance))
 write_new(output/"ORIGINAL_ARTIFACT_API.json",artifact_raw)
 write_new(output/"ORIGINAL_RUN_API.json",run_raw)
 write_new(output/"ORIGINAL_JOBS_API.json",jobs_raw)
 write_new(output/"PUBLICATION_CONTROL.json",pub_raw)
 write_new(output/"SAME_WORKFLOW_BOUND.json",bound_raw)
 write_new(output/"NATIVE_SUMMARY_OUTPUT.json",raw_summary)
 outer=output/"ORIGINAL_OUTER_ARTIFACT.zip"
 t.download(outer)
 outer_pin=file_pin(outer)
 need(outer_pin["bytes"]==ORIGINAL["artifact_bytes"] and
      outer_pin["sha256"]==ORIGINAL["artifact_sha256"],"OUTER_PIN")
 inner=output/INNER_NAME
 with zipfile.ZipFile(outer,"r") as z:
  infos=zip_inventory(z)
  suffix="exports/"+INNER_NAME
  candidates=[n for n,i in infos.items() if not i.is_dir() and (n==suffix or n.endswith("/"+suffix))]
  need(len(candidates)==1,"UNIQUE_ORIGINAL_INNER_ZIP")
  inner_member=candidates[0];prefix=inner_member[:-len(suffix)]
  export_member=prefix+"exports/EXPORT.json"
  all_exports=[n for n,i in infos.items() if not i.is_dir() and
               (n=="exports/EXPORT.json" or n.endswith("/exports/EXPORT.json"))]
  need(all_exports==[export_member],"UNIQUE_MATCHING_ORIGINAL_EXPORT")
  export_raw=read_member(z,infos[export_member],MAX_JSON)
  export=parse(export_raw)
  copy_member(z,infos[inner_member],inner,MAX_INNER)
  outer_inventory=[{"path":n,"bytes":i.file_size,"compressed_bytes":i.compress_size,
                    "crc32":i.CRC,"directory":i.is_dir()} for n,i in infos.items()]
 write_new(output/"EXPORT.json",export_raw)
 need(pin(export_raw)==EXPECTED_SUMMARY["export"] and export["archive"]==EXPECTED_SUMMARY["archive"]
      and len(export["members"])==EXPECTED_SUMMARY["member_count"],"NATIVE_SUMMARY_EXPORT_JOIN")
 records,text_total,key_pins=validate_original(inner,export)
 need(key_pins["evidence/RESULT.json"]==EXPECTED_SUMMARY["original_result"]
      and key_pins["evidence/DEPENDENCY_GRAPH_VALIDATED.json"]==EXPECTED_SUMMARY["original_graph"],"NATIVE_SUMMARY_RESULT_GRAPH_JOIN")
 bundle=output/"ORIGINAL_TEXT_BUNDLE.json"
 bundle_header={"schema":"root197-native69-original-text-bundle-v1","original":ORIGINAL,
                "original_inner_archive":export["archive"],"original_export":pin(export_raw),
                "records":records}
 with bundle.open("x",encoding="utf-8",newline="\n") as f:
  json.dump(bundle_header,f,sort_keys=True,ensure_ascii=False,separators=(",",":"));f.write("\n")
 # Publish the whole original binary ZIP, then chunk its fresh Git readback.
 original_inner=inner.read_bytes()
 need(pin(original_inner)==export["archive"],"WHOLE_ARCHIVE_PREPUBLICATION_PIN")
 whole_pin,fresh_inner=t.publish(original_inner,"whole-original-inner-zip",True)
 need(whole_pin==export["archive"] and pin(fresh_inner)==export["archive"]
      and fresh_inner==original_inner,"WHOLE_ARCHIVE_FRESH_READBACK")
 fresh_path=output/"GIT_READBACK_Original_NewCases.zip"
 write_new(fresh_path,fresh_inner)
 whole_receipt={"published":whole_pin,"fresh_readback":pin(fresh_inner),
                "identical_original_bytes":True,"chunks_from_fresh_git_readback":True}
 write_new(output/"WHOLE_ARCHIVE_READBACK.json",encoded_json(whole_receipt))
 del original_inner,fresh_inner
 zip_chunks=publish_chunks(t,fresh_path,"original-inner-zip-base64")
 export_published=t.publish(export_raw,"original-EXPORT-json")
 text_chunks=publish_chunks(t,bundle,"original-text-bundle-base64")
 index={
  "schema":"root197-native69-data-only-publication-index-v1",
  "status":"EXACT_ORIGINAL_ARCHIVE_AND_TEXT_BYTES_PUBLISHED",
  "original":ORIGINAL,"recovery":provenance,"outer_artifact_pin":outer_pin,
  "api_receipts":[{"role":"original_artifact","pin":pin(artifact_raw),"text":artifact_raw.decode("utf-8")},
                  {"role":"original_run_in_progress","pin":pin(run_raw),"text":run_raw.decode("utf-8")},
                  {"role":"same_run_job_in_progress_original_steps_completed","pin":pin(jobs_raw),"text":jobs_raw.decode("utf-8")}],
  "outer_members":outer_inventory,
  "original_inner_member":inner_member,"original_export_member":export_member,
  "original_export_pin":export_published,"original_inner_archive":export["archive"],
  "whole_archive_git_publication_readback":whole_receipt,
  "verified_original_members":export["members"],
  "key_original_members":key_pins,
  "original_control":CONTROL_PIN,"original_reporter":REPORT_PIN,
  "text_selection":"All original cases/* non-.olean members plus original RESULT, dependency graph, native job clock and native job API JSON",
  "text_records":len(records),"original_text_bytes":text_total,
  "inner_zip_base64":zip_chunks,"text_bundle_base64":text_chunks,
  "all_members_verified":True,"all_published_blobs_full_readback":True,
  "proof_acceptance_qualified":False,"provider_admissions":[],
  "artifact_bytes_executed":False,"artifact_paths_extracted":False,
  "git_ref_or_commit_mutations":0,"budget_mutations":0
 }
 index_raw=encoded_json(index)
 need(len(index_raw)<=MAX_JSON,"INDEX_SIZE_LIMIT")
 write_new(output/"INDEX.json",index_raw)
 index_pin=t.publish(index_raw,"INDEX-json")
 publication={
  "schema":"root197-native69-data-only-publication-v1","status":index["status"],
  "original_artifact_id":ORIGINAL["artifact_id"],"original_run_id":ORIGINAL["run_id"],
  "original_head":ORIGINAL["head"],"outer_artifact_pin":outer_pin,
  "original_inner_archive":export["archive"],"original_export_pin":export_published,
  "whole_archive_git_publication_readback":whole_receipt,
  "index_pin":index_pin,"zip_chunks":len(zip_chunks["chunks"]),
  "text_chunks":len(text_chunks["chunks"]),"text_records":len(records),
  "inner_members":len(export["members"]),"recovery":provenance,
  "proof_acceptance_qualified":False,"budget_mutations":0
 }
 small=encoded_json(publication);need(len(small)<10000,"PUBLICATION_SIZE_LIMIT")
 write_new(output/"PUBLICATION.json",small)
 print("ROOT197_NATIVE69_DATA_ONLY_PUBLICATION "+small.decode("utf-8").strip(),flush=True)

if __name__=="__main__":
 try:
  main()
 except Exception as error:
  code=str(error) if isinstance(error,CustodyError) else "UNEXPECTED_"+type(error).__name__
  # Never print exception messages, signed URLs, request headers, or credentials.
  print("ROOT197_NATIVE69_DATA_ONLY_ERROR "+json.dumps({"status":"FAILED_DATA_ONLY",
        "code":code,"proof_acceptance_qualified":False},separators=(",",":")),flush=True)
  raise SystemExit(1)
