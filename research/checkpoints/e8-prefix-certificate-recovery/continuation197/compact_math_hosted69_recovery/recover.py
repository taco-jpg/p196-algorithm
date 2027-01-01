#!/usr/bin/env python3
"""DATA_ONLY recovery of completed Native69 archives and every text; no artifact execution."""
import argparse, base64, datetime, hashlib, json, os, re, ssl, stat, sys, time
import urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path

REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO + "/"
ORIGINAL = json.loads(r'''{"artifact_id":18369401798,"artifact_name":"root197-compact-math-original69-53061084405-attempt-1","artifact_bytes":2946877,"artifact_sha256":"8ce9b976a8f853ad95a02a95ab22547a39172ef708eed3cff069ac8b922f6933","metadata_artifact_id":18368313819,"metadata_artifact_name":"root197-native69-publication-53061084405-attempt-1","metadata_artifact_bytes":8530874,"metadata_artifact_sha256":"247a9da3505018e736e4a111014cabed655a66b215d4cf1f66a2370e403867f6","run_id":53061084405,"head":"48f6c4d0dfc679a61d10288376ad0db10363a3c9","run_attempt":1,"native_job_id":164305995825,"native_job_name":"native","native_job_started_at":"2027-01-01T00:18:16Z","native_job_completed_at":"2027-01-01T00:19:27Z","native_job_conclusion":"failure","observed_seconds":71,"reserved_charge_seconds":72,"workflow_path":".github/workflows/root197-compact-math-native69.yml","branch":"ci/root197-compact-math-native69","metadata_file_count":181}''')
CONTROL_PIN = json.loads(r'''{"git_blob":"a42c277090c34fd8d79ebe5fbe33a475abb086be","bytes":253220,"sha256":"7237052e4133a9c0b743833fe4a9aa19c351d79ddba751f60e8ffa11e8b1a8ac"}''')
REPORT_PIN = json.loads(r'''{"git_blob":"4f5f14aa81a746c310e0dba2aa00f50267818a13","bytes":4915,"sha256":"2faa2b4fbb20c9784c6c857de541064f5fa69124cdbcdc4939809c778acb058f"}''')
EXPECTED_SUMMARY = json.loads(r'''{"archive":{"bytes":2890037,"git_blob":"678eaff3a12e015a862729483f5745de4441181f","sha256":"50aedd740404725f29f92d83fa42190dc9ab7425b5dfff54da3f9d1dbeb4b6ec"},"archive_filename":"Root197_Native69_Original_NewCases.zip","case_preview_limit":64,"cases":[{"error_preview":"Official same-object replay failed","error_preview_truncated":false,"error_type":"RuntimeError","id":"compact-donor-bzero-actual-window-native69","module":"CompactDonorBZeroActualWindow","original_result":{"bytes":153638,"git_blob":"712d2607cf5e9506d10f58edc4f4bdf28c4620c8","sha256":"7fd9f74cefa7a0ce2f266c8cb88c1ee8f7567b40cf4a578a374d2af7837c4afd"},"reported_status":"STOPPED_NO_ACCEPTANCE","stages":[{"exit_code":0,"stage":"strict-build","status":"PASS"},{"exit_code":-9,"stage":"official-same-object-replay","status":"FAILED"}]}],"cases_omitted":0,"export":{"bytes":53280,"git_blob":"4948ddc7fbb37be31eccdb8bd28a2d06344b8f28","sha256":"910f103dc96d6cd80da2792ade80b811f21f19ad8392e5360d9e263fc18a3e3b"},"member_count":193,"original_graph":{"bytes":2091,"git_blob":"3e83667b665874c4ae127a8192ebca347370d247","sha256":"8739e40eebbc20b4c69fbe18b40b3bc0400b4f281597625e09d0cc986e4484e4"},"original_result":{"bytes":318396,"git_blob":"f5f1c6be7103db84ea2acd08de6c1dd529000d22","sha256":"f0a9966a32814f89961ceebc391e1845ed91cd416f006ea4aac1af322731aa69"},"purpose":"REPORTED_OUTCOMES_NOT_ACCEPTANCE","queued_case_count":2,"reported_case_count":1,"reported_head":"48f6c4d0dfc679a61d10288376ad0db10363a3c9","reported_run_attempt":1,"reported_run_id":53061084405,"reported_status":"STOPPED_WITH_EXACT_CASE_RESULTS","reported_status_counts":{"OTHER":0,"PASS_STRICT_REPLAY_FULL_AUDIT":0,"STOPPED_NO_ACCEPTANCE":1,"UNENTERED_DEPENDENCY":0},"schema":"root197-native-bounded-summary-v1","summary_error":null}''')
RECOVERY_IDENTITY = json.loads(r'''{"recovery_id":"root197-native69-data-recovery","branch":"ci/root197-native69-data-recovery","packet_path":"research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted69_recovery","workflow_path":".github/workflows/root197-native69-data-recovery.yml","job":"recover"}''')
RECOVERY_RUN = 0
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
                          "actions/artifacts/"+str(ORIGINAL["metadata_artifact_id"]),
                          "actions/runs/"+str(ORIGINAL["run_id"]),
                          "actions/runs/"+str(ORIGINAL["run_id"])+"/attempts/1/jobs",
                          "actions/runs/"+str(RECOVERY_RUN)+"/attempts/1/jobs",
                          "git/ref/heads/"+ORIGINAL["branch"])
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
 def download(self,destination,artifact):
  path="actions/artifacts/"+str(artifact["artifact_id"])+"/zip"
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
   if length is not None: need(int(length)==artifact["artifact_bytes"],"DOWNLOAD_HEADER_SIZE")
   while True:
    self.timeout()
    b=response.read(1024*1024)
    if not b: break
    count+=len(b);need(count<=artifact["artifact_bytes"],"DOWNLOAD_SIZE_LIMIT")
    digest.update(b);f.write(b)
  need(count==artifact["artifact_bytes"] and digest.hexdigest()==artifact["artifact_sha256"],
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
 return not name.endswith(".olean")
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

def timestamp(value):
 need(isinstance(value,str),"API_TIMESTAMP")
 dt=datetime.datetime.fromisoformat(value.replace("Z","+00:00"))
 need(dt.tzinfo is not None,"API_TIMESTAMP_ZONE")
 return dt
def validate_artifact_api(artifact,metadata=False):
 prefix="metadata_" if metadata else ""
 need(artifact.get("id")==ORIGINAL[prefix+"artifact_id"]
      and artifact.get("name")==ORIGINAL[prefix+"artifact_name"]
      and artifact.get("size_in_bytes")==ORIGINAL[prefix+"artifact_bytes"]
      and artifact.get("digest")=="sha256:"+ORIGINAL[prefix+"artifact_sha256"]
      and artifact.get("expired") is False,"EXACT_ORIGINAL_ARTIFACT_METADATA")
 wr=artifact.get("workflow_run",{})
 need(wr.get("id")==ORIGINAL["run_id"] and wr.get("head_sha")==ORIGINAL["head"]
      and wr.get("repository_id")==1417407400 and wr.get("head_repository_id")==1417407400,
      "EXACT_ORIGINAL_ARTIFACT_RUN_HEAD")
 need(timestamp(artifact.get("expires_at"))>datetime.datetime.now(datetime.timezone.utc),"ORIGINAL_ARTIFACT_EXPIRED")
def validate_metadata_archive(path,original_records):
 by_pin={(r["pin"]["git_blob"],r["pin"]["bytes"],r["pin"]["sha256"]):r for r in original_records}
 records=[];inventory=[];unique_bytes=0
 with zipfile.ZipFile(path,"r") as z:
  infos=zip_inventory(z)
  need(sum(not i.is_dir() for i in infos.values())==ORIGINAL["metadata_file_count"],
       "ORIGINAL_METADATA_FILE_COUNT")
  for name,item in infos.items():
   if item.is_dir():
    inventory.append({"path":name,"directory":True,"bytes":0});continue
   actual,data=member_pin(z,item,True)
   text=data.decode("utf-8");need(text.encode("utf-8")==data,"METADATA_TEXT_ROUNDTRIP")
   inventory.append({"path":name,"directory":False,"pin":actual})
   key=(actual["git_blob"],actual["bytes"],actual["sha256"])
   if key in by_pin:
    records.append({"path":name,"pin":actual,"same_bytes_as_original_path":by_pin[key]["path"]})
   else:
    unique_bytes+=len(data);need(unique_bytes<=MAX_TEXT_TOTAL,"METADATA_TEXT_TOTAL")
    records.append({"path":name,"pin":actual,"text":text})
 return records,unique_bytes,inventory
def publish_whole_archive(transport,path,expected,label):
 raw=path.read_bytes();need(pin(raw)==expected,"WHOLE_ARCHIVE_PREPUBLICATION_PIN")
 published,fresh=transport.publish(raw,label,True)
 need(published==expected and pin(fresh)==expected and fresh==raw,"WHOLE_ARCHIVE_FRESH_READBACK")
 fresh_path=transport.output/("GIT_READBACK_"+label+".zip")
 write_new(fresh_path,fresh)
 return {"published":published,"fresh_readback":pin(fresh),"identical_original_bytes":True},fresh_path

def main():
 global DEADLINE,RECOVERY_RUN
 process_start=time.monotonic();DEADLINE=process_start+40
 ap=argparse.ArgumentParser()
 ap.add_argument("--output-dir",required=True)
 ap.add_argument("--control",required=True)
 ap.add_argument("--binding",required=True)
 args=ap.parse_args()
 need(os.environ.get("GITHUB_REPOSITORY")==REPO and os.environ.get("GITHUB_RUN_ATTEMPT")=="1"
      and os.environ.get("GITHUB_EVENT_NAME")=="push"
      and os.environ.get("GITHUB_JOB")=="recover","RECOVERY_ENVIRONMENT")
 head=os.environ.get("GITHUB_SHA","");run=os.environ.get("GITHUB_RUN_ID","")
 need(re.fullmatch(r"[0-9a-f]{40}",head) is not None and run.isdigit() and int(run)>0
      and int(run)!=ORIGINAL["run_id"],"DISTINCT_RECOVERY_RUN")
 RECOVERY_RUN=int(run)
 control_raw=Path(args.control).read_bytes();need(len(control_raw)<=MAX_JSON,"CONTROL_LIMIT")
 c=parse(control_raw);control_pin=parse(os.environ.get("P196_RECOVERY_CONTROL_PIN","").encode("utf-8"))
 need(valid_pin(control_pin) and pin(control_raw)==control_pin,"FROZEN_RECOVERY_CONTROL")
 need(c.get("schema")=="root197-native69-completed-data-recovery01-control-v1"
      and c.get("repository")==REPO and c.get("repository_id")==1417407400,"RECOVERY_CONTROL_SCHEMA")
 for k in ("recovery_id","branch","packet_path","workflow_path"):
  need(c.get(k)==RECOVERY_IDENTITY[k],"RECOVERY_IDENTITY:"+k)
 need(os.environ.get("GITHUB_REF")=="refs/heads/"+c["branch"],"OWNED_RECOVERY_REF")
 need(c.get("job_name")=="recover" and c.get("job_timeout_seconds")==60
      and c.get("process_timeout_seconds")==40 and c.get("after_child_reserve_seconds")==12,
      "RECOVERY_TIMING_CONTRACT")
 need(c.get("original")==ORIGINAL and c.get("original_control")==CONTROL_PIN
      and c.get("original_report")==REPORT_PIN and c.get("original_summary")==EXPECTED_SUMMARY,
      "EXACT_COMPLETED_ORIGINAL_INPUTS")
 prior=c.get("original_budget",{})
 need(prior.get("original_seconds")==19800 and prior.get("next_debit_seconds")==19652
      and prior.get("next_remaining_seconds")==148,"PRIOR_SETTLED_BUDGET")
 need(c.get("original69_prospective_charge_seconds")==72
      and c.get("recovery_prospective_max_seconds")==76,"UNSETTLED_ORIGINAL_RESERVATION_SPLIT")
 need(c.get("files",{}).get("recover.py")==file_pin(Path(__file__).resolve()),"FROZEN_RECOVERY_SOURCE")
 bound_raw=Path(args.binding).read_bytes();need(len(bound_raw)<=MAX_JSON,"BINDING_LIMIT");bound=parse(bound_raw)
 need(bound.get("status")=="EXACT_DATA_ONLY_ACTIVATION_BOUND" and bound.get("head")==head
      and bound.get("run_id")==RECOVERY_RUN and bound.get("run_attempt")==1
      and bound.get("control")==control_pin and bound.get("recovery_id")==c["recovery_id"],
      "EXACT_GENERIC_DATA_ONLY_BINDING")
 need(re.fullmatch(r"[0-9a-f]{40}",bound.get("parent","")) is not None
      and valid_pin(bound.get("workflow")) and valid_pin(bound.get("activation")),
      "RECOVERY_PROVENANCE_PINS")
 token=os.environ.get("P196_RECOVERY_TOKEN","")
 need(bool(token) and "\r" not in token and "\n" not in token,"RECOVERY_TOKEN")
 output=Path(args.output_dir).absolute()
 need(not output.exists() and not output.is_symlink(),"FRESH_OUTPUT_DIRECTORY")
 output.mkdir(parents=True,exist_ok=False)
 write_new(output/"RECOVERY_CONTROL.json",control_raw);write_new(output/"ACTIVATION_BOUND.json",bound_raw)
 t=Transport(token,output)
 recovery_jobs_raw,recovery_jobs=t.api("actions/runs/"+run+"/attempts/1/jobs")
 write_new(output/"RECOVERY_JOBS_API_AT_ENTRY.json",recovery_jobs_raw)
 need(recovery_jobs.get("total_count")==1 and len(recovery_jobs.get("jobs",[]))==1,
      "EXACT_ONE_RECOVERY_JOB")
 rjob=recovery_jobs["jobs"][0]
 need(rjob.get("name")=="recover" and rjob.get("run_id")==RECOVERY_RUN and rjob.get("head_sha")==head
      and rjob.get("status")=="in_progress" and rjob.get("completed_at") is None
      and rjob.get("conclusion") is None,"ACTUAL_RECOVERY_JOB_IDENTITY")
 now_utc=datetime.datetime.now(datetime.timezone.utc);recovery_start=timestamp(rjob.get("started_at"))
 elapsed=(now_utc-recovery_start).total_seconds();need(elapsed>=0,"RECOVERY_CLOCK_ORDER")
 # This reserves original69's observed72 seconds without settling the ledger.
 remaining_global=148-72-elapsed-1;remaining_job=60-elapsed-1
 available=min(remaining_global-12,remaining_job-12,40-(time.monotonic()-process_start))
 need(available>0,"NO_RECOVERY_CUSTODY_WINDOW");DEADLINE=min(DEADLINE,time.monotonic()+available)
 run_raw,original_run=t.api("actions/runs/"+str(ORIGINAL["run_id"]))
 write_new(output/"ORIGINAL_RUN_API.json",run_raw)
 jobs_raw,jobs=t.api("actions/runs/"+str(ORIGINAL["run_id"])+"/attempts/1/jobs")
 write_new(output/"ORIGINAL_JOBS_API.json",jobs_raw)
 need(original_run.get("id")==ORIGINAL["run_id"] and original_run.get("head_sha")==ORIGINAL["head"]
      and original_run.get("run_attempt")==1 and original_run.get("status")=="completed"
      and original_run.get("conclusion")=="failure" and original_run.get("path")==ORIGINAL["workflow_path"]
      and original_run.get("repository",{}).get("id")==1417407400
      and original_run.get("repository",{}).get("full_name")==REPO,"COMPLETED_ORIGINAL_RUN")
 need(jobs.get("total_count")==1 and len(jobs.get("jobs",[]))==1,"EXACT_ONE_ORIGINAL_JOB")
 job=jobs["jobs"][0]
 need(job.get("id")==ORIGINAL["native_job_id"] and job.get("name")=="native"
      and job.get("run_id")==ORIGINAL["run_id"] and job.get("head_sha")==ORIGINAL["head"]
      and job.get("status")=="completed" and job.get("conclusion")=="failure"
      and job.get("started_at")==ORIGINAL["native_job_started_at"]
      and job.get("completed_at")==ORIGINAL["native_job_completed_at"],"EXACT_COMPLETED_ORIGINAL_JOB")
 observed=(timestamp(job["completed_at"])-timestamp(job["started_at"])).total_seconds()
 need(observed==71 and observed+1==72,"ORIGINAL69_OBSERVED_RESERVATION")
 required=[("Verify the original cases once in dependency order","failure"),
           ("Preserve original bytes and expose the bounded summary","success"),
           ("Preserve the complete original compact artifact","success"),
           ("Bind both controls and the exact activation","success"),
           ("Publish complete original bytes as ordinary data blobs","failure"),
           ("Preserve publication and activation custody metadata","success"),
           ("Delete only this unchanged temporary ref after evidence upload","success")]
 previous_number=0;previous_end=timestamp(job["started_at"])
 for name,conclusion in required:
  found=[s for s in job.get("steps",[]) if s.get("name")==name]
  need(len(found)==1,"UNIQUE_COMPLETED_ORIGINAL_STEP:"+name);step=found[0]
  need(step.get("status")=="completed" and step.get("conclusion")==conclusion
       and type(step.get("number")) is int and step["number"]>previous_number,
       "COMPLETED_ORIGINAL_STEP_STATE:"+name)
  started=timestamp(step.get("started_at"));ended=timestamp(step.get("completed_at"))
  need(previous_end<=started<=ended<=timestamp(job["completed_at"]),"ORIGINAL_STEP_TIMESTAMPS")
  previous_number=step["number"];previous_end=ended
 original_ref_path="git/ref/heads/"+ORIGINAL["branch"]
 try:
  t.api(original_ref_path)
 except urllib.error.HTTPError as error:
  need(error.code==404,"ORIGINAL_OWNED_REF_HTTP")
  original_ref={"path":original_ref_path,"http_status":404}
 else: raise CustodyError("ORIGINAL_OWNED_REF_STILL_PRESENT")
 write_new(output/"ORIGINAL_OWNED_REF.json",encoded_json(original_ref))
 artifact_raw,artifact=t.api("actions/artifacts/"+str(ORIGINAL["artifact_id"]))
 write_new(output/"ORIGINAL_ARTIFACT_API.json",artifact_raw);validate_artifact_api(artifact)
 metadata_raw,metadata=t.api("actions/artifacts/"+str(ORIGINAL["metadata_artifact_id"]))
 write_new(output/"ORIGINAL_METADATA_ARTIFACT_API.json",metadata_raw);validate_artifact_api(metadata,True)
 provenance={"repository":REPO,"original_head":ORIGINAL["head"],"original_run_id":ORIGINAL["run_id"],
             "recovery_head":head,"recovery_run_id":RECOVERY_RUN,"recovery_run_attempt":1,
             "recovery_job_id":rjob["id"],"recovery_job_started_at":rjob["started_at"],
             "source":file_pin(Path(__file__).resolve()),"control":control_pin,"binding":pin(bound_raw),
             "mode":"DATA_ONLY_RECOVERY_OF_COMPLETED_ORIGINAL69",
             "original69_observed_seconds":71,"original69_reserved_charge_seconds":72,
             "prior_settled_remaining_seconds":148,"prospective_remaining_after_original69":76,
             "recovery_deadline_monotonic":DEADLINE,"recovery_charge":"ROOT_ONCE_AFTER_COMPLETED_RECOVERY",
             "budget_mutations":0,"proof_acceptance_qualified":False}
 write_new(output/"RECOVERY_CONTEXT.json",encoded_json(provenance))
 outer=output/"ORIGINAL_OUTER_ARTIFACT.zip"
 t.download(outer,{"artifact_id":ORIGINAL["artifact_id"],"artifact_bytes":ORIGINAL["artifact_bytes"],
                   "artifact_sha256":ORIGINAL["artifact_sha256"]})
 outer_pin=file_pin(outer)
 need(outer_pin["bytes"]==ORIGINAL["artifact_bytes"] and outer_pin["sha256"]==ORIGINAL["artifact_sha256"],"OUTER_PIN")
 inner=output/INNER_NAME
 with zipfile.ZipFile(outer,"r") as z:
  infos=zip_inventory(z);suffix="exports/"+INNER_NAME
  candidates=[n for n,i in infos.items() if not i.is_dir() and (n==suffix or n.endswith("/"+suffix))]
  need(len(candidates)==1,"UNIQUE_ORIGINAL_INNER_ZIP")
  inner_member=candidates[0];prefix=inner_member[:-len(suffix)]
  export_member=prefix+"exports/EXPORT.json";summary_member=prefix+"exports/SUMMARY.json"
  need([n for n,i in infos.items() if not i.is_dir() and
        (n=="exports/EXPORT.json" or n.endswith("/exports/EXPORT.json"))]==[export_member],
       "UNIQUE_MATCHING_ORIGINAL_EXPORT")
  export_raw=read_member(z,infos[export_member],MAX_JSON);export=parse(export_raw)
  need(summary_member in infos and parse(read_member(z,infos[summary_member],32768))==EXPECTED_SUMMARY,
       "ORIGINAL_UPLOADED_SUMMARY")
  copy_member(z,infos[inner_member],inner,MAX_INNER)
  outer_inventory=[{"path":n,"bytes":i.file_size,"compressed_bytes":i.compress_size,
                    "crc32":i.CRC,"directory":i.is_dir()} for n,i in infos.items()]
 write_new(output/"EXPORT.json",export_raw)
 need(pin(export_raw)==EXPECTED_SUMMARY["export"] and export["archive"]==EXPECTED_SUMMARY["archive"]
      and len(export["members"])==193,"SUMMARY_EXPORT_JOIN")
 records,text_total,key_pins=validate_original(inner,export)
 need(key_pins["evidence/RESULT.json"]==EXPECTED_SUMMARY["original_result"]
      and key_pins["evidence/DEPENDENCY_GRAPH_VALIDATED.json"]==EXPECTED_SUMMARY["original_graph"],"SUMMARY_RESULT_GRAPH_JOIN")
 metadata_zip=output/"ORIGINAL_METADATA_ARTIFACT.zip"
 t.download(metadata_zip,{"artifact_id":ORIGINAL["metadata_artifact_id"],
                          "artifact_bytes":ORIGINAL["metadata_artifact_bytes"],
                          "artifact_sha256":ORIGINAL["metadata_artifact_sha256"]})
 metadata_pin=file_pin(metadata_zip)
 metadata_records,metadata_unique_bytes,metadata_inventory=validate_metadata_archive(metadata_zip,records)
 bundle=output/"ORIGINAL_TEXT_BUNDLE.json"
 bundle_header={"schema":"root197-native69-complete-original-and-metadata-text-bundle-v1",
                "original":ORIGINAL,"original_inner_archive":export["archive"],
                "original_metadata_archive":metadata_pin,"original_export":pin(export_raw),
                "records":records,"metadata_records":metadata_records}
 with bundle.open("x",encoding="utf-8",newline="\n") as f:
  json.dump(bundle_header,f,sort_keys=True,ensure_ascii=False,separators=(",",":"));f.write("\n")
 whole_receipt,fresh_path=publish_whole_archive(t,inner,export["archive"],"original-inner")
 write_new(output/"WHOLE_ARCHIVE_READBACK.json",encoded_json(whole_receipt))
 metadata_receipt,metadata_fresh=publish_whole_archive(t,metadata_zip,metadata_pin,"original-metadata")
 write_new(output/"WHOLE_METADATA_READBACK.json",encoded_json(metadata_receipt))
 zip_chunks=publish_chunks(t,fresh_path,"original-inner-zip-base64")
 export_published=t.publish(export_raw,"original-EXPORT-json")
 text_chunks=publish_chunks(t,bundle,"all-original-and-metadata-texts-base64")
 index={"schema":"root197-native69-completed-data-recovery-index-v1",
        "status":"EXACT_COMPLETED_ORIGINAL_ARCHIVES_AND_ALL_TEXT_BYTES_PUBLISHED",
        "original":ORIGINAL,"recovery":provenance,"outer_artifact_pin":outer_pin,
        "api_receipts":[{"role":"original_artifact","pin":pin(artifact_raw),"text":artifact_raw.decode("utf-8")},
                        {"role":"original_metadata_artifact","pin":pin(metadata_raw),"text":metadata_raw.decode("utf-8")},
                        {"role":"completed_original_run","pin":pin(run_raw),"text":run_raw.decode("utf-8")},
                        {"role":"completed_original_job","pin":pin(jobs_raw),"text":jobs_raw.decode("utf-8")},
                        {"role":"actual_recovery_job_at_entry","pin":pin(recovery_jobs_raw),"text":recovery_jobs_raw.decode("utf-8")}],
        "original_owned_ref_absent":original_ref,"outer_members":outer_inventory,
        "original_inner_member":inner_member,"original_export_member":export_member,
        "original_export_pin":export_published,"original_inner_archive":export["archive"],
        "whole_archive_git_publication_readback":whole_receipt,
        "original_metadata_archive":metadata_pin,"whole_metadata_git_publication_readback":metadata_receipt,
        "verified_original_members":export["members"],"verified_metadata_members":metadata_inventory,
        "key_original_members":key_pins,"original_control":CONTROL_PIN,"original_reporter":REPORT_PIN,
        "text_selection":"Every original non-.olean member and every metadata-archive file, with exact-pin aliases for identical original text bytes",
        "text_records":len(records),"original_text_bytes":text_total,
        "metadata_text_records":len(metadata_records),"metadata_unique_text_bytes":metadata_unique_bytes,
        "inner_zip_base64":zip_chunks,"text_bundle_base64":text_chunks,
        "all_members_verified":True,"all_published_blobs_full_readback":True,
        "proof_acceptance_qualified":False,"provider_admissions":[],
        "artifact_bytes_executed":False,"artifact_paths_extracted":False,
        "git_ref_or_commit_mutations":0,"budget_mutations":0}
 index_raw=encoded_json(index);need(len(index_raw)<=MAX_JSON,"INDEX_SIZE_LIMIT")
 write_new(output/"INDEX.json",index_raw);index_pin=t.publish(index_raw,"INDEX-json")
 publication={"schema":"root197-native69-completed-data-recovery-v1","status":index["status"],
              "original_artifact_id":ORIGINAL["artifact_id"],"original_metadata_artifact_id":ORIGINAL["metadata_artifact_id"],
              "original_run_id":ORIGINAL["run_id"],"original_head":ORIGINAL["head"],
              "outer_artifact_pin":outer_pin,"original_inner_archive":export["archive"],
              "original_export_pin":export_published,"whole_archive_git_publication_readback":whole_receipt,
              "whole_metadata_git_publication_readback":metadata_receipt,"index_pin":index_pin,
              "zip_chunks":len(zip_chunks["chunks"]),"text_chunks":len(text_chunks["chunks"]),
              "zip_chunk_pins":[x["pin"] for x in zip_chunks["chunks"]],
              "text_chunk_pins":[x["pin"] for x in text_chunks["chunks"]],
              "text_records":len(records),"metadata_text_records":len(metadata_records),
              "inner_members":len(export["members"]),"recovery":provenance,
              "proof_acceptance_qualified":False,"budget_mutations":0}
 small=encoded_json(publication);need(len(small)<10000,"PUBLICATION_SIZE_LIMIT")
 write_new(output/"PUBLICATION.json",small)
 print("ROOT197_NATIVE69_COMPLETED_DATA_RECOVERY "+small.decode("utf-8").strip(),flush=True)

if __name__=="__main__":
 try:
  main()
 except Exception as error:
  code=str(error) if isinstance(error,CustodyError) else "UNEXPECTED_"+type(error).__name__
  # Never print exception messages, signed URLs, request headers, or credentials.
  print("ROOT197_NATIVE69_DATA_ONLY_ERROR "+json.dumps({"status":"FAILED_DATA_ONLY",
        "code":code,"proof_acceptance_qualified":False},separators=(",",":")),flush=True)
  raise SystemExit(1)
