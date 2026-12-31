#!/usr/bin/env python3
"""Recover immutable original136 records; execute no Lean or source code."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, tempfile, urllib.error, urllib.parse, urllib.request, zipfile
REPO="taco-jpg/p196-algorithm"
ORIGINAL_COMMIT="1e6d4051722f997150ebdcebe0bc3c9ffa652b01"
ORIGINAL_RUN=53033360374
ORIGINAL_ARTIFACT=18357652564
ORIGINAL_NAME="p196-2fda-native135-original-53033360374-1"
ORIGINAL_SIZE=278315908
ORIGINAL_SHA256="a43c1966b36d4ea13ee20b5a5b846925eeb984dbf563a9105d1f22fa40ac6157"
OPERATION="2fda-original136-immutable-artifact-recovery"
PACKET=Path("research/checkpoints/2fda-native-symbolic/checkpoint162_recover136")
WORKFLOW=Path(".github/workflows/2fda-original136-artifact-recovery.yml")
API="https://api.github.com/repos/"+REPO
MAX_BLOB=90*1024*1024
PART_BYTES=1024*1024
api_counts={"GET":0,"POST":0}
token=os.environ["GH_TOKEN"]

def pin(raw):
 return {"blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}

def wire(value):
 return (json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode("utf-8")

class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,req,fp,code,msg,headers,newurl):
  return None

def api(method,suffix,payload=None,redirect=False):
 allowed_get={"/actions/runs/"+str(ORIGINAL_RUN),"/actions/artifacts/"+str(ORIGINAL_ARTIFACT),"/actions/artifacts/"+str(ORIGINAL_ARTIFACT)+"/zip"}
 assert (method=="GET" and (suffix in allowed_get or re.fullmatch(r"/git/trees/[0-9a-f]{40}\?recursive=1",suffix))) or (method=="POST" and suffix in {"/git/blobs","/git/trees"})
 data=None if payload is None else json.dumps(payload,ensure_ascii=False).encode("utf-8")
 req=urllib.request.Request(API+suffix,data=data,method=method,headers={"Authorization":"Bearer "+token,"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","Content-Type":"application/json"})
 api_counts[method]+=1
 try:
  with urllib.request.build_opener(NoRedirect()).open(req,timeout=120) as response:
   if redirect:raise RuntimeError("Expected authenticated artifact redirect")
   return json.load(response)
 except urllib.error.HTTPError as exc:
  if redirect and exc.code in (301,302,303,307,308):
   location=exc.headers.get("Location","");parsed=urllib.parse.urlparse(location)
   assert parsed.scheme=="https" and parsed.hostname and (parsed.hostname.endswith(".blob.core.windows.net") or parsed.hostname.endswith(".githubusercontent.com"))
   return location
  raise RuntimeError("GitHub operation failed: "+method+" "+suffix+" status="+str(exc.code)) from None

def publish_blob(raw):
 assert len(raw)<=MAX_BLOB
 p=pin(raw)
 response=api("POST","/git/blobs",{"content":raw.decode("utf-8"),"encoding":"utf-8"})
 assert response["sha"]==p["blob"]
 return p

def parts(raw):
 start=0
 while start<len(raw):
  end=min(start+PART_BYTES,len(raw))
  while end<len(raw) and raw[end]&0xC0==0x80:end-=1
  assert end>start
  chunk=raw[start:end];chunk.decode("utf-8")
  yield start,end,chunk
  start=end

def main():
 assert os.environ["GITHUB_REPOSITORY"]==REPO and os.environ["GITHUB_EVENT_NAME"]=="push"
 assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 activation=json.loads((PACKET/"ACTIVATE.json").read_text())
 assert activation["operation_id"]==OPERATION and activation["original_commit"]==ORIGINAL_COMMIT
 assert activation["original_run_id"]==ORIGINAL_RUN and activation["original_artifact_id"]==ORIGINAL_ARTIFACT
 assert activation["script"]==pin(Path(__file__).read_bytes()) and activation["workflow"]==pin(WORKFLOW.read_bytes())
 assert activation["native_execution_permitted"] is False
 original=api("GET","/actions/runs/"+str(ORIGINAL_RUN))
 assert original["head_sha"]==ORIGINAL_COMMIT and original["run_attempt"]==1
 assert original["status"]=="completed" and original["event"]=="push"
 artifact=api("GET","/actions/artifacts/"+str(ORIGINAL_ARTIFACT))
 assert artifact["id"]==ORIGINAL_ARTIFACT and artifact["name"]==ORIGINAL_NAME
 assert artifact["size_in_bytes"]==ORIGINAL_SIZE and artifact["expired"] is False
 assert artifact["digest"]=="sha256:"+ORIGINAL_SHA256
 assert artifact["workflow_run"]["id"]==ORIGINAL_RUN and artifact["workflow_run"]["head_sha"]==ORIGINAL_COMMIT
 location=api("GET","/actions/artifacts/"+str(ORIGINAL_ARTIFACT)+"/zip",redirect=True)
 files,catalog,object_carriers={ },[],[]
 with tempfile.TemporaryDirectory(prefix="p196-original136-evidence-") as temp:
  archive=Path(temp)/"original.zip";digest=hashlib.sha256();count=0
  # Signed storage receives no GitHub Authorization header.
  try:
   request=urllib.request.Request(location,headers={"User-Agent":"p196-original-evidence"})
   with urllib.request.urlopen(request,timeout=120) as response,archive.open("wb") as output:
    while True:
     chunk=response.read(1024*1024)
     if not chunk:break
     count+=len(chunk);assert count<=ORIGINAL_SIZE
     digest.update(chunk);output.write(chunk)
  except Exception:
   raise RuntimeError("Original artifact transfer failed; no evidence accepted") from None
  assert count==ORIGINAL_SIZE and digest.hexdigest()==ORIGINAL_SHA256
  with zipfile.ZipFile(archive) as zipped:
   names=zipped.namelist();assert len(names)==len(set(names))
   candidates=[n for n in names if n=="original136-export/index.json" or n.endswith("/original136-export/index.json")]
   assert len(candidates)==1
   index_name=candidates[0];prefix=index_name[:-len("index.json")]
   index_raw=zipped.read(index_name);index=json.loads(index_raw)
   assert index["commit"]==ORIGINAL_COMMIT and index["run_id"]==ORIGINAL_RUN
   assert index["run_attempt"]==1 and index["export_invocations"]==1
   assert index["provider_compilations"]==0 and index["provider_replays"]==0
   assert 0<len(index["records"])<=512
   assert len({r["path"] for r in index["records"]})==len(index["records"])
   files["index.json"]=index_raw;original_summary=None
   for row in index["records"]:
    assert re.fullmatch(r"record-[0-9]{4}\.json",row["file"])
    path=PurePosixPath(row["path"])
    assert not path.is_absolute() and ".." not in path.parts and str(path)==row["path"]
    record_raw=zipped.read(prefix+row["file"]);assert pin(record_raw)==row["record"]
    record=json.loads(record_raw)
    assert record["path"]==row["path"] and record["encoding"]==row["encoding"] and record["raw"]==row["raw"]
    if row["encoding"]=="utf-8":
     raw=record["data"].encode("utf-8");evidence_path="evidence/"+row["path"];evidence_body=raw
     if row["path"]=="summary.json":original_summary=json.loads(record["data"])
    else:
     assert row["encoding"]=="base64" and row["path"].endswith(".olean")
     raw=base64.b64decode(record["data"],validate=True)
     evidence_path="evidence/"+row["path"]+".base64.txt";evidence_body=record["data"].encode("ascii")
     object_carriers.append({"path":row["path"],"object":row["raw"],"carrier":pin(evidence_body),"carrier_relative_path":evidence_path})
    assert pin(raw)==row["raw"]
    record_path="records/"+row["file"];files[record_path]=record_raw;files[evidence_path]=evidence_body
    transport_parts=[]
    if len(record_raw)>PART_BYTES:
     for number,(start,end,chunk) in enumerate(parts(record_raw)):
      name="transport/"+row["file"]+"/part-"+str(number).zfill(4)+".jsonpart"
      files[name]=chunk
      transport_parts.append({"path":name,"start":start,"end_exclusive":end,"pin":pin(chunk)})
    else:
     transport_parts.append({"path":record_path,"start":0,"end_exclusive":len(record_raw),"pin":row["record"]})
    catalog.append({"row":row,"record_path":record_path,"evidence_path":evidence_path,"evidence_pin":pin(evidence_body),"record_parts":transport_parts,"original_raw_verified":True})
   assert original_summary is not None and len(original_summary["targets"])==11
 # Only immutable Git blob/tree endpoints are writable; no ref/commit mutation exists.
 tree,batch,batch_bytes=None,[],0
 def flush(entries,base):
  payload={"tree":entries}
  if base:payload["base_tree"]=base
  response=api("POST","/git/trees",payload);assert re.fullmatch(r"[0-9a-f]{40}",response["sha"])
  return response["sha"]
 for name,raw in sorted(files.items()):
  entry={"path":name,"mode":"100644","type":"blob"}
  if len(raw)>1500000:entry["sha"]=publish_blob(raw)["blob"]
  else:entry["content"]=raw.decode("utf-8")
  size=len(json.dumps(entry,ensure_ascii=False).encode("utf-8"))
  if batch and batch_bytes+size>2000000:
   tree=flush(batch,tree);batch,batch_bytes=[],0
  batch.append(entry);batch_bytes+=size
 if batch:tree=flush(batch,tree)
 readback=api("GET","/git/trees/"+tree+"?recursive=1");assert readback["truncated"] is False
 observed={x["path"]:x for x in readback["tree"] if x["type"]=="blob"};assert set(observed)==set(files)
 for name,raw in files.items():
  expected=pin(raw);assert observed[name]["sha"]==expected["blob"] and observed[name]["size"]==expected["bytes"]
 receipt={"schema":"p196.original136.immutable-artifact-transport.v1","operation_id":OPERATION,
  "status":"COMPLETE_ORIGINAL_ARTIFACT_BYTES_PUBLISHED","original_commit":ORIGINAL_COMMIT,
  "original_run_id":ORIGINAL_RUN,"original_job_id":164214995336,"original_attempt":1,
  "original_artifact":artifact,"zip_sha256":ORIGINAL_SHA256,"zip_bytes":ORIGINAL_SIZE,
  "original_export_index":pin(index_raw),"archive_tree":tree,"catalog":catalog,
  "object_carriers":object_carriers,
  "archive_files":[{"path":name,"pin":pin(raw)} for name,raw in sorted(files.items())],
  "original_results":[{"key":r["target"]["key"],"status":r["status"]} for r in original_summary["targets"]],
  "recovery_commit":os.environ["GITHUB_SHA"],"recovery_run_id":int(os.environ["GITHUB_RUN_ID"]),
  "recovery_attempt":int(os.environ["GITHUB_RUN_ATTEMPT"]),
  "controls":{"activation":pin((PACKET/"ACTIVATE.json").read_bytes()),"script":activation["script"],"workflow":activation["workflow"]},
  "operations":{"original_artifact_downloads":1,"original_export_regenerations":0,"native_invocations":0,
   "accepted_provider_executions":0,"source_executions":0,"inverse_evaluations":0,
   "object_encoding_regenerations":0,"ref_mutations":0,"github_api_requests_before_receipt":dict(api_counts)},
  "qualification":"Original stored record wires/data, not rerun proofs or regenerated exports. Root must still validate full original results/types/axioms."}
 receipt_raw=wire(receipt);receipt_pin=publish_blob(receipt_raw)
 destination=Path(os.environ["RUNNER_TEMP"])/"p196-original136-transport-receipt.json";destination.write_bytes(receipt_raw)
 with open(os.environ["GITHUB_OUTPUT"],"a") as output:
  output.write("receipt_blob="+receipt_pin["blob"]+"\n")
  output.write("receipt_path="+str(destination)+"\n")
 print("P196_ORIGINAL136_RECOVERY_RECEIPT "+json.dumps(receipt_pin,separators=(",",":")),flush=True)

if __name__=="__main__":main()
