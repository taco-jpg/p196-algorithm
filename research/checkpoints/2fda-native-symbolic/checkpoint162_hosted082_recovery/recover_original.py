#!/usr/bin/env python3
"""Publish exact files from the completed original082 artifact; execute no proof."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, urllib.request

REPO="taco-jpg/p196-algorithm"
SOURCE_COMMIT="c90c37e92e8c5b27b59a583c668561e0d2fb3e43"
RUN=52735523384
ARTIFACT=18235018568
ARTIFACT_BYTES=289482889
ARTIFACT_DIGEST="sha256:6a5dc06a3fdbade8c342888c49cfda78793fab8a9e5a4cb0fb6c93d1147e1e15"
ACTIVATION={"blob":"b7e34ce5dd0837e96256f5bf240bed7c7ef3b7ad","sha256":"04ec091d84015e59f7ea31a403e5fe8ead5b08068ea5e3ba7f310c2d12ede85f","bytes":16029}
CONFIGURATION={"blob":"b48d756f85fab1da09e9b1f68d6b2b52619d5780","sha256":"1758ea57636c6e01ee9ed00834b1fc5c7425d47fa816b6be64280cdb6c6e3349","bytes":1734805}
ROOT=Path(os.environ["P196_ORIGINAL082_DOWNLOAD"]).resolve()
TOKEN=os.environ["GH_TOKEN"]
published=set()
def pin(raw):
 return {"blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}
def api(path,data=None):
 url="https://api.github.com/repos/"+REPO+path
 body=None if data is None else json.dumps(data,separators=(",",":")).encode()
 request=urllib.request.Request(url,data=body,headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json","Content-Type":"application/json","X-GitHub-Api-Version":"2022-11-28"})
 with urllib.request.urlopen(request,timeout=120) as response:
  return json.load(response)
def publish(raw):
 p=pin(raw)
 if p["blob"] not in published:
  answer=api("/git/blobs",{"content":base64.b64encode(raw).decode("ascii"),"encoding":"base64"})
  assert answer["sha"]==p["blob"]
  published.add(p["blob"])
 return p
def safe_path(parent,relative):
 p=PurePosixPath(relative)
 assert not p.is_absolute() and ".." not in p.parts
 result=(parent/Path(*p.parts)).resolve()
 assert result.is_relative_to(parent.resolve()) and not result.is_symlink()
 return result
def main():
 assert os.environ["GITHUB_REPOSITORY"]==REPO
 assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 artifact=api("/actions/artifacts/"+str(ARTIFACT))
 assert artifact["id"]==ARTIFACT and artifact["size_in_bytes"]==ARTIFACT_BYTES
 assert artifact["digest"]==ARTIFACT_DIGEST and not artifact["expired"]
 assert artifact["workflow_run"]["id"]==RUN
 assert artifact["workflow_run"]["head_sha"]==SOURCE_COMMIT
 paths=[p for p in ROOT.rglob("index.json") if p.parent.name=="original082-export"]
 assert len(paths)==1
 index_path=paths[0];index_raw=index_path.read_bytes();index=json.loads(index_raw)
 assert index["schema"]=="p196.native082.original-evidence-export.v1"
 assert index["commit"]==SOURCE_COMMIT and index["run_id"]==RUN and index["run_attempt"]==1
 assert index["provider_compilations"]==0 and index["provider_replays"]==0 and index["export_invocations"]==1
 file_paths=set();entries=[];files=[];objects=[];records=[]
 def add(path,raw):
  assert path not in file_paths
  file_paths.add(path);p=publish(raw)
  entries.append({"path":path,"mode":"100644","type":"blob","sha":p["blob"]})
  files.append({"path":path,"pin":p})
  return p
 index_pin=add("index.json",index_raw)
 for row in index["records"]:
  wire=safe_path(index_path.parent,row["file"]).read_bytes()
  assert pin(wire)==row["record"]
  record=json.loads(wire)
  assert record["path"]==row["path"] and record["encoding"]==row["encoding"] and record["raw"]==row["raw"]
  if record["encoding"]=="utf-8":
   raw=record["data"].encode("utf-8")
  else:
   assert record["encoding"]=="base64"
   raw=base64.b64decode(record["data"],validate=True)
  assert pin(raw)==row["raw"]
  if row["path"]=="controls/ACTIVATE.json":assert row["raw"]==ACTIVATION
  if row["path"]=="controls/native162-inputs.json":assert row["raw"]==CONFIGURATION
  add("records/"+row["file"],wire)
  if record["encoding"]=="utf-8":
   raw_pin=add("evidence/"+row["path"],raw)
   records.append({"path":row["path"],"record":row["record"],"raw":raw_pin,"encoding":"utf-8"})
  else:
   carrier=record["data"].encode("ascii")
   carrier_pin=add("carriers/"+row["path"]+".b64",carrier)
   objects.append({"path":row["path"],"raw":row["raw"],"carrier":carrier_pin,"record":row["record"]})
   records.append({"path":row["path"],"record":row["record"],"raw":row["raw"],"encoding":"base64","carrier":carrier_pin})
 assert any(r["path"]=="controls/ACTIVATE.json" for r in records)
 assert any(r["path"]=="controls/native162-inputs.json" for r in records)
 tree=api("/git/trees",{"tree":entries})["sha"]
 observed=api("/git/trees/"+tree+"?recursive=1")
 assert not observed.get("truncated")
 leaf={e["path"]:e for e in observed["tree"] if e["type"]=="blob"}
 assert len(leaf)==len(files)
 for f in files:
  assert leaf[f["path"]]["sha"]==f["pin"]["blob"] and leaf[f["path"]]["size"]==f["pin"]["bytes"]
 receipt={"schema":"p196.native082.artifact-only-exact-public-recovery.v1","status":"ALL_ORIGINAL_RECORD_RAW_IDENTITIES_VERIFIED","source_commit":SOURCE_COMMIT,"source_run_id":RUN,"artifact":artifact,"original_export_index":index_pin,"tree":tree,"files":files,"records":records,"raw_object_carriers":objects,"record_count":len(records),"publication_run_id":int(os.environ["GITHUB_RUN_ID"]),"publication_commit":os.environ["GITHUB_SHA"],"new_proof_invocations":0,"original_exporter_repetitions":0,"provider_compilations":0,"provider_replays":0,"full_combined_job_log_recovered":False,"qualification":"Only the completed original artifact is read. Every original record wire, raw source/log/control, and raw object is checked against its original export identity. Raw-base64 object carriers preserve exact original compiled bytes. No original source, compiler, checker, exporter, or provider is executed. Git blobs/tree are created without changing any ref. Root admission remains separate."}
 receipt_raw=(json.dumps(receipt,indent=2)+"\n").encode()
 receipt_pin=publish(receipt_raw)
 out=Path(os.environ["RUNNER_TEMP"])/"p196-original082-recovery-receipt.json";out.write_bytes(receipt_raw)
 print("P196082_RECOVERY_RECEIPT "+json.dumps({"receipt":receipt_pin,"tree":tree,"records":len(records),"objects":len(objects),"new_proof_invocations":0},separators=(",",":")),flush=True)
if __name__=="__main__":main()
