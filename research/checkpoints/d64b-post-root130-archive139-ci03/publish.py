#!/usr/bin/env python3
"""Preserve completed archive evidence as bounded immutable Git blobs."""
from pathlib import Path
import argparse,base64,hashlib,json,os,re,sys,time,urllib.request,urllib.error

CASE="d64b-post-root130-archive139-ci03"
REPO="taco-jpg/p196-algorithm"
BASE="3e0c7263518870ccc0c21c3b7e2b8156b75a9623"
TREE="18a3510890cd7cee40db569365febfe2ee9eaf21"
LIMIT=160
CHUNK=1500000
LIMITS={"blob_creates":160,"blob_bytes":2000000,"chunk_bytes":1500000,
        "evidence_files":64,"evidence_bytes":134217728,
        "single_file_bytes":134217728,"decoded_catalog_bytes":134217728,
        "total_preserved_bytes":201326592,"manifest_bytes":2000000}
published=[]

class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,req,fp,code,msg,headers,newurl):return None

def identity(data):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
         "sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data)}

def exact(data,pin):
 actual=identity(data)
 assert all(actual[k]==pin[k] for k in ("git_blob","sha256","bytes")),("identity",actual,pin)
 return actual

def same_pin(a,b):
 return all(a[k]==b[k] for k in ("git_blob","sha256","bytes"))

def rawjson(value):
 return (json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode()

def once(path,data):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open("xb") as out:out.write(data);out.flush();os.fsync(out.fileno())

def safe(root,name):
 assert re.fullmatch(r"[A-Za-z0-9._/-]+",name),name
 rel=Path(name);assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts
 path=root/rel;path.resolve().relative_to(root.resolve())
 assert not path.is_symlink()
 return path

def blob(data):
 assert len(data)<=2000000 and len(published)<LIMIT
 p=identity(data)
 req=urllib.request.Request("https://api.github.com/repos/"+REPO+"/git/blobs",data=json.dumps({"content":base64.b64encode(data).decode(),"encoding":"base64"}).encode(),headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","Content-Type":"application/json","X-GitHub-Api-Version":"2022-11-28"})
 with urllib.request.build_opener(NoRedirect).open(req,timeout=120) as response:
  b=response.read(8388609);assert len(b)<=8388608
  value=json.loads(b)
 assert value["sha"]==p["git_blob"]
 published.append(p)
 print("D64B_ARCHIVE139_DURABLE_BLOB "+json.dumps(p,separators=(",",":")),flush=True)
 time.sleep(0.9)
 return p

def preserve(data,label):
 return {"label":label,"pin":identity(data),"parts":[blob(data[i:i+1500000]) for i in range(0,len(data),1500000)],"join":"concatenate exact decoded Git blob bytes in this order"}

def main():
 a=argparse.ArgumentParser()
 a.add_argument("--bundle",required=True);a.add_argument("--evidence",required=True);a.add_argument("--output",required=True)
 v=a.parse_args();bundle=Path(v.bundle).resolve();evidence=Path(v.evidence).resolve();output=Path(v.output).resolve()
 assert os.environ["GITHUB_REPOSITORY"]==REPO and os.environ["GITHUB_EVENT_NAME"]=="push"
 assert os.environ["GITHUB_RUN_ATTEMPT"]=="1" and os.environ["GITHUB_JOB"]=="archive-publication"
 assert re.fullmatch(r"[0-9a-f]{40}",os.environ["GITHUB_SHA"])
 assert re.fullmatch(r"[1-9][0-9]*",os.environ["GITHUB_RUN_ID"])
 assert re.fullmatch(r"[1-9][0-9]*",os.environ["SOURCE_ARTIFACT_ID"])
 assert re.fullmatch(r"[0-9a-f]{64}",os.environ["SOURCE_ARTIFACT_DIGEST"])
 runtime=Path(os.environ["RUNNER_TEMP"]).resolve()
 evidence.relative_to(runtime);output.relative_to(runtime)
 assert evidence!=output and evidence.is_dir() and not output.exists()
 raw=(bundle/"archive_ci_input.json").read_bytes();p=json.loads(raw)
 assert p["case_id"]==CASE and p["repository"]==REPO and p["base_commit"]==BASE and p["base_tree"]==TREE
 assert p["schema"]=="d64b-post-root130-archive-ci-input-v1"
 assert os.environ["GITHUB_REF"]=="refs/heads/"+p["branch"]
 assert p["publisher_limits"]==LIMITS and p["compiler_invocations"]==0 and p["ref_mutations"]==0
 assert p["durable_publication"]["job"]=="archive-publication"
 assert p["durable_publication"]["source_artifact"]=="d64b-post-root130-archive139-maintenance"
 assert p["durable_publication"]["current_run_only"] is True
 for name in ("publish.py","runner.py","workflow.yml.txt","payload_index.json","README.md",
              "repair/reference_dispositions.json","repair/ci5_root_release.json","repair/data_delta.json",
              "previous_outcome.json","history_requirements.json"):
  exact(safe(bundle,name).read_bytes(),p["controls"][name])
 exact(Path(__file__).read_bytes(),p["controls"]["publish.py"])
 release_raw=(bundle/"root_archive_release.json").read_bytes();release=json.loads(release_raw)
 assert release["status"].startswith("PASS") and release["execution_authorized"] is True
 exact(raw,release["input"])
 assert release["case_id"]==CASE and release["branch"]==p["branch"] and release["base_commit"]==BASE
 assert release["base_tree"]==TREE and release["commands"]==p["commands"]
 assert release["compiler_invocations"]==0 and release["ref_mutations"]==0 and release["retries"]==0
 assert release["gate_invocations"]==7 and release["archive_file_count"]==438
 assert p["proposed_parent"]=="2bac5553db548837e4d8e2a68c8e7a79cd0ffb14"
 assert release["proposed_parent"]==p["proposed_parent"] and release["reviewed_files"]==p["reviewed_files"]
 assert release["support_file_count"]==p["support_file_count"]==1
 assert release["previous_outcome"]==p["previous_attempt"]["outcome"]
 assert release["history_fetch_depth"]==p["history_fetch_depth"]==0 and release["require_non_shallow"] is True
 assert same_pin(release["controls"]["history_requirements.json"],p["controls"]["history_requirements.json"])
 assert release["publisher_blob_writes_authorized"] is True and release["publisher_limits"]==LIMITS
 for name in ("runner.py","payload_index.json","publish.py"):
  assert same_pin(release["controls"][name],p["controls"][name])
 paths=[]
 for path in sorted(evidence.rglob("*")):
  assert not path.is_symlink(),"evidence symlink"
  if path.is_dir():continue
  assert path.is_file()
  rel=path.relative_to(evidence).as_posix();safe(evidence,rel)
  assert path.suffix in (".json",".log") and path.stat().st_size<=LIMITS["single_file_bytes"]
  paths.append((rel,path))
 assert paths and len(paths)<=LIMITS["evidence_files"]
 assert sum(path.stat().st_size for _,path in paths)<=LIMITS["evidence_bytes"]
 files={name:path.read_bytes() for name,path in paths}
 assert all(len(data)<=LIMITS["single_file_bytes"] for data in files.values())
 assert sum(map(len,files.values()))<=LIMITS["evidence_bytes"]
 inspection_errors=[]
 result={"status":"NO_FINAL_MAINTENANCE_RESULT"}
 if "invoked.json" in files:
  invoked=json.loads(files["invoked.json"])
  assert invoked["case_id"]==CASE and invoked["candidate"]==os.environ["GITHUB_SHA"]
  assert invoked["base_commit"]==BASE and invoked["base_tree"]==TREE
  exact(raw,invoked["input"]);exact(release_raw,invoked["root_release"])
  assert same_pin(invoked["runner"],p["controls"]["runner.py"])
  assert invoked["compiler_invocations"]==0 and invoked["remote_ref_mutations"]==0
 if "result.json" in files:
  try:result=json.loads(files["result.json"])
  except (ValueError,UnicodeError) as exc:
   inspection_errors.append({"path":"result.json","error_type":type(exc).__name__})
 catalog={}
 if "generated_catalog_payload.json" in files:
  try:
   generated=json.loads(files["generated_catalog_payload.json"])
   assert generated["schema"]=="d64b-archive139-generated-catalog-v1" and generated["base_commit"]==BASE
   assert generated["count"]==len(generated["files"]) and generated["count"]<=64
   for name,row in generated["files"].items():
    assert name.startswith("docs/") and not name.endswith(".lean")
    safe(Path("/"),name);assert row["encoding"]=="base64"
    data=base64.b64decode(row["data"],validate=True);exact(data,row["pin"])
    assert len(data)<=LIMITS["single_file_bytes"];catalog[name]=data
   assert sum(map(len,catalog.values()))<=LIMITS["decoded_catalog_bytes"]
  except (AssertionError,KeyError,TypeError,ValueError,UnicodeError) as exc:
   catalog={}
   inspection_errors.append({"path":"generated_catalog_payload.json","error_type":type(exc).__name__})
 reviewed={}
 if "reviewed_data_payload.json" in files:
  try:
   data_payload=json.loads(files["reviewed_data_payload.json"])
   assert data_payload["schema"]=="d64b-archive139-reviewed-data-v1" and data_payload["base_commit"]==BASE
   assert data_payload["count"]==2 and data_payload["support_file_count"]==1
   assert data_payload["historical_release_is_inert"] is True
   assert set(data_payload["files"])==set(p["reviewed_files"])
   for name,row in data_payload["files"].items():
    expected=p["reviewed_files"][name];safe(Path("/"),name)
    assert row["status"]==expected["status"] and row["before"]==expected["before"]
    assert same_pin(row["pin"],expected["pin"]) and row["encoding"]=="base64"
    data=base64.b64decode(row["data"],validate=True);exact(data,expected["pin"])
    assert len(data)<=LIMITS["single_file_bytes"];reviewed[name]=data
   assert sum(map(len,catalog.values()))+sum(map(len,reviewed.values()))<=LIMITS["decoded_catalog_bytes"]
  except (AssertionError,KeyError,TypeError,ValueError,UnicodeError) as exc:
   reviewed={}
   inspection_errors.append({"path":"reviewed_data_payload.json","error_type":type(exc).__name__})
 gate_rows=[]
 for name,data in files.items():
  if re.fullmatch(r"gates/0[1-7]_raw_result.json",name):
   try:
    row=json.loads(data);number=row["gate"]
    assert number in range(1,8) and row["argv"]==p["commands"][number-1]
    logname="gates/"+str(number).zfill(2)+"_"+Path(row["argv"][1]).stem+".log"
    assert logname in files;exact(files[logname],row["log"])
    gate_rows.append({"gate":number,"returncode":row["returncode"],"wall_timeout":row["wall_timeout"],
                      "seconds":row["seconds"],"error":row["error"],"raw_result":identity(data),"log":row["log"]})
   except (AssertionError,KeyError,TypeError,ValueError,UnicodeError) as exc:
    inspection_errors.append({"path":name,"error_type":type(exc).__name__})
 total=sum(map(len,files.values()))+sum(map(len,catalog.values()))+sum(map(len,reviewed.values()))
 assert total<=LIMITS["total_preserved_bytes"]
 planned=sum((len(data)+CHUNK-1)//CHUNK for data in list(files.values())+list(catalog.values())+list(reviewed.values()))+1
 assert planned<=LIMIT
 output.mkdir()
 once(output/"publication_intent.json",rawjson({"case_id":CASE,"candidate":os.environ["GITHUB_SHA"],
      "run_id":os.environ["GITHUB_RUN_ID"],"source_artifact_id":os.environ["SOURCE_ARTIFACT_ID"],
      "source_artifact_digest":os.environ["SOURCE_ARTIFACT_DIGEST"],"input":identity(raw),
      "publisher":identity(Path(__file__).read_bytes()),"evidence_files":{n:identity(d) for n,d in files.items()},
      "catalog_files":{n:identity(d) for n,d in catalog.items()},
      "reviewed_data_files":{n:identity(d) for n,d in reviewed.items()},"planned_blob_creates":planned,
      "compiler_invocations":0,"source_evaluations":0,"gate_invocations_by_publisher":0,"ref_mutations":0,"retries":0}))
 saved_files={name:preserve(data,name) for name,data in files.items()}
 saved_catalog={name:preserve(data,name) for name,data in catalog.items()}
 saved_reviewed={name:preserve(data,name) for name,data in reviewed.items()}
 manifest={"schema":"d64b-archive139-durable-evidence-manifest-v1","status":"EXACT_ARCHIVE_EVIDENCE_PRESERVED",
      "case_id":CASE,"candidate":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
      "source_artifact_id":os.environ["SOURCE_ARTIFACT_ID"],"source_artifact_digest":os.environ["SOURCE_ARTIFACT_DIGEST"],
      "artifact_digest_source":"same-run upload-artifact output; this publisher reads its exact extracted evidence files",
      "input":identity(raw),"root_release":identity(release_raw),"publisher":identity(Path(__file__).read_bytes()),
      "base_commit":BASE,"base_tree":TREE,"evidence_files":saved_files,"generated_catalog_files":saved_catalog,
      "reviewed_data_files":saved_reviewed,"reviewed_files":p["reviewed_files"],
      "maintenance_status":result.get("status","MISSING_STATUS") if isinstance(result,dict) else "NONOBJECT_RESULT",
      "publication_tree":result.get("publication_tree") if isinstance(result,dict) else None,
      "gates":sorted(gate_rows,key=lambda r:r["gate"]),"inspection_errors":inspection_errors,
      "all_evidence_file_bytes_preserved":True,"catalog_raw_payload_preserved":"generated_catalog_payload.json" in saved_files,
      "catalog_decoded_bytes_verified":bool(catalog) and not any(x["path"]=="generated_catalog_payload.json" for x in inspection_errors),
      "reviewed_data_raw_payload_preserved":"reviewed_data_payload.json" in saved_files,
      "reviewed_data_decoded_bytes_verified":len(reviewed)==2 and not any(x["path"]=="reviewed_data_payload.json" for x in inspection_errors),
      "historical_release_is_inert":True,
      "blob_creates_before_manifest":len(published),"planned_blob_creates":planned,
      "compiler_invocations_by_publisher":0,"source_evaluations":0,"gate_invocations_by_publisher":0,
      "ref_mutations":0,"main_publication_authorized":False,"canonical_acceptance":False,"P196_status":"UNRESOLVED"}
 data=rawjson(manifest);assert len(data)<=LIMITS["manifest_bytes"]
 q=blob(data);assert len(published)==planned
 once(output/"durable_manifest.json",data);once(output/"durable_manifest_pointer.json",rawjson(q))
 once(output/"publication_receipt.json",rawjson({"manifest":q,"published":published,"retries":0,"ref_mutations":0}))
 print("D64B_ARCHIVE139_DURABLE_MANIFEST "+json.dumps(q,separators=(",",":")),flush=True)
 print("D64B_ARCHIVE139_PUBLICATION "+json.dumps({"maintenance_status":manifest["maintenance_status"],
      "evidence_files":len(saved_files),"generated_catalog_files":len(saved_catalog),
      "reviewed_data_files":len(saved_reviewed),"manifest":q,
      "inspection_errors":len(inspection_errors),"main_publication_authorized":False},separators=(",",":")),flush=True)
 return 0

if __name__=="__main__":
 try:sys.exit(main())
 except Exception as exc:
  print("D64B_ARCHIVE139_PUBLICATION_FAILURE "+json.dumps({"type":type(exc).__name__,
      "code":getattr(exc,"code",None),"published_parts":published,"compiler_invocations":0,
      "gate_invocations":0,"ref_mutations":0,"retries":0}),flush=True)
  sys.exit(1)
