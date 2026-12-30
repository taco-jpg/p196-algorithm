#!/usr/bin/env python3
"""Sequential first checks of remaining literal rows; no transition census."""
from pathlib import Path
import base64, datetime, gzip, hashlib, json, os, subprocess, sys

ROOT=Path("/workspace/scratch/494839441414/semantic_recovery/phase53_residual_two_pairs")
OUT=Path("/dev/shm/p196_semantic_phase53_literal_rows_494839")
PLAN_SHA="ee2fcb2e1844cfea9f237e06331c780bf0d154853f00f143853768c8855ea279"
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def save(p,v):
 t=p.with_suffix(p.suffix+".tmp")
 t.write_text(json.dumps(v,indent=2)+"\n")
 os.replace(t,p)
raw=(ROOT/"LITERAL_ROWS_SOURCE_PLAN.json").read_bytes()
if hashlib.sha256(raw).hexdigest()!=PLAN_SHA: raise SystemExit("Frozen plan mismatch")
plan=json.loads(raw)
assert len(plan["rows"])==114 and sum(not r["prior_success"] for r in plan["rows"])==113
work=OUT/"series"/"attempt01"
work.mkdir(parents=True,exist_ok=False)
record={"schema":"p196-phase53-literal-row-series-v1","status":"RUNNING","started_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"plan":pin(raw),"generator":plan["generator"],"original_six_claims":plan["original_six_claims"],"original_successful_dependency_compiles":0,"predicate_census_runs":0,"canonical_acceptance":False,"completed":[]}
save(work/"SERIES.json",record)
for row in plan["rows"]:
 name=row["name"]
 attempt=OUT/name/"attempt01"
 if not row["prior_success"]:
  print(json.dumps({"event":"ROW_STARTED","name":name}),flush=True)
  attempt.parent.mkdir(parents=True,exist_ok=True)
  runner_log=attempt.parent/"attempt01.runner-output.log"
  with runner_log.open("xb") as stream:
   result=subprocess.run([sys.executable,str(ROOT/"compile_literal_remaining.py"),name],cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT)
  if result.returncode!=0:
   record.update(status="PAUSED_AT_FAILED_MODULE",failed_module=name,runner_exit_code=result.returncode,ended_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
   save(work/"SERIES.json",record)
   print(json.dumps({"event":"ROW_FAILED","name":name,"runner_exit_code":result.returncode,"log":str(runner_log)}),flush=True)
   raise SystemExit(1)
 receipt_raw=(attempt/"EXECUTION.json").read_bytes()
 receipt=json.loads(receipt_raw)
 assert receipt["status"]=="LOCAL_COMPILE_PASS_DISTRIBUTION_QUALIFIED",name
 assert receipt["source"]==row["source"],name
 source=(attempt/"SOURCE.lean").read_bytes()
 assert pin(source)==row["source"],name
 obj=attempt/(name+".olean")
 data=obj.read_bytes()
 assert pin(data)==receipt["object"],name
 z=gzip.compress(data,compresslevel=9,mtime=0)
 envelope={"schema":"p196-original-local-object-gzip-envelope-v1","module":row["module"],"status":receipt["status"],"canonical_accepted":False,"source":row["source"],"object":receipt["object"],"original_execution":pin(receipt_raw),"encoding":"gzip+base64","gzip_bytes":len(z),"gzip_sha256":hashlib.sha256(z).hexdigest(),"data":base64.b64encode(z).decode()}
 save(attempt/"ORIGINAL_OBJECT_ENVELOPE.json",envelope)
 obj.chmod(0o444)
 (attempt/"SOURCE.lean").chmod(0o444)
 item={"module":row["module"],"name":name,"phase":row["phase"],"y":row["y"],"z":row["z"],"x":row["x"],"source":row["source"],"execution":pin(receipt_raw),"log":pin((attempt/"stdout-stderr.log").read_bytes()),"object":receipt["object"],"object_envelope":pin((attempt/"ORIGINAL_OBJECT_ENVELOPE.json").read_bytes()),"elapsed_seconds":receipt["elapsed_seconds"],"max_rss_kib":receipt["max_rss_kib"],"new_invocation_in_this_series":not row["prior_success"],"directory":str(attempt)}
 record["completed"].append(item)
 save(work/"SERIES.json",record)
 print(json.dumps({"event":"ROW_RETAINED","name":name,"seconds":item["elapsed_seconds"],"peak_rss_kib":item["max_rss_kib"],"completed":len(record["completed"]),"object":item["object"]["git_blob"]}),flush=True)
record.update(status="ALL_114_LITERAL_ROWS_PASSED",new_invocations=113,ended_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
save(work/"SERIES.json",record)
print(json.dumps({"event":"SERIES_COMPLETE","rows":114,"new_invocations":113}),flush=True)
