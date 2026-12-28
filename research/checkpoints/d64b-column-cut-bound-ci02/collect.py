#!/usr/bin/env python3
"""Preserve complete records and emit one bounded, source-bound evidence envelope."""
from pathlib import Path
import argparse,base64,gzip,io,json,os,sys
from preflight import CASE,identity,exact,put,safe,module_path
MAX_ENVELOPE_BYTES=67108864
def zipped(b):
 out=io.BytesIO()
 with gzip.GzipFile(filename="",mode="wb",fileobj=out,mtime=0,compresslevel=9) as g:g.write(b)
 return out.getvalue()
def write_exact(path,b):
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists():assert path.read_bytes()==b,("preservation conflict",str(path))
 else:
  with path.open("xb") as f:f.write(b);f.flush();os.fsync(f.fileno())
def encoded_record(path,b):
 z=zipped(b)
 return {"path":path,"pin":identity(b),"encoding":"gzip-mtime0-base64","compressed":identity(z),"data":base64.b64encode(z).decode("ascii")}
def collect_once(bundle,work):
 bundle=bundle.resolve();work=work.resolve();work.mkdir(parents=True,exist_ok=True)
 evidence=work/"evidence";evidence.mkdir(exist_ok=True)
 completed=evidence/"collection_complete.json"
 if completed.exists():
  old=json.loads(completed.read_text())
  print(json.dumps({"collection":"ALREADY_COMPLETED_NO_REEMISSION","envelope":old["envelope"]}),flush=True)
  return True
 if (work/"collection_started.json").exists():
  print(json.dumps({"collection":"PREVIOUS_COLLECTION_INCOMPLETE_NO_RETRY","compiler_replays":0}),flush=True)
  return False
 put(work/"collection_started.json",{"case_id":CASE,"collector":identity(Path(__file__).read_bytes()),"compiler_invocations":0,"original_operations":0})
 records=[];objects=[];quarantined=[];warnings=[]
 input_path=bundle/"ci_input.json";p=json.loads(input_path.read_text())
 control_names=set(p["controls"])|{"ci_input.json","root_ci_release.json","reviews/independent_runtime_review.json","migration_delta.json","README.md"}
 for name in sorted(control_names):
  path=safe(bundle,name)
  if not path.is_file():
   warnings.append({"missing_control":name});continue
  b=path.read_bytes()
  if name in p["controls"]:exact(b,p["controls"][name])
  write_exact(evidence/"records"/"control"/name,b)
  records.append(encoded_record("control/"+name,b))
 for name in ("preflight.json","cache_restoration.jsonl","runner_exception.json","runner_status.json"):
  path=work/name
  if path.is_file():
   b=path.read_bytes();write_exact(evidence/"records"/name,b);records.append(encoded_record(name,b))
 run=work/"run"
 if run.is_dir():
  for path in sorted(run.iterdir()):
   assert path.is_file() and path.suffix in (".json",".log")
   b=path.read_bytes();rel="run/"+path.name
   write_exact(evidence/"records"/rel,b);records.append(encoded_record(rel,b))
 for module in p["fresh_modules"]:
  index=p["order"].index(module)+1;stem=str(index).zfill(3)+"_"+module
  rawpath=run/(stem+"_raw_result.json");auditpath=run/(stem+"_audit.json")
  if not rawpath.is_file() or not auditpath.is_file():continue
  raw=json.loads(rawpath.read_text());audit=json.loads(auditpath.read_text())
  if not (raw["returncode"]==0 and raw["wall_timeout"] is False and raw["error"] is None):continue
  path=safe(work/"build",module_path(module,".olean"))
  b=path.read_bytes();exact(b,raw["output"])
  z=zipped(b);encoded=base64.b64encode(z).decode("ascii")
  parts=[encoded[i:i+2000000] for i in range(0,len(encoded),2000000)]
  item={"module":module,"source":p["sources"][module]["pin"],"object":identity(b),"compressed":identity(z),"encoding":"gzip-mtime0-base64","data_parts":parts,"Lean_returncode":0,"audit_passed":audit["passed"],"dependency_rebuild":module in p["reconstruction_modules"]}
  (objects if audit["passed"] is True else quarantined).append(item)
  for i,part in enumerate(parts,1):
   packed={k:v for k,v in item.items() if k!="data_parts"};packed.update({"part":i,"parts":len(parts),"data":part})
   pb=(json.dumps(packed,ensure_ascii=False,indent=2)+"\n").encode();assert len(pb)<4194304
   write_exact(evidence/("objects" if audit["passed"] is True else "quarantined")/(str(index).zfill(3)+"_"+module+"_part"+str(i).zfill(3)+".json"),pb)
 summary={"schema":"d64b-reviewed-chain-evidence-envelope-v2","case_id":CASE,"input":identity(input_path.read_bytes()),"collector":identity(Path(__file__).read_bytes()),"records":records,"record_count":len(records),"new_successful_objects":objects,"new_successful_object_count":len(objects),"quarantined_objects":quarantined,"quarantined_object_count":len(quarantined),"cache_objects_embedded":0,"cache_pack_index":p["controls"]["cache_pack_index.json"],"warnings":warnings,"canonical_acceptance":False,"compiler_replays":0,"original_requests":0,"qualification":"Objects with recorded Lean0 and exact passing audits are included as successful. Other Lean0 objects are preserved separately as quarantined without acceptance. Full source/control/log/raw/audit bytes are encoded in records. The exact input binds 74 accepted parents in five retained containers, including accepted NormalizationCut, and the two-source repaired ColumnCut/unchanged ColumnBound order. The complete parent cache snapshot and consumed partial-success authority remain retained by exact metadata. No pending inverse source is staged, no accepted dependency is reconstructed, and a failed module stops the batch before any later dispatch. The five original-Q endpoints are conditional and do not provide a witness or a universal exclusion."}
 envelope=(json.dumps(summary,ensure_ascii=False,indent=2)+"\n").encode()
 envelope_pin=identity(envelope);write_exact(evidence/"evidence_envelope.json",envelope)
 if len(envelope)>MAX_ENVELOPE_BYTES:
  put(evidence/"envelope_limit_failure.json",{"status":"EVIDENCE_ENVELOPE_LIMIT_EXCEEDED","envelope":envelope_pin,"limit":MAX_ENVELOPE_BYTES,"records_preserved_in_artifact":True,"no_truncation":True})
  print("D64B_PHASE37_FOURTH89_CI02_EVIDENCE_UNAVAILABLE "+json.dumps({"envelope":envelope_pin,"reason":"bounded inline envelope exceeded; full evidence is preserved as artifact files"}),flush=True)
  return False
 print("D64B_PHASE37_FOURTH89_CI02_EVIDENCE_READY "+json.dumps({"envelope":envelope_pin,"records":len(records),"successful_objects":len(objects),"quarantined_objects":len(quarantined),"inline_payload_emitted":False},separators=(",",":")),flush=True)
 put(completed,{"status":"COMPLETE","envelope":envelope_pin,"records":len(records),"new_objects":len(objects),"quarantined_objects":len(quarantined),"inline_payload_emitted":False,"compiler_invocations":0})
 return True
def main():
 a=argparse.ArgumentParser();a.add_argument("--bundle",required=True);a.add_argument("--work",required=True);v=a.parse_args()
 try:return 0 if collect_once(Path(v.bundle),Path(v.work)) else 1
 except BaseException as exc:
  work=Path(v.work);work.mkdir(parents=True,exist_ok=True);path=work/"evidence"/"collection_failure.json"
  if not path.exists():put(path,{"status":"COLLECTION_FAILED","error_type":type(exc).__name__,"error":str(exc),"compiler_invocations":0,"retries":0})
  print("D64B_PHASE37_FOURTH89_CI02_COLLECTION_FAILED "+type(exc).__name__,flush=True)
  return 1
if __name__=="__main__":sys.exit(main())
