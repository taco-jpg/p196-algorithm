from pathlib import Path
import argparse, base64, hashlib, json, zipfile
def pin(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def main():
 ap=argparse.ArgumentParser();ap.add_argument("--root",required=True);a=ap.parse_args();root=Path(a.root).resolve()
 c=json.loads((root/"controls/CONTROL.json").read_bytes());chosen={}
 def add(p):
  if p.is_file() and not p.is_symlink():chosen[p.relative_to(root).as_posix()]=p.read_bytes()
 add(root/"native.lock")
 for p in (root/"controls").rglob("*"):add(p)
 for p in (root/"accepted-provider-imports").rglob("*"):add(p)
 for p in (root/"evidence").rglob("*"):
  if p.suffix in (".json",".commit") and "heartbeat" not in p.name:add(p)
 for x in c["cases"]:
  case=root/"cases"/x["id"]
  for sub in ("sources","audits","evidence"):
   for p in (case/sub).rglob("*"):
    if "heartbeat" not in p.name:add(p)
  add(case/"CASE.json");add(case/"objects"/(x["module"]+".olean"))
 out=root/"exports";out.mkdir(exist_ok=True);archive=out/"Root197_Native68_Original_NewCases.zip"
 assert not archive.exists()
 with zipfile.ZipFile(archive,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for name,b in sorted(chosen.items()):
   i=zipfile.ZipInfo(name,(1980,1,1,0,0,0));i.create_system=3;i.external_attr=0o100644<<16;i.compress_type=zipfile.ZIP_DEFLATED
   z.writestr(i,b,compresslevel=9)
 raw=archive.read_bytes();meta={"schema":"root197-native68-complete-export-v1","archive":pin(raw),"filename":archive.name,"members":[{"path":n,"pin":pin(b)} for n,b in sorted(chosen.items())]}
 (out/"EXPORT.json").write_text(json.dumps(meta,indent=2,sort_keys=True)+"\n")
 # Only this auxiliary summary reaches stdout; all original bytes remain in ZIP/EXPORT.
 member_pins={m["path"]:m["pin"] for m in meta["members"]}
 result_raw=chosen.get("evidence/RESULT.json")
 summary={"schema":"root197-native-bounded-summary-v1","purpose":"REPORTED_OUTCOMES_NOT_ACCEPTANCE",
  "archive":meta["archive"],"archive_filename":meta["filename"],
  "export":pin((out/"EXPORT.json").read_bytes()),"member_count":len(meta["members"]),
  "original_result":member_pins.get("evidence/RESULT.json"),
  "original_graph":member_pins.get("evidence/DEPENDENCY_GRAPH_VALIDATED.json"),
  "queued_case_count":len(c["cases"]),"reported_case_count":0,"cases":[],
  "case_preview_limit":64,"cases_omitted":0,"summary_error":None}
 def short(v,n):
  return v[:n] if isinstance(v,str) else None
 def integer(v):
  return v if type(v) is int and abs(v)<10**20 else None
 def sequence(v):
  return v if isinstance(v,list) else []
 try:
  result=json.loads(result_raw) if result_raw is not None else None
  if not isinstance(result,dict):raise ValueError("No original result object")
  rows=result.get("cases")
  if not isinstance(rows,list):raise ValueError("No original case array")
  statuses=("PASS_STRICT_REPLAY_FULL_AUDIT","STOPPED_NO_ACCEPTANCE","UNENTERED_DEPENDENCY")
  counts={status:0 for status in statuses};counts["OTHER"]=0
  for row in rows:
   status=row.get("status") if isinstance(row,dict) else None
   counts[status if status in statuses else "OTHER"]+=1
  summary.update(reported_status=short(result.get("status"),80),
    reported_head=short(result.get("head"),40),reported_run_id=integer(result.get("run_id")),
    reported_run_attempt=integer(result.get("run_attempt")),reported_case_count=len(rows),
    reported_status_counts=counts)
  for row in rows[:64]:
   if not isinstance(row,dict):
    summary["cases"].append({"summary_error":"NONOBJECT_ORIGINAL_CASE"});continue
   rid=row.get("id");path="cases/"+rid+"/evidence/RESULT.json" if isinstance(rid,str) else ""
   stages=[{"stage":short(z.get("stage"),64),"status":short(z.get("status"),48),
            "exit_code":integer(z.get("exit_code"))}
           for z in sequence(row.get("stages"))[:3] if isinstance(z,dict)]
   error=row.get("error")
   summary["cases"].append({"id":short(rid,96),"module":short(row.get("module"),128),
    "reported_status":short(row.get("status"),80),"original_result":member_pins.get(path),
    "stages":stages,"error_type":short(row.get("error_type"),80),
    "error_preview":short(error,160),"error_preview_truncated":isinstance(error,str) and len(error)>160})
 except Exception as error:
  summary["summary_error"]="ORIGINAL_RESULT_SUMMARY_"+type(error).__name__
 prefix="ROOT197_NATIVE_SUMMARY "
 while True:
  summary["cases_omitted"]=max(0,summary["reported_case_count"]-len(summary["cases"]))
  payload=json.dumps(summary,sort_keys=True,separators=(",",":"))
  if len((prefix+payload+"\n").encode("utf-8"))<=32768:break
  if summary["cases"]:summary["cases"].pop()
  else:raise RuntimeError("Fixed summary header exceeds stdout bound; original ZIP/EXPORT retained")
 (out/"SUMMARY.json").write_bytes((payload+"\n").encode("utf-8"))
 print(prefix+payload,flush=True)
if __name__=="__main__":main()
