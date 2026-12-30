#!/usr/bin/env python3
"""Export original078 current evidence once, preserving exact UTF8 or raw-base64 data."""
from pathlib import Path
import base64, hashlib, json, os
BASE=Path(os.environ["RUNNER_TEMP"])/"p196-2fda-native162"
OUT=BASE/"evidence";EXPORT=BASE/"original078-export"
def pin(raw):
 return {"blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}
def main():
 assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
 assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 EXPORT.mkdir(parents=True,exist_ok=False);rows=[]
 for path in sorted(OUT.rglob("*")):
  if not path.is_file() or path.is_symlink():continue
  rel=path.relative_to(OUT).as_posix()
  if rel.startswith("runtime-originals/"):continue
  raw=path.read_bytes()
  if path.suffix==".olean":
   record={"path":rel,"encoding":"base64","raw":pin(raw),"data":base64.b64encode(raw).decode("ascii")}
  else:
   record={"path":rel,"encoding":"utf-8","raw":pin(raw),"data":raw.decode("utf-8")}
  wire=(json.dumps(record,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
  name="record-"+str(len(rows)).zfill(4)+".json";(EXPORT/name).write_bytes(wire)
  text=wire.decode("utf-8");parts=(len(text)+59999)//60000
  rows.append({"file":name,"path":rel,"raw":record["raw"],"encoding":record["encoding"],"record":pin(wire),"parts":parts})
 index={"schema":"p196.native078.original-evidence-export.v1","commit":os.environ["GITHUB_SHA"],"run_id":int(os.environ["GITHUB_RUN_ID"]),"run_attempt":int(os.environ["GITHUB_RUN_ATTEMPT"]),"records":rows,"qualification":"Original current evidence only. Complete control files remain in the original artifact and match pre-existing public pins; their stdout bodies are omitted to avoid log masking. Runtime originals remain in the pinned tools artifact. Partial or failed target results are not admissions.","provider_compilations":0,"provider_replays":0,"export_invocations":1}
 (EXPORT/"index.json").write_text(json.dumps(index,indent=2)+"\n")
 print("P196078_EXPORT_INDEX "+json.dumps(index,separators=(",",":")),flush=True)
 for row in rows:
  if row["path"].startswith("controls/"):
   print("P196078_CONTROL_REFERENCE "+json.dumps(row,separators=(",",":")),flush=True)
   continue
  text=(EXPORT/row["file"]).read_text();chunks=[text[i:i+60000] for i in range(0,len(text),60000)]
  for i,chunk in enumerate(chunks):
   print("P196078_EXPORT_PART "+json.dumps({"file":row["file"],"index":i,"total":len(chunks),"text":chunk},ensure_ascii=False,separators=(",",":")),flush=True)
 print("P196078_EXPORT_COMPLETE "+json.dumps(pin((EXPORT/"index.json").read_bytes())),flush=True)
if __name__=="__main__":main()
