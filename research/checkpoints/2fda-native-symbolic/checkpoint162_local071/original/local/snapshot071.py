#!/usr/bin/env python3
"""Collect existing local071 evidence; never invoke a prover or codec."""
from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parent
def pin(b):
 return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
complete=json.loads((ROOT/"native071-complete.json").read_bytes())
cfg=json.loads((ROOT/"native162-inputs.json").read_bytes())
auth=json.loads((ROOT/"local-authorities.json").read_bytes())
evidence=ROOT/"run/p196-2fda-native162/evidence"
export=ROOT/"run/p196-hosted071-export"
files=[]
for directory,prefix in [(evidence,"native"),(export,"export")]:
 for p in sorted(directory.rglob("*")):
  if not p.is_file() or p.suffix==".olean":continue
  b=p.read_bytes();b.decode("utf-8")
  files.append({"path":prefix+"/"+str(p.relative_to(directory)),"local_path":str(p),"pin":pin(b)})
for n in ["local-authorities.json","local-provider-plan.json","local071_tools.py","unpack_wire_bundle.py","snapshot071.py","existing-provider-matches.json","existing-wire-reuse.json","wire-transfer.json","runtime-member-validation-initial.json","runtime-member-validation.json","original070-runtime.json","native071-started.json","native071-progress.json","native071-complete.json","native071-run.log"]:
 p=ROOT/n;b=p.read_bytes();b.decode("utf-8");files.append({"path":"local/"+n,"local_path":str(p),"pin":pin(b)})
objects=[]
for t in cfg["targets"]:
 p=evidence/t["key"]/"result.json";r=json.loads(p.read_bytes())
 if r["status"]=="PASSED":
  q=evidence/t["key"]/(t["module"].split(".")[-1]+".olean")
  assert pin(q.read_bytes())==r["object"]
  objects.append({"key":t["key"],"module":t["module"],"source":t["source"],"object":r["object"],"result":pin(p.read_bytes())})
m={"schema":"p196.local071.complete-original-evidence-manifest.v1","execution_environment":"LOCAL_EXECUTOR_NOT_GITHUB_ACTIONS","source_commit":auth["source_commit"],"configuration":auth["configuration"],"driver":pin((ROOT/"native162_driver.py").read_bytes()),"exporter":pin((ROOT/"hosted071_export.py").read_bytes()),"file_count":len(files),"utf8_bytes":sum(x["pin"]["bytes"] for x in files),"files":files,"raw_object_identities":objects,"native_statuses":complete["results"],"native_reexecutions":0,"provider_compilations":0,"provider_replays":0,"codec_reexecutions":0,"actual196_resolved":False,"global_actual_first_hit_k1_resolved":False}
(ROOT/"original-evidence-manifest.json").write_text(json.dumps(m,indent=2)+"\n")
print(json.dumps({"files":len(files),"bytes":m["utf8_bytes"],"passed_objects":len(objects),"statuses":[{"key":x["key"],"status":x["status"]} for x in complete["results"]]}))
