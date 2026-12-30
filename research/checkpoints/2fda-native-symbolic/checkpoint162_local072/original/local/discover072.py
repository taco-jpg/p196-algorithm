#!/usr/bin/env python3
"""Match existing original local071 files for local072; no prover or codec."""
from pathlib import Path
import hashlib,json,shutil
ROOT=Path(__file__).resolve().parent
PRIOR=ROOT.parent/"local071"
def pin(b):
 return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def write(name,v):
 (ROOT/name).write_text(json.dumps(v,indent=2)+"\n")
cfg=json.loads((ROOT/"native162-inputs.json").read_bytes())
matched=[];missing=[]
for row in cfg["parents"]:
 rel=row["module"].replace(".","/")
 for kind,directory,suffix in (("source","sources",".lean"),("object","lib",".olean")):
  p=PRIOR/"run/p196-2fda-native162/parents"/directory/(rel+suffix)
  if p.is_file() and pin(p.read_bytes())==row[kind]:
   matched.append({"module":row["module"],"kind":kind,"path":str(p),"pin":row[kind]})
  else: missing.append({"module":row["module"],"kind":kind,"pin":row[kind]})
assert len(cfg["parents"])==245
assert len(matched)==488 and len(missing)==2
assert all(r["module"]=="P196.GrowingZeroReverseNineTailObstruction" for r in missing)
out={"schema":"p196.local072.exact-original-local-file-matches.v1","configuration":pin((ROOT/"native162-inputs.json").read_bytes()),"matched":matched,"missing":missing,"native_calls":0,"codec_calls":0}
write("existing-provider-matches.json",out)
cache=ROOT/"run/p196-2fda-native162/wire";cache.mkdir(parents=True,exist_ok=True)
copied=[];to_fetch=[]
for row in cfg["targets"]:
 p=row["source"];dest=cache/p["blob"];src=PRIOR/"run/p196-2fda-native162/wire"/p["blob"]
 if dest.exists(): assert pin(dest.read_bytes())==p
 elif src.exists() and pin(src.read_bytes())==p:
  shutil.copyfile(src,dest);copied.append(p)
 else:to_fetch.append(p)
write("source-wire-reuse.json",{"copied":copied,"to_fetch":to_fetch,"native_calls":0,"codec_calls":0})
print(json.dumps({"matched_original_files":len(matched),"missing_original_files":missing,"copied_source_wires":len(copied),"required_source_fetches":to_fetch,"native_calls":0,"codec_calls":0}))
