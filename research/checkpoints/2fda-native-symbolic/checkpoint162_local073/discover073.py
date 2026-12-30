#!/usr/bin/env python3
"""Reuse exact accepted local files and source wires; no proof or codec calls."""
from pathlib import Path
import hashlib,json,shutil,subprocess
ROOT=Path(__file__).resolve().parent
PRIORS=[ROOT.parent/"local072",ROOT.parent/"local071"]
def pin(b):
 return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def exact_path(path,expected):
 return path.is_file() and path.stat().st_size==expected["bytes"] and pin(path.read_bytes())==expected
cfg=json.loads((ROOT/"native162-inputs.json").read_bytes())
matched=[];missing=[]
for row in cfg["parents"]:
 rel=row["module"].replace(".","/")
 for kind,directory,suffix in [("source","sources",".lean"),("object","lib",".olean")]:
  candidates=[p/"run/p196-2fda-native162/parents"/directory/(rel+suffix) for p in PRIORS]
  selected=next((p for p in candidates if exact_path(p,row[kind])),None)
  entry={"module":row["module"],"kind":kind,"pin":row[kind]}
  if selected: matched.append(dict(entry,path=str(selected)))
  else:missing.append(entry)
if missing:
 scan=subprocess.run(["rg","--files","--hidden","-g","*.lean","-g","*.olean","/workspace/shared","/workspace/scratch"],capture_output=True,text=True,check=False)
 assert scan.returncode in [0,1],scan.stderr
 paths={}
 for s in scan.stdout.splitlines():paths.setdefault(Path(s).name,[]).append(Path(s))
 unresolved=[]
 for entry in missing:
  suffix=".lean" if entry["kind"]=="source" else ".olean"
  name=entry["module"].split(".")[-1]+suffix
  selected=next((p for p in paths.get(name,[]) if exact_path(p,entry["pin"])),None)
  if selected:matched.append(dict(entry,path=str(selected)))
  else:unresolved.append(entry)
 missing=unresolved
out={"schema":"p196.local073.exact-original-local-file-matches.v1","configuration":pin((ROOT/"native162-inputs.json").read_bytes()),"matched":matched,"missing":missing,"native_calls":0,"codec_calls":0}
(ROOT/"existing-provider-matches.json").write_text(json.dumps(out,indent=2)+"\n")
cache=ROOT/"run/p196-2fda-native162/wire";cache.mkdir(parents=True,exist_ok=True)
copied=[];to_fetch=[]
for t in cfg["targets"]:
 p=t["source"];dest=cache/p["blob"]
 if dest.exists():assert exact_path(dest,p)
 else:
  src=next((old/"run/p196-2fda-native162/wire"/p["blob"] for old in PRIORS if exact_path(old/"run/p196-2fda-native162/wire"/p["blob"],p)),None)
  if src:shutil.copyfile(src,dest);copied.append(p)
  else:to_fetch.append(p)
(ROOT/"source-wire-reuse.json").write_text(json.dumps({"copied":copied,"to_fetch":to_fetch,"native_calls":0,"codec_calls":0},indent=2)+"\n")
print(json.dumps({"matched_original_files":len(matched),"missing_original_files":missing,"copied_source_wires":len(copied),"required_source_fetches":to_fetch,"native_calls":0,"codec_calls":0}))
