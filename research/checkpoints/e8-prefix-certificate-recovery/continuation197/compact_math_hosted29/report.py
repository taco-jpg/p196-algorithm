from pathlib import Path
import argparse, base64, hashlib, json, zipfile
def pin(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def main():
 ap=argparse.ArgumentParser();ap.add_argument("--root",required=True);a=ap.parse_args();root=Path(a.root).resolve()
 c=json.loads((root/"controls/CONTROL.json").read_bytes());chosen={}
 def add(p):
  if p.is_file() and not p.is_symlink():chosen[p.relative_to(root).as_posix()]=p.read_bytes()
 for p in (root/"controls").rglob("*"):add(p)
 for p in (root/"accepted-provider-imports").rglob("*"):add(p)
 for p in (root/"evidence/two_lap_original").rglob("*"):add(p)
 for p in (root/"evidence").rglob("*"):
  if p.suffix in (".json",".commit") and "heartbeat" not in p.name:add(p)
 for x in c["cases"]:
  case=root/"cases"/x["id"]
  for sub in ("sources","audits","evidence"):
   for p in (case/sub).rglob("*"):
    if "heartbeat" not in p.name:add(p)
  add(case/"CASE.json");add(case/"objects"/(x["module"]+".olean"))
 out=root/"exports";out.mkdir(exist_ok=True);archive=out/"Root197_Native29_Original_NewCases.zip"
 assert not archive.exists()
 with zipfile.ZipFile(archive,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for name,b in sorted(chosen.items()):
   i=zipfile.ZipInfo(name,(1980,1,1,0,0,0));i.create_system=3;i.external_attr=0o100644<<16;i.compress_type=zipfile.ZIP_DEFLATED
   z.writestr(i,b,compresslevel=9)
 raw=archive.read_bytes();meta={"schema":"root197-native29-complete-export-v1","archive":pin(raw),"filename":archive.name,"members":[{"path":n,"pin":pin(b)} for n,b in sorted(chosen.items())]}
 (out/"EXPORT.json").write_text(json.dumps(meta,indent=2,sort_keys=True)+"\n")
 text_files=[(n,b) for n,b in sorted(chosen.items()) if (n.startswith("cases/") and not n.endswith(".olean")) or n=="evidence/RESULT.json" or n.startswith("evidence/two_lap_original/")]
 for name,b in text_files:
  if len(b)>2000000:raise RuntimeError("Complete text export too large; original artifact retained")
  encoded=base64.b64encode(b).decode();parts=[encoded[i:i+30000] for i in range(0,len(encoded),30000)] or [""]
  print("ROOT197_NATIVE29_TEXT_META "+json.dumps({"path":name,"pin":pin(b),"chunks":len(parts)},separators=(",",":")),flush=True)
  for i,s in enumerate(parts):print("ROOT197_NATIVE29_TEXT_CHUNK "+name+" "+str(i)+" "+s,flush=True)
 encoded=base64.b64encode(raw).decode();parts=[encoded[i:i+30000] for i in range(0,len(encoded),30000)]
 print("ROOT197_NATIVE29_EXPORT_METADATA "+json.dumps({**meta,"chunks":len(parts)},separators=(",",":")),flush=True)
 for i,s in enumerate(parts):print("ROOT197_NATIVE29_EXPORT_CHUNK "+str(i)+" "+s,flush=True)
 print("ROOT197_NATIVE29_EXPORT_COMPLETE "+json.dumps(meta["archive"],separators=(",",":")),flush=True)
if __name__=="__main__":main()
