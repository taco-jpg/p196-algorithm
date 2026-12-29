"""Restore exact checked target objects from the saved parts; no native execution."""
from pathlib import Path
import base64,hashlib,json,sys,zlib
root=Path(sys.argv[1]);dest=Path(sys.argv[2])
manifest=json.loads((root/"encoded-objects"/"MANIFEST.json").read_text())
module=json.loads((root/"INPUT.json").read_text())["module"]
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
         "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
rows=[]
for obj in manifest["objects"]:
 fragments=[]
 for index,part in enumerate(obj["parts"]):
  raw=(root/"encoded-objects"/Path(part["path"]).name).read_bytes()
  assert pin(raw)=={k:part[k] for k in ("bytes","sha256","git_blob")}
  p=json.loads(raw)
  assert p["index"]==index and p["object_kind"]==obj["kind"] and p["status"]=="THREEPASS"
  fragments.append(p["base64"])
 raw=zlib.decompress(base64.b64decode("".join(fragments),validate=True))
 assert pin(raw)=={k:obj["raw"][k] for k in ("bytes","sha256","git_blob")}
 path=dest/Path(*module.split(".")).with_suffix("."+obj["kind"])
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists():assert path.read_bytes()==raw
 else:
  with path.open("xb") as f:f.write(raw)
 rows.append({"path":str(path),**pin(raw)})
print(json.dumps({"status":"EXACT_OBJECTS_RESTORED","objects":rows,"native_calls":0}))
