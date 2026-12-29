"""Restore the preserved historical binary bytes; no compiler/checker execution."""
from pathlib import Path
import base64,hashlib,json,sys,zlib
root=Path(sys.argv[1]);dest=Path(sys.argv[2])
manifest=json.loads((root/"encoded-objects"/"MANIFEST.json").read_text())
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
         "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
rows=[]
for obj in manifest["objects"]:
 fragments=[]
 for index,part in enumerate(obj["parts"]):
  data=(root/"encoded-objects"/Path(part["path"]).name).read_bytes()
  assert pin(data)=={k:part[k] for k in ("bytes","sha256","git_blob")}
  p=json.loads(data)
  assert p["index"]==index and p["kind"]==obj["kind"] and p["phase"]==obj["phase"]
  assert p["raw"]=={k:obj["raw"][k] for k in ("bytes","sha256","git_blob")}
  fragments.append(p["base64"])
 data=zlib.decompress(base64.b64decode("".join(fragments),validate=True))
 assert pin(data)=={k:obj["raw"][k] for k in ("bytes","sha256","git_blob")}
 path=dest/obj["phase"]/("MTwoTwoFourFourHighParents."+obj["kind"])
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists():assert path.read_bytes()==data
 else:
  with path.open("xb") as f:f.write(data)
 rows.append({"path":str(path),"historical_status":obj["native_status"],**pin(data)})
print(json.dumps({"status":"EXACT_HISTORICAL_OBJECT_BYTES_RESTORED","objects":rows,"native_calls":0,"qualification":"The later audit-only pass is recorded separately in NATIVE_STATUS_JOIN.json."}))
