#!/usr/bin/env python3
import base64,hashlib,json,os,sys
from pathlib import Path
ROOT=Path(sys.argv[1]).resolve()
OUT=ROOT/"encoded";OUT.mkdir(exist_ok=False)
def bytes_pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def file_pin(p):
 p=Path(p);n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(n).encode()+b"\0")
 with p.open("rb") as f:
  while True:
   b=f.read(1048576)
   if not b:break
   h.update(b);g.update(b)
 return {"path":str(p),"bytes":n,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
def write(p,v):
 raw=(json.dumps(v,indent=2,ensure_ascii=False)+"\n").encode()
 if len(raw)>196608:raise RuntimeError("Encoded part exceeds bound")
 with Path(p).open("xb") as f:f.write(raw);f.flush();os.fsync(f.fileno())
 return {"path":str(p),**bytes_pin(raw)}
records=[]
for tag,attempt in [("R0_FAILED",ROOT),("R1_SELECTED",ROOT/"attempt2-unused-private-binders")]:
 result=json.loads((attempt/"RESULT.json").read_text())
 if result["status"]=="RUNNING":raise RuntimeError("Attempt still running")
 for kind,p in result.get("outputs",{}).items():
  source=Path(p["path"]);actual=file_pin(source)
  for k in ("bytes","sha256","git_blob"):
   if actual[k]!=p[k]:raise RuntimeError("Object pin mismatch")
  total=(actual["bytes"]+131071)//131072;parts=[]
  with source.open("rb") as f:
   for i in range(total):
    chunk=f.read(131072)
    item={"schema":"p196-agent387-I-to-J-object-part-v1","attempt":tag,"kind":kind,
      "object":actual,"index":i,"total":total,"raw_part":bytes_pin(chunk),
      "encoding":"base64","content":base64.b64encode(chunk).decode("ascii")}
    path=OUT/(tag+"-"+kind+"-"+str(i).zfill(3)+".json")
    parts.append(write(path,item))
   if f.read(1):raise RuntimeError("Unexpected remaining object bytes")
  records.append({"attempt":tag,"native_status":result["status"],"kind":kind,"object":actual,"parts":parts})
manifest={"schema":"p196-agent387-I-to-J-object-parts-manifest-v1","root":str(ROOT),"max_encoded_part_bytes":196608,
"raw_chunk_bytes":131072,"objects":records,"qualification":"R0_FAILED output is failed-attempt metadata only, not an accepted object. R1_SELECTED identities bind the exact three-stage result."}
raw=json.dumps(manifest,indent=2,ensure_ascii=False)+"\n"
with (OUT/"MANIFEST.json").open("x",encoding="utf-8",newline="\n") as f:f.write(raw);f.flush();os.fsync(f.fileno())
print(json.dumps({"manifest":file_pin(OUT/"MANIFEST.json"),"object_count":len(records),
"part_count":sum(len(x["parts"]) for x in records)},indent=2))
