#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
root=Path(sys.argv[1]).resolve()
def pin(p):
 n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(n).encode()+bytes([0]))
 with p.open("rb") as f:
  for b in iter(lambda:f.read(1024*1024),b""):h.update(b);g.update(b)
 return {"bytes":n,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
mode=sys.argv[2]
if mode=="manifest":
 names=["RESULT.json","NATIVE_ATTEMPT_STARTED.json"]+sorted(str(p.relative_to(root)) for p in (root/"logs").glob("*") if p.is_file())
 print(json.dumps({"root":str(root),"files":[{"path":n,**pin(root/n),"characters":len((root/n).read_text())} for n in names if (root/n).exists()]}))
elif mode=="chunk":
 name=sys.argv[3];start=int(sys.argv[4]);count=int(sys.argv[5])
 p=(root/name).resolve()
 if not p.is_relative_to(root):raise ValueError("outside exact target")
 raw=p.read_text()
 print(json.dumps({"path":name,"start":start,"count":len(raw[start:start+count]),"raw":raw[start:start+count]},ensure_ascii=False))
else:raise ValueError("mode")
