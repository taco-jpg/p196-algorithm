import json,hashlib,sys
from pathlib import Path
inp=Path(sys.argv[1]); out=Path(sys.argv[2])
d=json.loads(inp.read_text())
assert not out.exists()
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b"blob "+str(n).encode()+b"\0")
 with p.open("rb") as f:
  while True:
   b=f.read(1048576)
   if not b:break
   s.update(b);g.update(b)
 return {"bytes":n,"sha256":s.hexdigest(),"git_blob":g.hexdigest()}
rows=[]
for x in d["members"]:
 got=pin(x["local_path"])
 assert got=={k:x["pin"][k] for k in ("bytes","sha256","git_blob")},x["id"]
 assert x["pin"]["genuine_read"] and x["pin"]["full_readback"]
 rows.append({"id":x["id"],"local_path":x["local_path"],**got,"local_exact":True,"producer_whole_readback":True,"reader":387})
r={"schema":"p196-387-exact-capsule-custody-v1","status":"PASS","member_count":len(rows),"members":rows,"native_calls":0,"proof_replays":0,"scope":"Exact file and existing producer readback accounting only; no Root or third-party whole-read claim."}
raw=json.dumps(r,indent=2)+"\n";out.write_text(raw)
print(json.dumps({"status":"PASS","member_count":len(rows),"report":pin(out),"path":str(out)}))
