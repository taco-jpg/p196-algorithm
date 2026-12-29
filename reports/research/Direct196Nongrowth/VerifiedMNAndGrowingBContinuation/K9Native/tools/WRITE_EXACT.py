import json, pathlib, hashlib, sys
x=json.loads(sys.stdin.read())
p=pathlib.Path(x["path"]); p.parent.mkdir(parents=True,exist_ok=True)
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
want={k:x["pin"][k] for k in ("bytes","sha256","git_blob")}
existing=p.read_bytes() if p.exists() else b""
if pin(existing)==want:
 print(json.dumps({"path":str(p),"status":"EXACT_EXISTING",**want}))
else:
 assert len(existing)==x["offset_bytes"],(str(p),len(existing),x["offset_bytes"])
 data=x["chunk"].encode("utf-8")
 with p.open("ab" if p.exists() else "xb") as f:f.write(data)
 if x["final"]:
  assert pin(p.read_bytes())==want
 print(json.dumps({"path":str(p),"status":"EXACT_FINAL" if x["final"] else "PART_WRITTEN","bytes_now":p.stat().st_size}))
