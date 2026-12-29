import json,sys,hashlib,os
from pathlib import Path
d=json.load(sys.stdin);r=Path(d["root"])
def pin(p):
 size=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(size).encode()+b"\0")
 with p.open("rb") as f:
  for b in iter(lambda:f.read(1048576),b""):h.update(b);g.update(b)
 return {"bytes":size,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
r.mkdir(parents=True,exist_ok=False)
written=[]
for name,raw in d["files"].items():
 p=r/name;p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("x") as f:f.write(raw)
 written.append({"path":str(p),**pin(p)})
links=[]
for row in d["rows"]:
 for kind,directory,suffix in [("source","sources",".lean"),("object","objects",".olean")]:
  old=Path(row[kind]["path"]);p=r/directory/Path(*row["module"].split(".")).with_suffix(suffix)
  expected={k:row[kind][k] for k in ("bytes","sha256","git_blob")}
  assert pin(old)==expected
  p.parent.mkdir(parents=True,exist_ok=True);os.link(old,p)
  assert pin(p)==expected
  links.append({"module":row["module"],"kind":kind,"original_path":str(old),"path":str(p),**expected,"hardlink":os.stat(old).st_ino==os.stat(p).st_ino})
out={"schema":"p196-R909-disabled-provider-materialization-v1","status":"DISABLED_SOURCE_PENDING","root":str(r),"files":written,"accepted_links":links,"source_created":False,"target_audit_created":False,"plan_generated":False,"activation_written":False,"native_calls":0}
with (r/"PROVIDER_MATERIALIZATION.json").open("x") as f:json.dump(out,f,indent=2);f.write("\n")
print(json.dumps(out))
