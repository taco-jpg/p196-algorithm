#!/usr/bin/env python3
import hashlib,json,os,sys
from pathlib import Path
ROOT=Path(sys.argv[1]).resolve()
def pin(p):
 p=Path(p);n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(n).encode()+b"\0")
 with p.open("rb") as f:
  while True:
   b=f.read(1048576)
   if not b:break
   h.update(b);g.update(b)
 return {"path":str(p),"bytes":n,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
def write(p,x):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("x",encoding="utf-8",newline="\n") as f:
  f.write(x);f.flush();os.fsync(f.fileno())
def verify(p,expected):
 actual=pin(p)
 for k in ("bytes","sha256","git_blob"):
  if k in expected and actual[k]!=expected[k]:raise RuntimeError("Pin mismatch "+str(p)+" "+k)
 return actual
d=json.loads((ROOT/"PREPARATION_INPUT.json").read_text())
if d["root"]!=str(ROOT):raise RuntimeError("Root mismatch")
if (ROOT/"INPUT.json").exists() or (ROOT/"MATERIALIZATION.json").exists():raise RuntimeError("Existing materialization")
origins=[];rows=[]
for row in d["closure"]["rows"]:
 new={"module":row["module"],"authority":row.get("authority"),"imports":row.get("imports",[])}
 for kind,tree,suffix in (("source","sources",".lean"),("object","objects",".olean")):
  old=Path(row[kind]["path"]);oldpin=verify(old,row[kind])
  dest=ROOT/tree/Path(*row["module"].split(".")).with_suffix(suffix)
  dest.parent.mkdir(parents=True,exist_ok=True)
  if dest.exists():raise RuntimeError("Existing dependency destination "+str(dest))
  os.link(old,dest)
  new[kind]=verify(dest,oldpin)
  origins.append({"module":row["module"],"kind":kind,"origin":oldpin,"destination":new[kind],"method":"hardlink","same_inode":old.stat().st_ino==dest.stat().st_ino})
 rows.append(new)
d["closure"]={"nodes":len(rows),"rows":rows}
dep=next(x for x in rows if x["module"]==d["dependency"]["module"])
d["dependency"]["source"]=dep["source"]["path"];d["dependency"]["object"]=dep["object"]["path"]
rel=Path(*d["module"].split("."))
sp=ROOT/"sources"/rel.with_suffix(".lean");ap=ROOT/"audit"/"ImportedAudit.lean"
write(sp,d["source"]);write(ap,d["audit"])
source=verify(sp,d["sourcePin"]);audit=verify(ap,d["auditPin"])
write(ROOT/"INPUT.json",json.dumps(d,indent=2,ensure_ascii=False)+"\n")
m={"schema":"p196-agent387-downstream-materialization-v1","root":str(ROOT),"source":source,"audit":audit,
"dependency_source":dep["source"],"dependency_object":dep["object"],"closure":rows,"origins":origins,
"operator":387,"holder":370,"claim":d["claim"],"runtime_rebuilt":False,"accepted_provider_execution":0}
write(ROOT/"MATERIALIZATION.json",json.dumps(m,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"status":"MATERIALIZED","input":pin(ROOT/"INPUT.json"),"materialization":pin(ROOT/"MATERIALIZATION.json"),
"source":source,"audit":audit,"dependencies":len(rows),"all_hardlinks":all(x["same_inode"] for x in origins)},indent=2))
