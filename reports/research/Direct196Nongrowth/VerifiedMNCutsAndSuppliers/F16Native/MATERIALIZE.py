#!/usr/bin/env python3
import hashlib,json,os,sys
from pathlib import Path
ROOT=Path(sys.argv[1]).resolve()
d=json.loads((ROOT/"INPUT.json").read_text())
assert d["root"]==str(ROOT)
def pin(path):
 p=Path(path); size=p.stat().st_size
 h=hashlib.sha256(); g=hashlib.sha1(b"blob "+str(size).encode()+bytes([0]))
 with p.open("rb") as f:
  for block in iter(lambda:f.read(1024*1024),b""):h.update(block);g.update(block)
 return {"path":str(p),"bytes":size,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
def exact(path,sha,git=None):
 x=pin(path);assert x["sha256"]==sha,("SHA",x)
 if git is not None:assert x["git_blob"]==git,("Git",x)
 return x
def selected(path,raw,expected):
 path.parent.mkdir(parents=True,exist_ok=True)
 if not path.exists():
  with path.open("x",encoding="utf-8",newline="") as f:f.write(raw)
 return exact(path,expected["sha256"],expected["git_blob"])
actions=[]
def dep_copy(dep):
 rel=Path(*dep["module"].split("."))
 src=ROOT/"sources"/rel.with_suffix(".lean")
 obj=ROOT/"objects"/rel.with_suffix(".olean")
 origin_s=Path(dep["source"]); origin_o=Path(dep["object"])
 exact(origin_s,dep["sourceSHA256"],dep["sourceGit"])
 exact(origin_o,dep["objectSHA256"],dep["objectGit"])
 src.parent.mkdir(parents=True,exist_ok=True);obj.parent.mkdir(parents=True,exist_ok=True)
 if not src.exists():
  with src.open("xb") as f:f.write(origin_s.read_bytes())
 exact(src,dep["sourceSHA256"],dep["sourceGit"])
 if obj.exists():
  exact(obj,dep["objectSHA256"],dep["objectGit"])
  if not os.path.samefile(origin_o,obj):
   obj.unlink();os.link(origin_o,obj)
   actions.append({"module":dep["module"],"action":"replace exact newly created duplicate with accepted immutable hardlink"})
 else:
  os.link(origin_o,obj)
  actions.append({"module":dep["module"],"action":"create accepted immutable hardlink"})
 assert os.path.samefile(origin_o,obj)
 return {"module":dep["module"],"source":exact(src,dep["sourceSHA256"],dep["sourceGit"]),"object":exact(obj,dep["objectSHA256"],dep["objectGit"]),"authority":dep["authority"],"object_storage":"hardlink; never executed or modified as a target"}
assert not (ROOT/"MATERIALIZATION.json").exists()
rel=Path(*d["module"].split("."))
source=selected(ROOT/"sources"/rel.with_suffix(".lean"),d["source"],d["sourcePin"])
audit=selected(ROOT/"audit"/"ImportedAudit.lean",d["audit"],d["auditPin"])
primary=dep_copy(d["dependency"])
additional=[dep_copy(x) for x in d["additional_dependencies"]]
m={"schema":"verification387-isolated-native-materialization-v2-hardlink","root":str(ROOT),"module":d["module"],"source":source,"audit":audit,"dependency_source":primary["source"],"dependency_object":primary["object"],"additional_dependencies":additional,"provider_builds":0,"native_processes":0,"execution_enabled":d.get("execution_enabled",False),"claim":d.get("claim"),"bounds":d.get("bounds"),"storage_actions":actions,"prior_preparation_failure":"ee61559f21ac65fce7af911770d17e3e16ebb19b"}
with (ROOT/"MATERIALIZATION.json").open("x",encoding="utf-8",newline="") as f:f.write(json.dumps(m,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"status":"MATERIALIZED","root":str(ROOT),"imports":1+len(additional),"source":source,"audit":audit,"materialization":pin(ROOT/"MATERIALIZATION.json"),"native_executions":0}))
