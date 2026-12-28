#!/usr/bin/env python3
import hashlib,json,shutil,sys
from pathlib import Path
ROOT=Path(sys.argv[1]).resolve()
d=json.loads((ROOT/"INPUT.json").read_text())
assert d["root"]==str(ROOT)
def pin(path):
 p=Path(path); b=p.read_bytes()
 return {"path":str(p),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest()}
def exact(path,sha,git=None):
 p=pin(path)
 assert p["sha256"]==sha,("SHA256 mismatch",p)
 if git is not None: assert p["git_blob"]==git,("Git mismatch",p)
 return p
def write(path,raw):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open("x",encoding="utf-8",newline="") as f: f.write(raw)
def copy_dep(dep):
 rel=Path(*dep["module"].split("."))
 source=ROOT/"sources"/rel.with_suffix(".lean")
 obj=ROOT/"objects"/rel.with_suffix(".olean")
 if "inline_source" in dep:
  write(source,dep["inline_source"])
 else:
  exact(dep["source"],dep["sourceSHA256"],dep.get("sourceGit"))
  source.parent.mkdir(parents=True,exist_ok=True)
  assert not source.exists()
  shutil.copyfile(dep["source"],source)
 exact(dep["object"],dep["objectSHA256"],dep.get("objectGit"))
 obj.parent.mkdir(parents=True,exist_ok=True)
 assert not obj.exists()
 shutil.copyfile(dep["object"],obj)
 return {"module":dep["module"],"source":exact(source,dep["sourceSHA256"],dep.get("sourceGit")),"object":exact(obj,dep["objectSHA256"],dep.get("objectGit")),"authority":dep.get("authority",dep.get("acceptedKey"))}
assert not (ROOT/"MATERIALIZATION.json").exists()
rel=Path(*d["module"].split("."))
source=ROOT/"sources"/rel.with_suffix(".lean")
audit=ROOT/"audit"/"ImportedAudit.lean"
write(source,d["source"]);write(audit,d["audit"])
primary=copy_dep(d["dependency"])
additional=[copy_dep(x) for x in d.get("additional_dependencies",[])]
m={"schema":"verification387-isolated-native-materialization-v1","root":str(ROOT),"module":d["module"],"source":exact(source,d["sourcePin"]["sha256"],d["sourcePin"]["git_blob"]),"audit":exact(audit,d["auditPin"]["sha256"],d["auditPin"]["git_blob"]),"dependency_source":primary["source"],"dependency_object":primary["object"],"additional_dependencies":additional,"provider_builds":0,"native_processes":0}
write(ROOT/"MATERIALIZATION.json",json.dumps(m,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"status":"MATERIALIZED","root":str(ROOT),"imports":1+len(additional),"source":m["source"],"audit":m["audit"],"materialization":pin(ROOT/"MATERIALIZATION.json")}))
