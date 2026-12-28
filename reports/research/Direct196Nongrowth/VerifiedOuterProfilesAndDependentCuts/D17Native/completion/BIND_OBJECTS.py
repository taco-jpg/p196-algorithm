#!/usr/bin/env python3
import hashlib,json,os,sys
from pathlib import Path
root=Path(sys.argv[1]).resolve()
d=json.loads((root/"INPUT.json").read_text())
def pin(p):
 p=Path(p);size=p.stat().st_size
 h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(size).encode()+bytes([0]))
 with p.open("rb") as f:
  for b in iter(lambda:f.read(1024*1024),b""):h.update(b);g.update(b)
 return {"path":str(p),"bytes":size,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
rel=Path(*d["module"].split("."))
bound={}
for kind,expected in d["existing_target_objects"].items():
 original=Path(expected["path"]);before=pin(original)
 for key in ("bytes","sha256","git_blob"):assert before[key]==expected[key],(kind,key)
 target=root/"objects"/rel.with_suffix("."+kind)
 target.parent.mkdir(parents=True,exist_ok=True)
 assert not target.exists()
 os.link(original,target)
 after=pin(target)
 for key in ("bytes","sha256","git_blob"):assert after[key]==before[key],(kind,key)
 assert os.path.samefile(original,target)
 bound[kind]={"original":before,"completion_path":after,"same_inode":True}
receipt={"schema":"verification387-existing-native-object-hardlink-v1","compiled_receipt":d["compiled_receipt"],"bound":bound,"compiler_processes":0,"provider_builds":0}
with (root/"TARGET_OBJECT_BINDING.json").open("x",encoding="utf-8",newline="") as f:f.write(json.dumps(receipt,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"status":"SAME_COMPILED_OBJECTS_BOUND","objects":bound,"binding":pin(root/"TARGET_OBJECT_BINDING.json")}))
