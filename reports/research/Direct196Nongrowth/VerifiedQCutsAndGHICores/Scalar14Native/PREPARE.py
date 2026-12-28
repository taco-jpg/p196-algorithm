#!/usr/bin/env python3
import os,json,hashlib,pathlib,sys
root=pathlib.Path(sys.argv[1]);d=json.loads((root/"INPUT.json").read_text())
def pin(p):
 p=pathlib.Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b"blob "+str(n).encode()+b"\0")
 with p.open("rb") as f:
  for b in iter(lambda:f.read(1048576),b""):s.update(b);g.update(b)
 return dict(path=str(p),bytes=n,sha256=s.hexdigest(),git_blob=g.hexdigest())
def put(p,raw):
 p=pathlib.Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("x",encoding="utf8",newline="\n") as f:f.write(raw)
 return pin(p)
def link(source,destination,sha):
 source=pathlib.Path(source);destination=pathlib.Path(destination)
 assert pin(source)["sha256"]==sha
 destination.parent.mkdir(parents=True,exist_ok=True)
 os.link(source,destination)
 return pin(destination)
assert str(root)==d["root"]
sp=put(d["sourcePin"]["path"],d["source"]);ap=put(d["auditPin"]["path"],d["audit"])
assert sp["git_blob"]==d["sourcePin"]["git_blob"] and ap["git_blob"]==d["auditPin"]["git_blob"]
dep=d["dependency"]["acceptedKey"]["selected"]
ds=link(dep["source"]["path"],root/"sources/P196/Foundations/LychrelDigitSums.lean",d["dependency"]["sourceSHA256"])
do=link(dep["object"]["path"],root/"objects/P196/Foundations/LychrelDigitSums.olean",d["dependency"]["objectSHA256"])
runner=pathlib.Path("/workspace/scratch/p196-direct386-original8-L-native-v105/modules/NongrowingReflectedZeroOneOneHighExit/attempt-0001/RUN.py")
assert pin(runner)["git_blob"]=="8fc96f41376067df4b98e34bbe9bed763812cfbe"
put(root/"RUN.py",runner.read_text())
m=dict(schema="direct386-native-materialization-v1",root=str(root),source=sp,audit=ap,dependency_source=ds,dependency_object=do,additional_dependencies=[],provider_builds=0,native_processes=0,hardlink_only=True)
put(root/"MATERIALIZATION.json",json.dumps(m,indent=2)+"\n")
print(json.dumps(dict(status="MATERIALIZED_NATIVE0",source=sp,audit=ap,input=pin(root/"INPUT.json"),runner=pin(root/"RUN.py"),materialization=pin(root/"MATERIALIZATION.json"))))
