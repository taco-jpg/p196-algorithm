import json,hashlib,pathlib
base=pathlib.Path("/workspace/scratch/p196-388-NOPQ-compatibility-native-v111/growing-B")
v=json.loads((base/"construction/INPUT.json").read_text())
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest()}
out={}
for key,path in [("source","sources/P196/Direct196Nongrowth/NOPQGrowingBCompatibility.lean"),("audit","audit/ImportedAudit.lean")]:
 b=v[key].encode(); p=base/path; p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("xb") as f:f.write(b)
 assert pin(b)==v[key+"_pin"]
 out[key]={"path":str(p),**pin(b)}
report={"status":"ONE_LITERAL_BUILD","files":out,"source_only":True,"native_executions":0}
(base/"construction/BUILD_RESULT.json").write_text(json.dumps(report,ensure_ascii=False,indent=2)+chr(10))
print(json.dumps(report,ensure_ascii=False))
