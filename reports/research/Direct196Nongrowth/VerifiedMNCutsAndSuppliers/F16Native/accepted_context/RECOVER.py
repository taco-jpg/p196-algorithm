import base64,hashlib,json,shutil,sys
from pathlib import Path
ROOT=Path(sys.argv[1]).resolve()
d=json.loads((ROOT/"CONTEXT_INPUT.json").read_text())
assert d["root"]==str(ROOT)
def pin(path):
 p=Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1()
 g.update(b"blob "+str(n).encode()+bytes([0]))
 with p.open("rb") as f:
  while True:
   b=f.read(1024*1024)
   if not b:break
   s.update(b);g.update(b)
 return {"path":str(p),"bytes":n,"sha256":s.hexdigest(),"git_blob":g.hexdigest()}
def verify(path,expected):
 v=pin(path)
 for k in ["bytes","sha256","git_blob"]:
  if k in expected:assert v[k]==expected[k],(path,k,v[k],expected[k])
 return v
def write(path,data):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open("xb") as f:f.write(data)
records=[]
for item in d["recovered"]:
 b64="".join((ROOT/"recovery-parts"/x["name"]).read_text() for x in item["parts"])
 b=base64.b64decode(b64,validate=True)
 assert len(b)==item["carrier"]["bytes"]
 assert hashlib.sha256(b).hexdigest()==item["carrier"]["sha256"]
 assert hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest()==item["objectGit"]
 rel=Path(*item["module"].split("."))
 source=ROOT/"sources"/rel.with_suffix(".lean");obj=ROOT/"objects"/rel.with_suffix(".olean")
 write(source,item["source"].encode());write(obj,b)
 records.append({"module":item["module"],"source":verify(source,item["sourcePin"]),"object":verify(obj,{"bytes":item["carrier"]["bytes"],"sha256":item["carrier"]["sha256"],"git_blob":item["objectGit"]}),"origin":item["carrier"],"method":"Exact immutable carrier recovery; provider not executed"})
for item in d["copy_only"]:
 rel=Path(*item["module"].split("."))
 result={"module":item["module"],"method":"Copy existing accepted local source/object; no provider execution"}
 for k,folder,suffix in [("source","sources",".lean"),("object","objects",".olean")]:
  verify(item[k]["path"],item[k]);dest=ROOT/folder/rel.with_suffix(suffix)
  dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists()
  shutil.copyfile(item[k]["path"],dest);result[k]=verify(dest,item[k])
 records.append(result)
runtime={}
for k,sha in [("compiler",d["historical_runtime"]["lean_sha256"]),("checker",d["historical_runtime"]["checker_sha256"])]:
 runtime[k]=verify(d["runtime"][k]["path"],{"sha256":sha})
out={"schema":"verification387-D17-accepted-closure-recovery-result-v1","status":"EIGHT_EXACT_ACCEPTED_DEPENDENCIES_AND_RUNTIME_READY_D17_KERNEL_SOURCE_PENDING","context_input":pin(ROOT/"CONTEXT_INPUT.json"),"recovery_code":pin(__file__),"dependencies":records,"runtime":runtime,"sysroot":d["runtime"]["sysroot"],"provider_builds":0,"provider_replays":0,"D17_native_calls":0,"selected_D17_source":None,"selected_D17_audit":d["unchanged_D17_audit"],"native_claim":None,"native_bounds":None,"prior_cost_reset":False}
write(ROOT/"CONTEXT_RESULT.json",(json.dumps(out,indent=2)+"\n").encode())
print(json.dumps({"status":out["status"],"dependencies":len(records),"result":pin(ROOT/"CONTEXT_RESULT.json"),"provider_builds":0,"D17_native_calls":0}))
