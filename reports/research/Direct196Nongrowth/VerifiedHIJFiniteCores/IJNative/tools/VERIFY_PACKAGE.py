#!/usr/bin/env python3
import base64,hashlib,json,sys
from pathlib import Path
ROOT=Path(sys.argv[1]).resolve()
def pbytes(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def checked(raw,p):
 v=pbytes(raw)
 for k in ("bytes","sha256","git_blob"):
  assert v[k]==p[k],(k,v[k],p[k])
 return v
m=json.loads((ROOT/"encoded"/"MANIFEST.json").read_text())
results=[]
for o in m["objects"]:
 chunks=[]
 for i,p in enumerate(o["parts"]):
  raw=Path(p["path"]).read_bytes();checked(raw,p);assert len(raw)<=196608
  e=json.loads(raw);assert e["index"]==i and e["total"]==len(o["parts"])
  assert e["attempt"]==o["attempt"] and e["kind"]==o["kind"]
  b=base64.b64decode(e["content"],validate=True);checked(b,e["raw_part"]);chunks.append(b)
 joined=b"".join(chunks);checked(joined,o["object"])
 assert joined==Path(o["object"]["path"]).read_bytes()
 results.append({"attempt":o["attempt"],"kind":o["kind"],"parts":len(chunks),"object":o["object"],"round_trip_exact":True})
r0=json.loads((ROOT/"RESULT.json").read_text())
r1=json.loads((ROOT/"attempt2-unused-private-binders"/"RESULT.json").read_text())
assert r0["status"]=="FAILED_COMPILE"
assert r1["status"]=="THREEPASS_EXACT_SELECTED_TARGET"
assert [s["status"] for s in r1["stages"]]==["PASS","PASS","PASS"]
assert all(s.get("same_object_unchanged",True) for s in r1["stages"])
assert r1["operator"]==387 and r1["holder"]==370
assert r0["selected_and_dependency_unchanged"] and r1["selected_and_dependency_unchanged"]
total=r0["active_seconds"]+r1["active_seconds"];assert total<=300
assert r1["stages"][1]["active_seconds"]<=120
report={"schema":"p196-agent387-I-to-J-packaging-validation-v1","status":"PASS",
"objects":results,"encoded_parts":sum(x["parts"] for x in results),"max_encoded_part_bytes":196608,
"original_status":r0["status"],"selected_status":r1["status"],"selected_source":r1["selected"]["source"],
"selected_audit":r1["selected"]["audit"],"all_three_stages":True,"same_object":True,
"total_active_seconds":total,"total_cleanup_seconds":r0["cleanup_seconds"]+r1["cleanup_seconds"],
"native_replays_by_packager":0,"accepted_provider_rebuilds":0}
out=ROOT/"PACKAGING_VALIDATION.json"
with out.open("x",encoding="utf-8",newline="\n") as f:f.write(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"report":pbytes(out.read_bytes()),"status":"PASS","encoded_parts":report["encoded_parts"],"total_active_seconds":total}))
