#!/usr/bin/env python3
"""Copy exact old26 pairs plus the already verified late333 pair. No native."""
from pathlib import Path
import hashlib,json
W=Path("/workspace/scratch/p196-local-early333-5c8c105226cc-v1")
B=Path("/workspace/library-files/p196-root178-early333-local-intake-5c8c105226cc")
cache=Path("/workspace/scratch/5c8c105226cc/provider_cache/early333")
oldreceipt=Path("/workspace/scratch/5c8c105226cc/custody/late333_exact26_restoration.json")
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def enc(x):return (json.dumps(x,indent=2,sort_keys=True)+"\n").encode()
R=json.loads(oldreceipt.read_bytes());late=json.loads((B/"input/late333_provider.selected.json").read_bytes())
assert R["required"]==R["complete"]==26 and len(R["rows"])==26
cache.mkdir(parents=True,exist_ok=False);rows=[]
for old in R["rows"]:
 row={"module":old["module"],"complete":True,"files":{},"origin":"EXACT_ROOT26_COPY_ONLY","original_restoration_row":old}
 for kind,base,suffix in (("source","sources",".lean"),("object","lib",".olean")):
  original=old["files"][kind];src=Path(original["destination"]);raw=src.read_bytes()
  assert pin(raw)==original["pin"]
  dst=cache/base/(old["module"].replace(".","/")+suffix);dst.parent.mkdir(parents=True,exist_ok=True)
  with dst.open("xb") as f:f.write(raw)
  dst.chmod(0o444);assert pin(dst.read_bytes())==original["pin"]
  row["files"][kind]={"destination":str(dst),"origin":str(src),"status":"EXACT_WHOLE_READBACK","pin":original["pin"]}
 rows.append(row)
row={"module":late["module"],"complete":True,"files":{},"origin":"ORIGINAL_LATE333_LOCAL_FOUR_GATE_OBJECT",
     "authority":late["authority"]["component_acceptance"],"original_entry":late["authority"]["source_consumption"]}
for kind,base,suffix,pathkey in (("source","sources",".lean","observed_original_source_path"),
                               ("object","lib",".olean",None)):
 src=Path(late[pathkey] if pathkey else late["object_transport"]["observed_original_path"])
 raw=src.read_bytes();assert pin(raw)==late[kind]
 dst=cache/base/(late["module"].replace(".","/")+suffix);dst.parent.mkdir(parents=True,exist_ok=True)
 with dst.open("xb") as f:f.write(raw)
 dst.chmod(0o444);assert pin(dst.read_bytes())==late[kind]
 row["files"][kind]={"destination":str(dst),"origin":str(src),"status":"EXACT_WHOLE_READBACK","pin":late[kind]}
rows.append(row)
receipt={"schema":"p196.early333.exact27.copy-custody.v1","destination":str(cache),"required":27,"complete":27,
 "original26_restoration":pin(oldreceipt.read_bytes()),"new_local_authority":late["authority"]["component_acceptance"],
 "rows":rows,"native_actions":0,"provider_builds":0,"provider_replays":0,
 "qualification":"Only exact existing source/object bytes were copied and whole-readback checked. The original26 authority and original late333 four gates are retained; no new proof credit or canonical promotion."}
out=W/"input/RESTORATION27.json";out.parent.mkdir(parents=True,exist_ok=True)
with out.open("xb") as f:f.write(enc(receipt))
print(json.dumps({"receipt":pin(out.read_bytes()),"copied_pairs":27,"native_actions":0,"provider_builds":0,"provider_replays":0}))
