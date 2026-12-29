import json,hashlib,base64,zlib,sys
from pathlib import Path
root=Path(sys.argv[1]).resolve()
selected=Path(sys.argv[2]).resolve()
out=root/"encoded-objects";out.mkdir(exist_ok=True)
def bp(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def write(path,obj):
 raw=(json.dumps(obj,indent=2)+"\n").encode()
 assert len(raw)<=196608
 if path.exists():assert path.read_bytes()==raw
 else:path.write_bytes(raw)
 return {"path":str(path),**bp(raw)}
entries=[]
for phase,where,status in (("FAILED_ATTEMPT1",root,"FAILED_COMPILE_NOT_ADMITTED"),("SELECTED",selected,"THREEPASS")):
 result=json.loads((where/"RESULT.json").read_text())
 for kind,expected in result["outputs"].items():
  data=Path(expected["path"]).read_bytes()
  assert bp(data)=={k:expected[k] for k in ("bytes","sha256","git_blob")}
  packed=zlib.compress(data,9);b64=base64.b64encode(packed).decode()
  parts=[]
  for index,start in enumerate(range(0,len(b64),150000)):
   fragment=b64[start:start+150000]
   item={"schema":"p196-387-exact-zlib-base64-object-part-v1","phase":phase,"object_kind":kind,"status":status,"raw_pin":bp(data),"encoding":"zlib-base64","index":index,"base64":fragment}
   parts.append(write(out/(phase+"-"+kind+"-"+str(index).zfill(3)+".json"),item))
  restored=zlib.decompress(base64.b64decode("".join(json.loads(Path(p["path"]).read_text())["base64"] for p in parts)))
  assert restored==data
  entries.append({"phase":phase,"kind":kind,"status":status,"raw":expected,"encoding":"zlib-base64","compressed":bp(packed),"parts":parts,"exact_roundtrip":True})
manifest={"schema":"p196-387-exact-native-encoded-objects-v1","holder":370,"operator":387,"objects":entries,"native_calls":0,"all_parts_maximum_bytes":max(p["bytes"] for o in entries for p in o["parts"]),"all_roundtrips_exact":True}
p=out/"MANIFEST.json";raw=(json.dumps(manifest,indent=2)+"\n").encode()
if p.exists():assert p.read_bytes()==raw
else:p.write_bytes(raw)
print(json.dumps({"manifest":{"path":str(p),**bp(raw)},"part_count":sum(len(x["parts"]) for x in entries),"objects":len(entries),"max_part_bytes":manifest["all_parts_maximum_bytes"],"status":"EXACT_ROUNDTRIP"}))
