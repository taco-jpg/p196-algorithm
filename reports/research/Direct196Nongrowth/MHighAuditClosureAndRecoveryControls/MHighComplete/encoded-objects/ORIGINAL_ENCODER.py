import json,hashlib,base64,zlib,sys
from pathlib import Path
d=json.loads(Path(sys.argv[1]).read_text())
out=Path(d["destination"]);out.mkdir(parents=True,exist_ok=True)
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def write(path,value):
 raw=(json.dumps(value,indent=2)+"\n").encode()
 assert len(raw)<=196608
 if path.exists():assert path.read_bytes()==raw
 else:path.write_bytes(raw)
 return {"path":str(path),**pin(raw)}
rows=[]
for entry in d["entries"]:
 expected=entry["pin"];data=Path(expected["path"]).read_bytes()
 assert pin(data)=={k:expected[k] for k in ("bytes","sha256","git_blob")}
 compressed=zlib.compress(data,9);text=base64.b64encode(compressed).decode()
 parts=[]
 for number,start in enumerate(range(0,len(text),150000)):
  value={"schema":"p196-387-MHigh-recovery-object-part-v1","phase":entry["phase"],"kind":entry["kind"],"native_status":entry["native_status"],"native_admission":False,"raw":pin(data),"encoding":"zlib-base64","index":number,"base64":text[start:start+150000]}
  name=entry["phase"]+"-"+entry["kind"]+"-"+str(number).zfill(3)+".json"
  parts.append(write(out/name,value))
 rebuilt=zlib.decompress(base64.b64decode("".join(json.loads(Path(p["path"]).read_text())["base64"] for p in parts)))
 assert rebuilt==data
 rows.append({"phase":entry["phase"],"kind":entry["kind"],"native_status":entry["native_status"],"native_admission":False,"raw":expected,"compressed":pin(compressed),"encoding":"zlib-base64","parts":parts,"exact_roundtrip":True})
manifest={"schema":"p196-387-MHigh-recovered-object-manifest-v1","objects":rows,"native_calls":0,"source_changes":0,"proof_replays":0,"all_roundtrips_exact":True,"maximum_part_bytes":max(p["bytes"] for r in rows for p in r["parts"]),"qualification":"Binary preservation only. Original ilean is diagnostic after failed compilation; selected olean/ilean retain compile/default-checker PASS with imported-audit timeout, not THREEPASS."}
raw=(json.dumps(manifest,indent=2)+"\n").encode();p=out/"MANIFEST.json"
if p.exists():assert p.read_bytes()==raw
else:p.write_bytes(raw)
print(json.dumps({"status":"EXACT_BINARY_RECOVERY_ONLY","manifest":{"path":str(p),**pin(raw)},"objects":len(rows),"parts":sum(len(r["parts"]) for r in rows),"native_calls":0}))
