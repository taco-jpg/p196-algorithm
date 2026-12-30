import base64,gzip,hashlib,io,json,pathlib,zipfile,zlib
ROOT=pathlib.Path(__file__).resolve().parent
spec=json.loads((ROOT/"MISSING_THREE_SPECS.json").read_text())
def pin(data):
 return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def check(data,want):
 got=pin(data);assert got["bytes"]==want["bytes"] and got["sha256"]==want["sha256"]
 blob=want.get("git_blob",want.get("blob"));assert blob is None or got["git_blob"]==blob
 return got
def write(raw,p):
 check(raw,p);path=ROOT/"incoming"/(p["git_blob"]+".b64")
 encoded=base64.b64encode(raw)
 if path.exists():assert base64.b64decode(path.read_bytes())==raw
 else:path.write_bytes(encoded)
 return str(path)
records=[]
for p in spec["providers"]:
 t=p["object_transport"]
 if t["kind"]=="complete_accepted_zip":continue
 carrier=(ROOT/"carriers"/t["physical"]["git_blob"]).read_bytes();check(carrier,t["physical"])
 if t["kind"]=="gzip_base64":
  comp=base64.b64decode(b"".join(carrier.split()),validate=True)
  with gzip.GzipFile(fileobj=io.BytesIO(comp)) as f:raw=f.read(p["object"]["bytes"]+1)
  details={"physical":t["physical"],"compressed":pin(comp),"codec":"gzip-base64"}
 else:
  j=json.loads(carrier);assert j["schema"]==t["schema"] and j["module"]==p["module"] and j["role"]=="object"
  encoded=j["payload"].encode();check(encoded,j["encoded"])
  comp=base64.b64decode(encoded,validate=True);check(comp,j["compressed"])
  decoder=zlib.decompressobj();raw=decoder.decompress(comp,p["object"]["bytes"]+1)
  assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
  check(raw,j["raw"])
  details={"physical":t["physical"],"encoded":j["encoded"],"compressed":j["compressed"],"codec":"JSON-zlib-base64"}
 path=write(raw,p["object"]);records.append({"module":p["module"],"role":"object","path":path,**pin(raw),"route":details,"authority":p["authority"]})
a=spec["archive349"];parts=[]
for x in a["parts"]:
 b=(ROOT/"carriers"/x["pin"]["git_blob"]).read_bytes();check(b,x["pin"]);parts.append(b"".join(b.split()))
archive=base64.b64decode(b"".join(parts),validate=True);check(archive,a["archive"])
with zipfile.ZipFile(io.BytesIO(archive)) as z:
 info=z.getinfo(a["object_member"]["path"]);assert info.file_size==a["object_member"]["bytes"]
 with z.open(info) as f:raw=f.read(info.file_size+1)
check(raw,a["object_member"]);path=write(raw,a["object_member"])
records.append({"module":a["selected_module"],"role":"object","path":path,**pin(raw),"route":{"archive":a["archive"],"parts":a["parts"],"member":a["object_member"]["path"]},"qualification":a["qualification"]})
old=pathlib.Path("/workspace/scratch/02f47ca1bccf/p196-root95-original123-recovery148")
restored=json.loads((old/"RESTORE_RESULT.json").read_text());lookup={(r["module"],r["role"]):r for r in restored["records"]}
manifest=json.loads((ROOT/"NATIVE_MANIFEST.json").read_text())
for p in manifest["providers"]:
 for role in ["source","object"]:
  target=ROOT/"incoming"/(p[role]["git_blob"]+(".b64" if role=="object" else ""))
  if target.exists():continue
  prior=lookup.get((p["module"],role))
  if prior is None:continue
  data=pathlib.Path(prior["path"]).read_bytes();check(data,p[role])
  target.write_bytes(base64.b64encode(data) if role=="object" else data)
  records.append({"module":p["module"],"role":role,"path":str(target),**pin(data),"route":prior["route"]})
result={"schema":"p196-1198-extra-existing-transport-restoration-v1","status":"SELECTED_EXTRA_TRANSPORTS_EXACT","records":records,"original123_restore_receipt":pin((old/"RESTORE_RESULT.json").read_bytes()),"failed_standalone_fetch_receipt":pin((ROOT/"EXTRA_PROVIDER_RESULT.json").read_bytes()),"accepted_provider_builds":0,"accepted_provider_replays":0}
(ROOT/"EXTRA_TRANSPORT_RESTORATION.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"records":len(records),"selected_raw_bytes":sum(r["bytes"] for r in records)}))
