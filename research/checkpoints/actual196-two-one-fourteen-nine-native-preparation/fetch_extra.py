import base64,concurrent.futures,hashlib,json,pathlib,urllib.request
ROOT=pathlib.Path(__file__).resolve().parent
spec=json.loads((ROOT/"EXTRA_OBJECTS.json").read_text())
def fetch(x):
 p=x["pin"];path=ROOT/"incoming"/(p["git_blob"]+".b64")
 if path.exists():raw=base64.b64decode(path.read_bytes())
 else:
  with urllib.request.urlopen(x["url"],timeout=120) as response:
   if x.get("json"):
    value=json.load(response);assert value["sha"]==p["git_blob"] and value["encoding"]=="base64";raw=base64.b64decode(value["content"])
   else:raw=response.read(p["bytes"]+1)
 pin={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
 assert pin==p,(pin,p)
 if not path.exists():path.write_bytes(base64.b64encode(raw))
 return {"module":x["module"],**pin}
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:rows=list(pool.map(fetch,spec))
(ROOT/"EXTRA_OBJECT_RECEIPT.json").write_text(json.dumps({"status":"ALL_EXACT","records":rows,"accepted_provider_builds":0,"accepted_provider_replays":0},indent=2)+"\n")
print(json.dumps(rows))
