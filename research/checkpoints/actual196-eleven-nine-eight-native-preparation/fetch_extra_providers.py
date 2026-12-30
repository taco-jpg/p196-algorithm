import base64,concurrent.futures,hashlib,json,pathlib,urllib.request,urllib.error
ROOT=pathlib.Path(__file__).resolve().parent
specs=json.loads((ROOT/"EXTRA_PROVIDER_SPECS.json").read_text())
dest=ROOT/"incoming";dest.mkdir(exist_ok=True)
def pin(raw):
 return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def fetch(x):
 p=x["pin"];path=dest/(p["git_blob"]+(".b64" if x["role"]=="object" else ""))
 try:
  if path.exists():
   data=path.read_bytes();raw=base64.b64decode(data) if x["role"]=="object" else data;route="EXISTING_EXACT_LOCAL"
  else:
   with urllib.request.urlopen(x["url"],timeout=90) as response:
    body=response.read(p["bytes"]*2+1000000)
   value=json.loads(body);assert value["sha"]==p["git_blob"] and value["encoding"]=="base64"
   raw=base64.b64decode(value["content"]);route="EXISTING_GITHUB_GIT_BLOB"
  got=pin(raw);assert got==p,(got,p)
  if not path.exists():path.write_bytes(base64.b64encode(raw) if x["role"]=="object" else raw)
  row={"module":x["module"],"role":x["role"],"status":"EXACT","pin":got,"route":route,"path":str(path)}
 except Exception as e:
  row={"module":x["module"],"role":x["role"],"status":"FAILED","expected":p,"error_type":type(e).__name__,"error":str(e)}
 receipt=ROOT/"extra-receipts";receipt.mkdir(exist_ok=True)
 (receipt/(p["git_blob"]+".json")).write_text(json.dumps(row,indent=2)+"\n")
 return row
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:results=list(pool.map(fetch,specs))
out={"schema":"p196-bounded-extra-provider-fetch-v1","status":"ALL_EXACT" if all(r["status"]=="EXACT" for r in results) else "SOME_FETCHES_FAILED","records":results,"accepted_provider_builds":0,"accepted_provider_replays":0}
(ROOT/"EXTRA_PROVIDER_RESULT.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"status":out["status"],"exact":sum(r["status"]=="EXACT" for r in results),"failed":[r for r in results if r["status"]!="EXACT"]}),flush=True)
