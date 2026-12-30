import ast,base64,concurrent.futures,gzip,hashlib,json,os,pathlib,re,shutil,tarfile,urllib.request,zlib,sys
ROOT=pathlib.Path(__file__).resolve().parent
REPO="taco-jpg/p196-algorithm"
MANIFEST=json.loads((ROOT/"CZERO_NATIVE_MANIFEST.json").read_text())
INPUT_CACHE=ROOT/"accepted-inputs";INPUT_CACHE.mkdir(exist_ok=True)
OUT=ROOT/"provider-restoration"/sys.argv[1];OUT.mkdir(parents=True,exist_ok=False)
source=(ROOT/"original_controller.py").read_text()
nodes=[]
for n in ast.parse(source).body:
 if isinstance(n,ast.FunctionDef) and (n.name in {"pin_bytes","pin","write_json","checked","put","fetch_blob"} or n.name.startswith("_transport_")):nodes.append(n)
 if isinstance(n,ast.ClassDef) and n.name=="_TransportBoundedReader":nodes.append(n)
exec(compile(ast.Module(body=nodes,type_ignores=[]),"<literal original transports>","exec"))
_TRANSPORT_PLAN=None;_TRANSPORT_ARCHIVES=set();_TRANSPORT_INSTALLED_BYTES=0;_TRANSPORT_ROWS={};_TRANSPORT_PHYSICAL={}
_MAX_RAW_MEMBER=16*1024**2;_MAX_PHYSICAL_MEMBER=8*1024**2;_MAX_LOGICAL_PACKET=16*1024**2
def _fetch_git_blob(spec,repo=REPO):
 req=urllib.request.Request("https://api.github.com/repos/"+repo+"/git/blobs/"+spec["git_blob"],headers={"Accept":"application/vnd.github+json","User-Agent":"P196-accepted-byte-recovery"})
 with urllib.request.urlopen(req,timeout=90) as response:value=json.load(response)
 assert value["sha"]==spec["git_blob"] and value["encoding"]=="base64"
 data=base64.b64decode(value["content"]);checked(data,spec)
 return data
def cache(data,spec):
 checked(data,spec);path=INPUT_CACHE/spec["git_blob"]
 if path.exists():assert path.read_bytes()==data
 else:path.write_bytes(data)
def download_part(row):
 path=INPUT_CACHE/row["git_blob"]
 if path.exists():checked(path.read_bytes(),row);return
 url="https://raw.githubusercontent.com/"+REPO+"/"+row["commit"]+"/"+row["path"]
 with urllib.request.urlopen(url,timeout=120) as response:data=response.read(row["bytes"]+1)
 cache(data,row)
plan=json.loads((ROOT/"CZERO_TRANSPORT_PLAN.json").read_text())
cache((ROOT/"CZERO_TRANSPORT_PLAN.json").read_bytes(),MANIFEST["input_transport_plan"])
archive=plan["archives"]["carrier85"]
cache((ROOT/"carrier85_manifest.json").read_bytes(),archive["manifest_pin"])
cache((ROOT/"carrier85_inventory.json").read_bytes(),archive["inventory_pin"])
carrier=json.loads((ROOT/"carrier85_manifest.json").read_text())
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:list(pool.map(download_part,carrier["parts"]))
print(json.dumps({"archive_parts":8,"status":"EXACT_ARCHIVE_PARTS_DOWNLOADED"}),flush=True)
records=[]
for index,provider in enumerate(MANIFEST["providers"]):
 for role in ["source","object"]:
  expected=_transport_pin(provider[role]);data=fetch_blob(expected)
  records.append({"module":provider["module"],"role":role,"path":str(INPUT_CACHE/expected["git_blob"]),**pin_bytes(data)})
 if index%10==0:print(json.dumps({"restored_providers":index+1,"total":len(MANIFEST["providers"])}),flush=True)
result={"schema":"p196-root95-fresh-host-accepted-restoration-v1","status":"ALL_EXPECTED_BYTES_RESTORED","provider_count":len(MANIFEST["providers"]),"roles":len(records),"raw_bytes":sum(r["bytes"] for r in records),"records":records,"native_calls":0,"accepted_provider_builds":0,"accepted_provider_replays":0,"original_artifact_requests":0}
write_json(ROOT/"RESTORE_RESULT.json",result)
write_json(OUT/"RESTORE_RESULT.json",result)
print(json.dumps({k:v for k,v in result.items() if k!="records"}),flush=True)
