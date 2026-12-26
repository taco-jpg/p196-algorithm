import hashlib,json,re,subprocess,time
from pathlib import Path
B=Path("/workspace/scratch/efe76f9f3d86/original12_preparation");O=B/"v76_custody_inputs";O.mkdir(parents=True,exist_ok=True)
S=json.loads((B/"V76_CUSTODY_INPUT_PINS.json").read_text())
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
results=[]
for p in S["pins"]:
 assert re.fullmatch("[a-z0-9_]+",p["label"]) and re.fullmatch("[0-9a-f]{40}",p["git_blob"])
 dest=O/(p["label"]+".json");t=time.time()
 if dest.exists():b=dest.read_bytes();origin="EXISTING_OWNED_STAGING_FILE"
 else:
  r=subprocess.run(["git","-C",str(B/"repository"),"cat-file","blob",p["git_blob"]],capture_output=True)
  if r.returncode:raise RuntimeError({"label":p["label"],"returncode":r.returncode,"stderr":r.stderr.decode(errors="replace")})
  b=r.stdout;origin="EXACT_RETAINED_GIT_BLOB"
 a=pin(b);assert all(a[k]==p[k] for k in a),(p["label"],a,p)
 d=json.loads(b)
 if not dest.exists():
  with dest.open("xb") as f:f.write(b)
  assert dest.read_bytes()==b;dest.chmod(0o444)
 row={"label":p["label"],**a,"path":str(dest),"source":origin,"start_unix":t,"end_unix":time.time(),"full_literal_readback":True}
 with (O/"ACTUAL_GIT_STAGING_JOURNAL.jsonl").open("a") as f:f.write(json.dumps(row,sort_keys=True)+"\n")
 results.append(row)
 print(json.dumps({"label":p["label"],"bytes":len(b),"keys":list(d) if isinstance(d,dict) else None,"arrays":{k:{"count":len(v),"first_keys":list(v[0]) if v and isinstance(v[0],dict) else None} for k,v in d.items() if isinstance(v,list)} if isinstance(d,dict) else None}),flush=True)
receipt={"schema":"manager320-v76-exact-retained-input-staging-v1","source_manifest":pin((B/"V76_CUSTODY_INPUT_PINS.json").read_bytes()),"records":results,"provider_original_acquisitions":0,"reviewer_or_restorer_invocations":0,"native_calls":0,"transport_qualification":"git cat-file may fetch exact retained promisor blobs and populate object cache; no ref/index/worktree mutation command"}
(O/"ACTUAL_TOP_LEVEL_STAGING_RECEIPT.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
