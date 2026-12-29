#!/usr/bin/env python3
"""Restore only pinned existing bytes into an isolated new cache. No proof invocation."""
import base64,gzip,hashlib,json,os,pathlib,re,zipfile,zlib
ROOT=pathlib.Path(__file__).resolve().parent
SUPPLIER=pathlib.Path("/workspace/library-files/p196-root120-runtime-provider-recovery-5c8c105226cc")
RUNTIME=pathlib.Path("/workspace/shared/p196-d13-recovery641/runtime")
EXPECTED=json.loads((ROOT/"EXPECTED.json").read_text())
INVENTORY=json.loads((SUPPLIER/"provider_custody_inventory.json").read_text())
DEST=ROOT/"accepted-by-git"
DEST.mkdir(exist_ok=False)
records=[]
def digest(data):
 return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":hashlib.sha1(("blob "+str(len(data))+"\0").encode()+data).hexdigest()}
def check(data,pin):
 actual=digest(data)
 assert all(actual[k]==pin[k] for k in ("bytes","sha256","git_blob") if k in pin),(actual,pin)
 return actual
def physical(pin):
 data=(SUPPLIER/"blobs"/pin["git_blob"]).read_bytes()
 check(data,pin)
 return data
def b64(data):
 return base64.b64decode(b"".join(data.split()),validate=True)
def decode(t):
 if t["kind"]=="git_utf8_blob": return physical(t["physical"])
 assert t["kind"]=="historical_encoded_object",t["kind"]
 chunks=[physical(p) for p in t["physical"]]
 if t["codec"]=="json-zlib-base64-file":
  assert len(chunks)==1
  row=json.loads(chunks[0])["files"][t["member"]]
  assert row["encoding"]=="zlib+base64"
  if t.get("encoded_sha256"): assert hashlib.sha256(row["data"].encode()).hexdigest()==t["encoded_sha256"]
  data=zlib.decompress(b64(row["data"].encode()))
  assert len(data)==row["bytes"] and hashlib.sha256(data).hexdigest()==row["sha256"]
  return data
 assert t["codec"] in ["concat-base64-gzip","base64-gzip"],t["codec"]
 compressed=b64(b"".join(chunks))
 if t.get("compressed"):check(compressed,t["compressed"])
 return gzip.decompress(compressed)
archive=SUPPLIER/"p196-root120-providers-original-17973092001.zip"
archive_spec=INVENTORY["archives"]["original334_actions"]
h=hashlib.sha256()
with archive.open("rb") as f:
 for chunk in iter(lambda:f.read(1048576),b""):h.update(chunk)
assert archive.stat().st_size==archive_spec["bytes"] and h.hexdigest()==archive_spec["sha256"]
with zipfile.ZipFile(archive) as z:
 names=z.namelist()
 for row in EXPECTED["providers"]:
  module=row["module"]
  assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",module)
  supplied=INVENTORY["providers"][module]
  assert supplied["imports"]==row["imports"]
  for role in ["source","object"]:
   pin=row[role]
   assert all(supplied["raw_"+role][k]==pin[k] for k in ["bytes","sha256","git_blob"])
   transport=supplied[role+"_transport"]
   if transport["kind"]=="actions_artifact_member":
    assert transport["archive"]=="original334_actions"
    member=transport["member"]
    assert names.count(member)==1
    info=z.getinfo(member)
    assert info.file_size==pin["bytes"]
    data=z.read(info)
   else:data=decode(transport)
   actual=check(data,pin)
   target=DEST/pin["git_blob"]
   if target.exists():assert target.read_bytes()==data
   else:
    target.write_bytes(data);target.chmod(0o444)
   records.append({"module":module,"role":role,"path":str(target),**actual,"transport":transport})
   (ROOT/"RESTORE_PROGRESS.json").write_text(json.dumps({"restored_roles":len(records),"native_calls":0})+"\n")
manifest_data=(ROOT/"runtime_manifest.json").read_bytes()
assert len(manifest_data)==998707 and hashlib.sha256(manifest_data).hexdigest()=="0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283"
manifest=json.loads(manifest_data)
runtime_rows=[]
sysroot=RUNTIME/"lean4"
for row in manifest["files"]:
 if row["type"]!="file":continue
 rel=row["path"]
 if not (rel.endswith(".olean") or ".so" in rel or rel=="bin/lean"):continue
 path=sysroot/rel
 actual=digest(path.read_bytes())
 assert actual["bytes"]==row["bytes"] and actual["sha256"]==row["sha256"],rel
 runtime_rows.append({"path":rel,**actual})
assert len(runtime_rows)==1491
for rel,sha in manifest["pinned_executables"].items():
 assert hashlib.sha256((sysroot/rel).read_bytes()).hexdigest()==sha,rel
checker=RUNTIME/"checker/.lake/build/bin/lean4checker"
checker_pin=digest(checker.read_bytes())
assert checker_pin["bytes"]==154840392 and checker_pin["sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
result={"schema":"p196-root95-local-exact106-restoration-v1","status":"ALL_EXPECTED_BYTES_RESTORED","provider_count":len(EXPECTED["providers"]),"roles":len(records),"records":records,"runtime_manifest":digest(manifest_data),"runtime_files":runtime_rows,"compiler":digest((sysroot/"bin/lean").read_bytes()),"checker":checker_pin,"archive":{"path":str(archive),"bytes":archive_spec["bytes"],"sha256":h.hexdigest()},"supplier_inventory":digest((SUPPLIER/"provider_custody_inventory.json").read_bytes()),"native_calls":0,"accepted_provider_compilations":0,"accepted_provider_replays":0,"other_caches_modified":False}
(ROOT/"RESTORE_RESULT.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({k:result[k] for k in ["status","provider_count","roles","native_calls","other_caches_modified"]}))
