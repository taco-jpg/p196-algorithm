import sys,json,hashlib,pathlib,tarfile,os
inp=json.loads(pathlib.Path(sys.argv[1]).read_text())
root=pathlib.Path(inp["archive"]["path"]).parent
def pin(raw):
 return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
archive=pathlib.Path(inp["archive"]["path"]).read_bytes()
ap=pin(archive)
for k in ("bytes","sha256","git_blob"): assert ap[k]==inp["archive"][k],(k,ap[k])
report={"schema":"p196-prefix-historical-terminal-recovery-v1","archive":inp["archive"],"operator":387,"native_executions":0,"provider_executions":0,"members":[]}
with tarfile.open(inp["archive"]["path"],"r:gz") as tf:
 names=[m.name for m in tf.getmembers()]
 for name,expected in inp["selected_members"].items():
  assert names.count(name)==1,name
  m=tf.getmember(name); assert m.isfile(),name
  raw=tf.extractfile(m).read()
  p=pin(raw)
  assert p["bytes"]==expected["bytes"] and p["sha256"]==expected["sha256"],name
  dest=root/"recovered"/name
  assert not pathlib.PurePosixPath(name).is_absolute() and ".." not in pathlib.PurePosixPath(name).parts,name
  dest.parent.mkdir(parents=True,exist_ok=True)
  with dest.open("xb") as f: f.write(raw);f.flush();os.fsync(f.fileno())
  os.chmod(dest,0o444)
  rec={"archive_member":name,"local_path":str(dest),"pin":p,"genuine_archive_read":True,"full_member_readback":True}
  if name.endswith(".olean") or name.endswith(".ilean"):
   rec["binary"]=True
  else:
   rec["raw"]=raw.decode("utf-8")
  if name.endswith("/PrefixObstruction.lean"): assert p["git_blob"]==inp["expected_source_git"]
  if name.endswith("/PrefixObstruction.olean"): assert p["git_blob"]==inp["expected_object_git"]
  if name=="dependency-acceptance.json": assert json.loads(raw)["prefix_key"]==inp["expected_accepted_key"]
  report["members"].append(rec)
output=root/"RECOVERED_MEMBERS.json"
with output.open("x") as f:json.dump(report,f,ensure_ascii=False,sort_keys=True,indent=2);f.write("\n");f.flush();os.fsync(f.fileno())
print(json.dumps(report,ensure_ascii=False,sort_keys=True))
