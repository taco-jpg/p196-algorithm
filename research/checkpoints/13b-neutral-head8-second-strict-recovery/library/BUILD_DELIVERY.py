import json,pathlib,hashlib,zipfile
root=pathlib.Path("/tmp/p196_publication_head8_accepted")
plan=json.loads((root/"DELIVERY_PLAN.json").read_text())
H=lambda b:hashlib.sha256(b).hexdigest()
def filehash(p):
 h=hashlib.sha256()
 with p.open("rb") as f:
  for b in iter(lambda:f.read(1048576),b""):h.update(b)
 return h.hexdigest()
expected=json.loads((root/"MEMBER_SHA256.json").read_text())
assert len(expected)==plan["accepted_members"]==149
output=root/"delivery"/plan["file_name"];output.parent.mkdir(exist_ok=True)
index={}
with zipfile.ZipFile(output,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
 def add(p,name,expected_hash=None):
  assert name not in index and not pathlib.PurePosixPath(name).is_absolute() and ".." not in pathlib.PurePosixPath(name).parts
  h=filehash(p)
  if expected_hash is not None:assert h==expected_hash,name
  index[name]={"sha256":h,"bytes":p.stat().st_size}
  z.write(p,name)
 for key,prefix in [("original_zip","original/"),("failed_original_zip","history/Hosted01/")]:
  v=plan[key];p=pathlib.Path(v["path"]);assert p.stat().st_size==v["bytes"]
  add(p,prefix+p.name,v["sha256"])
 for name,v in expected.items():
  p=root/"extracted"/name;assert p.stat().st_size==v["bytes"]
  add(p,"accepted_original/"+name,v["sha256"])
 for name,h in plan["text_files"].items():add(root/"delivery_text"/name,name,h)
 for name in ["README.md","DELIVERY_PLAN.json","BUILD_DELIVERY.py"]:add(root/name,name)
 raw=(json.dumps(index,indent=2,ensure_ascii=False)+"\n").encode()
 z.writestr("PACKAGE_MEMBER_SHA256.json",raw)
with zipfile.ZipFile(output) as z:
 assert z.testzip() is None
 names=z.namelist();assert len(names)==len(set(names))==len(index)+1
 for name,v in index.items():
  b=z.read(name);assert len(b)==v["bytes"] and H(b)==v["sha256"],name
 assert json.loads(z.read("PACKAGE_MEMBER_SHA256.json"))==index
receipt={"schema":"p196-head8-second-strict-package-preparation-v1","status":"PASS","path":str(output),"file_name":output.name,"bytes":output.stat().st_size,"sha256":filehash(output),"members":len(index)+1,"all_package_members_read_back":True,"original_accepted_zip_unchanged":plan["original_zip"],"original_failed_zip_unchanged":plan["failed_original_zip"],"extracted_accepted_members":149,"proof_sha256":plan["proof_sha256"],"publication_id":plan["publication_id"],"compiler_or_query_or_original_intake_repeated":False,"scope":"Delivery-copy and new-package integrity checks only."}
(root/"BUILD_PREPARATION.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt))
