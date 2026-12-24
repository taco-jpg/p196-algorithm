#!/usr/bin/env python3
"""Recover the exact already-snapshotted future5 files; never rebuild proofs."""
from pathlib import Path
import hashlib,json,zipfile
ROOT=Path("/workspace/scratch/ee28969dc423");OUT=ROOT/"evidence/future5_control_review";BASE=Path("/tmp/p196-r24-future5-controls")
def sha(b):return hashlib.sha256(b).hexdigest()
def exact(p,b):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.is_file() and not p.is_symlink() and p.read_bytes()==b,str(p)
 else:
  with p.open("xb") as f:f.write(b)
hist=json.loads((OUT/"original_controls_manifest.json").read_text());archive=Path(hist["archive"]["path"])
assert sha(archive.read_bytes())==hist["archive"]["sha256"]=="040a91b77a769c3921a7715cfa86b7c2d2d5f41be5dc2074ee0bd74e25a52a80"
with zipfile.ZipFile(archive) as z:
 assert set(z.namelist())=={x["path"] for x in hist["files"]}
 for x in hist["files"]:
  p=Path(x["path"]);assert not p.is_absolute() and ".." not in p.parts
  b=z.read(x["path"]);assert len(b)==x["bytes"] and sha(b)==x["sha256"]
  exact(BASE/p,b)
spec=json.loads((BASE/"consumer_spec.json").read_text())
loc=json.loads(Path(spec["accepted_old_byte_locators"]["path"]).read_text())
archives={};material={}
for row in loc["required_overlay_files"]:
 key=row["verification_archive_key"]
 if key not in archives:
  p=Path(loc["local_archives_indexed"][key]["path"])
  assert p.stat().st_size==loc["local_archives_indexed"][key]["bytes"]
  archives[key]=zipfile.ZipFile(p)
 b=archives[key].read(row["locator"]["archive_member_chain"][0])
 assert len(b)==row["expected_bytes"] and sha(b)==row["expected_sha256"]
 material[(row["module"],row["role"])]=b
for z in archives.values():z.close()
module=spec["pending_certificate"]["module"]
for role in ["source","object"]:
 pin=spec["actual_certificate_acceptance"][role];b=Path(pin["path"]).read_bytes()
 assert len(b)==pin["bytes"] and sha(b)==pin["sha256"]
 material[(module,role)]=b
assert len(material)==226
rows=[]
for key in ["physical","forced"]:
 inputs=json.loads((BASE/key/"input_manifest.json").read_text())
 for item in inputs["imports"]:
  for role in ["source","object"]:
   b=material[(item["module"],role)];assert sha(b)==item[role+"_sha256"];exact(item[role],b)
   rows.append({"path":item[role],"bytes":len(b),"sha256":sha(b)})
 source=Path(inputs["target"]["source"]).read_bytes();assert sha(source)==inputs["target"]["source_sha256"]
 exact(inputs["target"]["compile_source"],source)
 rows.append({"path":inputs["target"]["compile_source"],"bytes":len(source),"sha256":sha(source)})
 need_object=Path(inputs["target"]["object"]);assert not need_object.exists()
result={"status":"EXACT_ORIGINAL_CONTROL_TREE_RECOVERED_NO_NATIVE","original_control_archive":hist["archive"],"nonoverlay_files":len(hist["files"]),"overlay_files":len(rows),"accepted_pairs_per_overlay":113,"new_target_objects":0,"restored_files":rows,"native_processes_launched":0,"old_proofs_rebuilt":0,"old_proofs_replayed":0}
exact(OUT/"control_tree_recovery.json",(json.dumps(result,indent=2,sort_keys=True)+"\n").encode())
print(json.dumps({"status":result["status"],"nonoverlay_files":len(hist["files"]),"overlay_files":len(rows),"native_processes":0}))
