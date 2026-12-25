from pathlib import Path
import os,stat,json,hashlib,zipfile
N=Path("/workspace/library-files/.scratch-e8e69f9d0f3e-native/tooling")
OUT=N/"d4_guards_and_manifest_publication_v1"
assert not (OUT/"guard_results_and_followon_sources.zip").exists()
sha=lambda b:hashlib.sha256(b).hexdigest()
def js(path,value):
 with path.open("xb") as f:f.write((json.dumps(value,indent=2,sort_keys=True)+"\n").encode())
for r in json.loads((OUT/"history/SNAPSHOT_BINDINGS.json").read_text())["records"]:
 p=OUT/"history"/r["filename"];b=p.read_bytes()
 if sha(b)!=r["sha256"]:
  assert b.endswith(b"\n") and sha(b[:-1])==r["sha256"]
  p.write_bytes(b[:-1])
 assert sha(p.read_bytes())==r["sha256"]
dirs=["d4_fanin_manifest_source_v1","d4_fanin_manifest_review_v1","native_d4_storage_fixture_design_v1","native_d4_guard_tests_v1","native_d4_guard_tests_review_v1","native_d4_guard_tests_execution_v1","native_after_fanin_packer_source_v1","native_after_fanin_packer_review_v1","issue481_page22_23_bridge_review_v1","d3_calibration_d4_cohort_planning_v1"]
payload={};inventory=[]
def collect(root,arc):
 for ent in sorted(os.scandir(root),key=lambda x:x.name):
  p=Path(ent.path);s=p.lstat();rel=arc+"/"+ent.name
  r={"path":rel,"mode":stat.S_IMODE(s.st_mode),"device":s.st_dev,"inode":s.st_ino,"nlink":s.st_nlink}
  if stat.S_ISDIR(s.st_mode):r["kind"]="directory";inventory.append(r);collect(p,rel)
  elif stat.S_ISREG(s.st_mode):
   b=p.read_bytes();r.update(kind="regular",bytes=len(b),sha256=sha(b));inventory.append(r)
   assert rel not in payload;payload[rel]=b
  elif stat.S_ISLNK(s.st_mode) or stat.S_ISFIFO(s.st_mode):
   assert "/native_d4_guard_tests_v1/actual/" in rel
   r["kind"]="symlink" if stat.S_ISLNK(s.st_mode) else "fifo"
   if r["kind"]=="symlink":r["link_target"]=os.readlink(p)
   r["archive_representation"]="Metadata only; original special fixture retained locally and never followed or opened"
   inventory.append(r)
  else:raise RuntimeError("Unsupported path "+rel)
for d in dirs:collect(N/d,"packets/"+d)
collect(OUT/"history","history")
for name in ["run_reviewed_d4_guards_once_v1.py","prepare_after_fanin_packer_source_v1.py"]:
 p=N/name;b=p.read_bytes();payload["root_preparation/"+name]=b
packet_checks=[]
for d in ["d4_fanin_manifest_source_v1","native_after_fanin_packer_source_v1","native_d4_guard_tests_v1"]:
 j=json.loads((N/d/"SOURCE_PACKET.json").read_text())
 entries=j.get("members")
 if entries is None:entries={r["path"]:r for r in j["files"]}
 for name,r in entries.items():
  b=payload["packets/"+d+"/"+name];assert sha(b)==r["sha256"] and len(b)==r["bytes"]
 packet_checks.append({"packet":d,"declared_members_matched":len(entries)})
resultpath="packets/native_d4_guard_tests_v1/actual/run-1798168416410758460-5-74d3344cfc4f41e393d0291530f800a2/RESULT.json"
result=json.loads(payload[resultpath])
assert sha(payload[resultpath])=="dc50f1c5611525c1961af5102ed8e922538e8bf4af92a3d7394adbe95d51b2a0"
assert len(result["cases"])==10 and sum(len(x["rejections"]) for x in result["cases"])==47
assert all(x["status"]=="PASSED_LOW_LEVEL_GUARD" for x in result["cases"]) and not result["protected_inode_violations"]
assert result["status"]=="LOW_LEVEL_GUARDS_PASSED_NOT_AN_INTAKE_VALIDATION"
custody={"schema":"e8-d4-guard-results-and-followon-source-custody-v1","status":"ORIGINAL_CONTROL_SOURCES_AND_SINGLE_LOW_LEVEL_RUN_PRESERVED_NO_NEW_LEAN_ACCEPTANCE","packet_checks":packet_checks,"source_directories":dirs,"inventory":inventory,"regular_files":{k:{"bytes":len(v),"sha256":sha(v)} for k,v in sorted(payload.items())},"special_fixture_policy":"Record type/target metadata only; never dereference links, read FIFO data, mutate or remove originals.","acceptance_boundary":"Guard tests are not a full intake or Lean proof validation; all reviewed producers and packer remain uninvoked."}
js(OUT/"COMPLETE_SOURCE_AND_RESULT_CUSTODY.json",custody)
payload["COMPLETE_SOURCE_AND_RESULT_CUSTODY.json"]=(OUT/"COMPLETE_SOURCE_AND_RESULT_CUSTODY.json").read_bytes()
archive=OUT/"guard_results_and_followon_sources.zip"
with zipfile.ZipFile(archive,"x",compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
 for name,b in sorted(payload.items()):
  info=zipfile.ZipInfo(name);info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=(stat.S_IFREG|0o644)<<16;z.writestr(info,b)
with zipfile.ZipFile(archive) as z:
 assert len(z.infolist())==len(payload) and set(z.namelist())==set(payload) and z.testzip() is None
 for name,b in payload.items():assert z.read(name)==b
b=archive.read_bytes()
r={"schema":"e8-d4-guard-publication-local-archive-readback-v1","status":"ALL_REGULAR_MEMBERS_EXACT_AND_CRC_PASSED","archive":{"filename":archive.name,"bytes":len(b),"sha256":sha(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"members":len(payload),"expanded_regular_bytes":sum(map(len,payload.values()))},"special_fixture_records":sum(x["kind"] in ["symlink","fifo"] for x in inventory),"packet_checks":packet_checks,"original_harness_invocations":1,"new_proofs":0,"new_accepted_pairs":0}
js(OUT/"LOCAL_ARCHIVE_READBACK.json",r)
print(json.dumps(r,indent=2))
