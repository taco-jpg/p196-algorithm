from pathlib import Path
import json,hashlib
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");O=R/"native636"
def raw(d):return (json.dumps(d,indent=2)+"\n").encode()
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
 assert p.read_bytes()==b,str(p)
 return pin(b)
def files(root):
 a=[]
 for p in sorted(root.rglob("*")):
  assert not p.is_symlink(),str(p)
  if p.is_file():a.append(p)
 return a
sections={};section_pins={}
for section in ["controls","provider","preparation"]:
 root=O/section;rows=[]
 for p in files(root):
  if p.name=="SECTION_MANIFEST.json" and p.parent==root:continue
  b=p.read_bytes();b.decode("utf-8");rows.append({"path":p.relative_to(root).as_posix(),**pin(b)})
 obj={"schema":"p196-native636-section-manifest/v1","section":section,"status":"SEALED_COMPLETE_TEXT_INPUTS_NO_EXECUTION","files":rows,"file_count":len(rows),"bytes":sum(x["bytes"] for x in rows),"self_excluded":True}
 section_pins[section]=put(root/"SECTION_MANIFEST.json",raw(obj))
 sections[section]={p.relative_to(root).as_posix():p.read_text() for p in files(root)}
rows=[]
for section,content in sections.items():
 for path,text in content.items():rows.append({"section":section,"path":path,**pin(text.encode())})
destinations={
 "provider":"research/checkpoints/ffba-left-tail-verified52/original635-selected317-byte-provider-20261223",
 "controls":"research/checkpoints/ffba-left-tail-verified52/native636-five-exclusion-runtime-controls-20261223"}
candidate=[]
for x in rows:
 if x["section"] in destinations:
  candidate.append({"path":destinations[x["section"]]+"/"+x["path"],"section":x["section"],"relative":x["path"],"bytes":x["bytes"],"sha256":x["sha256"],"git_blob":x["git_blob"]})
workflow=sections["controls"]["workflow.template.yml.txt"].encode()
validation=json.loads(sections["preparation"]["author_validation.json"])
binding={
 "schema":"p196-native636-complete-author-binding/v1","status":"SEALED_STATIC_AUTHOR_PACKET_NATIVE_PENDING",
 "base":{"commit":"9df3bf616add0d8539184959d627095923b93bb9","tree":"57a89605138472eed9e0bce7ab668d06495c1f43","accepted":652},
 "scope":{"targets":1,"new_bodies":9,"audits":8,"accepted_pairs":317,"source_bytes":12688,"proof_files":634,"proof_bytes":230679447,"selected_bodies":635,"selected_bytes":791096025,"inherited_workflows":68,"prospective_workflows":69},
 "candidate":{"branch":"ci/ffba-five-exclusion-repair636-20261223","workflow":".github/workflows/ffba-five-exclusion-native636.yml","created":False,"activated":False},
 "checkpoint_prefix":"research/checkpoints/ffba-left-tail-verified52/native636-prepared-20261223",
 "sparse_destinations":destinations,"files":rows,"file_count":len(rows),"total_bytes":sum(x["bytes"] for x in rows),
 "section_manifests":section_pins,
 "candidate_sparse_files":candidate,"candidate_sparse_file_count":len(candidate),
 "proposed_executable_workflow":{"path":".github/workflows/ffba-five-exclusion-native636.yml","source_section":"controls","source_path":"workflow.template.yml.txt",**pin(workflow),"materialized_by_author":False},
 "author_validation":{"checks":validation["check_count"],"status":validation["status"],**pin(sections["preparation"]["author_validation.json"].encode())},
 "author_report":pin(sections["preparation"]["AUTHOR_REVIEW.json"].encode()),
 "source_peer":{"checks":53,"path":"controls/adopted_peers/target_01_repair_tail53.json","full_map_path":"preparation/source_repair/COMPLETE_AUTHOR_MAP.json","current_source_status":"UNCOMPILED"},
 "full_predecessor_control_peer":{"checks":3701,"findings":24,"map_git":"388be3b36b477457acb3797c466ff45e326e9d8d","report_path":"controls/adopted_peers/native635_cap_full_review.json"},
 "current_control_peer":"PENDING",
 "actual_base_ancestry_scope":"Root's complete supplied current68 inventory and publication authentication are bound. No new author remote tree observation or future candidate authentication is claimed.",
 "history_retained":["preparation/history/provider_draft_a4155","preparation/history/data_validator_qualification","preparation/history/read_only_inventory_adapter.json","preparation/baseline_snapshot.json"],
 "execution":{"subject_import":0,"subject_call":0,"provider":0,"downloader":0,"preflight":0,"lean":0,"checker":0,"archive":0,"object":0,"original_endpoint":0,"ref":0},
 "all_file_texts_complete":True}
bb=raw(binding);bp=put(O/"AUTHOR_BINDING.json",bb)
mapping={"schema":"p196-native636-complete-author-map/v1","status":"SEALED_STATIC_AUTHOR_PACKET_NATIVE_PENDING","sections":sections,"binding_text":bb.decode(),"binding_identity":bp,"all_file_texts_complete":True}
mb=raw(mapping);mp=put(O/"COMPLETE_AUTHOR_MAP.json",mb)
readmap=json.loads((O/"COMPLETE_AUTHOR_MAP.json").read_text())
assert readmap["binding_text"].encode()==(O/"AUTHOR_BINDING.json").read_bytes()
readbacks=[]
for x in rows:
 p=O/x["section"]/x["path"];b=p.read_bytes()
 assert b.decode()==readmap["sections"][x["section"]][x["path"]]
 assert pin(b)=={k:x[k] for k in ["bytes","sha256","git_blob"]}
 readbacks.append({"section":x["section"],"path":x["path"],**pin(b),"full_exact":True})
sparse=[]
for x in candidate:
 b=sections[x["section"]][x["relative"]].encode();p=O/"sparse_snapshot"/x["path"];q=put(p,b)
 assert q=={k:x[k] for k in ["bytes","sha256","git_blob"]}
 sparse.append({"path":x["path"],**q,"full_exact":True})
rb={
 "schema":"p196-native636-full-local-text-readback/v1","status":"PASS",
 "complete_map":mp,"author_binding":bp,"section_file_count":len(readbacks),"section_bytes":sum(x["bytes"] for x in readbacks),"files":readbacks,
 "sparse_file_count":len(sparse),"sparse_bytes":sum(x["bytes"] for x in sparse),"sparse_files":sparse,
 "executable_workflow_created":False,"subject_execution":0,"original_access":0,"ref_actions":0}
rp=put(O/"LOCAL_READBACK.json",raw(rb))
final={"schema":"p196-native636-final-local-seal/v1","status":"PASS_STATIC_AUTHOR_ONLY","complete_map":mp,"author_binding":bp,"local_readback":rp,"section_files":len(rows),"sparse_files":len(candidate),"checks":4333,"base":"9df3bf616add0d8539184959d627095923b93bb9","scope":{"targets":1,"audits":8,"accepted_pairs":317},"new_native_actions":0}
fp=put(O/"FINAL_SEAL.json",raw(final))
print(json.dumps({"final_seal":fp,**final}))
