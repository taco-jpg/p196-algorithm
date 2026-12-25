#!/usr/bin/env python3
"""Install only the reviewed new source and freeze its first strict compile packet."""
from pathlib import Path
import ast, hashlib, json, os, re
R=Path("/workspace/scratch/41adaf5a294f")
W=R/"inactive_tail_concrete_witness"
B=R/"anchored_successor_normalization/native/lean"
M="P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailProfileWitness"
S="2394a06ca6568fdf7722b3d50f4015a9b66d30c010cce0f4bec75fb8b8e42d31"
OLD="a19e3b92148a794d0f33b30fb7b584235326a82a471b35a167b29ecd1c670c42"
OI="9d93ff25361e50373fb89a099f891f034dcc4fd1c3b8b78637d8fa179ba57a53"
REV="7af29876dd526d2172642c0bee790897f32ea80609e3e949ccbcb4d9a8484e9e"
RESTORER="3729d3856ecba2ed3ff22a14be06e9e65217212d3161298adaf0287cf34a8282"
def need(v,m):
 if not v:raise RuntimeError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def raw(p):
 need(p.is_file() and not p.is_symlink(),"regular input: "+str(p));return p.read_bytes()
def check(p,h):
 b=raw(p);need(sha(b)==h,"input identity: "+str(p));return b
def enc(d):return (json.dumps(d,indent=2,sort_keys=True)+"\n").encode()
def put(p,b):
 need(not p.exists(),"immutable output exists: "+str(p));p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("xb") as f:f.write(b);f.flush();os.fsync(f.fileno())
def main():
 H=W/"harness"
 need(not H.exists(),"reuse the completed compile packet")
 rr=raw(W/"import_recovery/accepted_imports_restoration.json");r=json.loads(rr)
 need(r["status"]=="PASS_EXACT_SOURCE_OBJECT_RESTORATION" and r["module_count"]==9 and r["complete_dependency_count"]==76 and r["complete_closure_count"]==77,"actual nine-import restoration")
 need(r["restorer_sha256"]==RESTORER and r["prior_protected_inputs_unchanged"] and r["prior_protected_inputs_before"]==r["prior_protected_inputs_after"],"preserved old input boundary")
 for k in ["source_compilations","official_replays","finite_table_rechecks","solver_queries","ledger_writes"]:need(r[k]==0,k)
 parent=check(R/"inactive_tail_canonicalization/native_witness/harness/compile_new_module.py",OLD)
 oldinputs=check(R/"inactive_tail_canonicalization/native_witness/harness/execution_inputs.json",OI)
 source=check(W/"lean"/Path(*M.split(".")).with_suffix(".lean"),S)
 epraw=check(W/"source_packet/endpoint_plan.json","69fc740a0dd9feeb81b34a4c4f38f094009c043202668a82ac3867d87ec1d9de");ep=json.loads(epraw)
 need(ep["module"]==M and ep["endpoint_count"]==9,"one new source/nine endpoints")
 need([x.strip() for x in source.decode().splitlines() if x.startswith("#print axioms ")]==["#print axioms "+x.rsplit(".",1)[1] for x in ep["endpoints"]],"ordered source audit declarations")
 target=B.joinpath(*M.split(".")).with_suffix(".lean")
 need(not target.with_suffix(".olean").exists(),"reuse any genuine successful object instead")
 if target.exists():need(raw(target)==source,"owned target source differs")
 else:put(target,source)
 pins=dict(r["prior_protected_inputs_after"])
 def add(p,h):
  k=str(p);need(k not in pins or pins[k]==h,"do not replace protected expectation: "+k);pins[k]=h
 for row in json.loads(oldinputs)["protected_files"]:add(Path(row["path"]),row["sha256"])
 expected=r["accepted_dependency_identities"];need(len(expected)==76,"accepted import matrix")
 inv=json.loads(check(W/"import_recovery/prospective_inventory.json","1fc93f4def5eaa118276cd97cf13fd5cb7ebf909c9366b23fbfc89350d6ce883"))
 mods=[];seen=set()
 for oldrow in inv["ordered_modules"]:
  m=oldrow["module"]
  if m==M:continue
  p=B.joinpath(*m.split(".")).with_suffix(".lean");o=p.with_suffix(".olean");sb,ob=raw(p),raw(o)
  need({"source":sha(sb),"object":sha(ob)}==expected[m],"exact accepted pair: "+m)
  ims=[]
  for line in sb.decode().splitlines():
   match=re.fullmatch(r"\s*import\s+([A-Za-z0-9_. ]+)\s*",line)
   if match:ims.extend(match.group(1).split())
  need(ims==oldrow["imports"] and all(not i.startswith("P196.") or i in seen for i in ims),"topological exact import list")
  seen.add(m);add(p,sha(sb));add(o,sha(ob))
  mods.append({"module":m,"imports":ims,"source_path":str(p),"source_sha256":sha(sb),"source_bytes":len(sb),"object_path":str(o),"object_sha256":sha(ob),"object_bytes":len(ob),"provenance":("accepted_incoming_profile_9_62" if m.rsplit(".",1)[1].startswith("IncomingProfile") else "accepted_factoring_5_35") if m in r["modules"] else "accepted_native_witness_67_closure"})
 need(len(mods)==76 and seen==set(expected),"full accepted import closure")
 for p,h in pins.items():need(sha(raw(Path(p)))==h,"protected input changed: "+p)
 evidence={
 "semantic_source_review.json":check(R/"post_v13_defect_delta/inactive_tail_profile_source_review.json",REV),
 "original_endpoint_plan.json":epraw,
 "accepted_native_witness_verification.json":check(R/"inactive_tail_canonicalization/native_witness/verification.json","177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38"),
 "accepted_profile_pin.json":check(W/"source_packet/accepted_api/incoming_profile_pin.json","2d29824216af8a8b13b9bee7176493d33464cc6fea4a21478ca913f66d513c78"),
 "accepted_imports_restoration.json":rr}
 for n,b in evidence.items():put(H/"evidence"/n,b);add(H/"evidence"/n,sha(b))
 add(target,S)
 inventory={"schema":"p196-profile-witness-frozen-import-inventory-v1","status":"EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS","new_module":M,"new_source_sha256":S,"dependency_count":76,"complete_closure_count":77,"modules":mods,"source_packet_commit":"66b19ba265c55e52a4e86a68796a3f1f2cc9d132","semantic_source_review_sha256":REV,"restoration_sha256":sha(rr),"old_compiles":0,"old_replays":0}
 ib=enc(inventory);put(H/"import_inventory.json",ib);add(H/"import_inventory.json",sha(ib))
 inputs={"schema":"p196-profile-witness-first-compile-inputs-v1","status":"FROZEN_ACCEPTED_IMPORTS_ONLY","module":M,"source_sha256":S,"dependency_count":76,"complete_closure_count":77,"semantic_source_review_sha256":REV,"restoration_sha256":sha(rr),"import_inventory_sha256":sha(ib),"protected_files":[{"path":p,"sha256":h} for p,h in sorted(pins.items())],"old_import_compiles":0,"old_import_replays":0,"new_target_compile_executed":False}
 eb=enc(inputs);put(H/"execution_inputs.json",eb)
 text=parent.decode();edits=[]
 changes=[
 ('STAGING = ROOT / "inactive_tail_canonicalization/native_witness/compile_staging"','STAGING = pathlib.Path("/tmp/p196_profile_witness_compile_staging")'),
 ('extra_path=ROOT/"inactive_tail_canonicalization/native_witness/harness/execution_inputs.json"','extra_path=ROOT/"inactive_tail_concrete_witness/harness/execution_inputs.json"'),
 (OI,sha(eb)),
 ('extra["dependency_count"]!=66 or extra["complete_closure_count"]!=67','extra["dependency_count"]!=76 or extra["complete_closure_count"]!=77'),
 ('if args.module not in {"P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailNativeWitness"}:','if args.module not in {"'+M+'"}:'),
 ('history=ROOT/"inactive_tail_canonicalization/native_witness"/"compile_history"/args.group','history=ROOT/"inactive_tail_concrete_witness"/"compile_history"/args.group')]
 for before,after in changes:
  need(text.count(before)==1,"exact harness replacement");i=text.index(before);edits.append({"offset":i,"before":before,"after":after});text=text[:i]+after+text[i+len(before):]
 back=text
 for e in reversed(edits):
  i=e["offset"];need(back[i:i+len(e["after"])]==e["after"],"inverse boundary");back=back[:i]+e["before"]+back[i+len(e["after"]):]
 need(back.encode()==parent,"byte-exact accepted harness inverse");ast.parse(text)
 put(H/"history/compile_new_module.native_witness.py.txt",parent)
 put(H/"history/execution_inputs.native_witness.json",oldinputs)
 put(H/"compile_new_module.py",text.encode())
 deriv={"schema":"p196-profile-witness-strict-harness-derivation-v1","status":"SOURCE_ONLY_PENDING_ROOT_EXECUTION_REVIEW","parent_sha256":OLD,"source_sha256":sha(text.encode()),"execution_inputs_sha256":sha(eb),"edits":edits,"inverse_byte_exact":True,"memory_limit_bytes":8589934592,"per_file_limit_seconds":1200,"strict_flags_unchanged":True,"successful_compile_reuse_refusal_unchanged":True,"old_import_protection_retained":True,"sole_target":M,"new_modules":1,"new_endpoints":9,"harness_calls":0,"old_compiles":0,"old_replays":0}
 put(H/"source_derivation.json",enc(deriv))
 plan={**ep,"schema":"p196-profile-witness-first-strict-compile-plan-v1","status":"SOURCE_ONLY_READY_FOR_ROOT_FIRST_COMPILE_REVIEW","first_gate":"PENDING_ROOT_EXECUTION_REVIEW","source_packet_commit":"66b19ba265c55e52a4e86a68796a3f1f2cc9d132","installed_source":str(target),"semantic_source_review_sha256":REV,"compile_harness_sha256":sha(text.encode()),"execution_inputs_sha256":sha(eb),"import_inventory_sha256":sha(ib),"accepted_dependency_count":76,"complete_closure_count":77,"new_target_object_available":False,"actual_compile_receipt_available":False}
 pb=enc(plan);put(H/"endpoint_plan.json",pb)
 summary={"status":"FROZEN_SOURCE_ONLY_NEW_TARGET_NOT_COMPILED","module":M,"source_sha256":S,"harness_sha256":sha(text.encode()),"inputs_sha256":sha(eb),"inventory_sha256":sha(ib),"endpoint_plan_sha256":sha(pb),"protected_files":len(pins),"accepted_imports":76,"complete_closure":77,"endpoints":9,"source_installation_only":True,"compiler_calls":0,"checker_calls":0,"finite_table_rechecks":0}
 put(H/"freeze_receipt.json",enc(summary));print(json.dumps(summary,sort_keys=True))
if __name__=="__main__":main()
