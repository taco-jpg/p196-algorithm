#!/usr/bin/env python3
"""Independent DATA-only control review; no candidate code, AST or helper is executed."""
import hashlib,json,re,zlib

CANDIDATE="0b3f70cd30611feebc0c46d4087a420eecefcc9c"
PACKET_TREE="1a9662f425d9cbc94791f195f835eb1d5cbc6ada"
BASELINE="2ba372005161b11fd639de27e7e833b940f2a10a"
BASELINE_TREE="1453e5a78aca5fce28650c8980709f407e6ecac0"
SOURCE_REVIEW="2292b81c3defb7364fef3c9dc20ee0ee6770f4bf"
SOURCE="fc1cffbc22dd89ac12d6555258fbcdabf0d01dcb"
ADMISSION="2ce58e951367a85a4e502c1ff9096873ae1da20c"
CUSTODY="35b11e69eb1705e7766b41d86c74a6b3e46dbe0c"
SCOPE={"accepted_inputs":49,"new_modules":3,"new_endpoints":3,"native_stages":9}
LIMITS={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
STATUS="PASS_EIGHT18_THIRTEENTH_REFLEXIVITY49_SOURCE_CONTROL_REVIEW_INACTIVE"
RUNTIME="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_RECORDS="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
PREFIX="P196.Actual196NongrowthAdjacency."
TWELFTH=PREFIX+"OuterElevenTenEightEighteenTwelfthZero"
MODULES=[PREFIX+n for n in ("OuterElevenTenEightEighteenThirteenthSupport","OuterElevenTenEightEighteenFourteenExclusion","OuterElevenTenEightEighteenFourteenthSupport")]
HELPERS={"runtime_helpers.py":"9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429","restore_imports.py":"0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802","consumer_runtime_hydrate.py":"801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867"}

def fingerprint(value):
 b=value.encode("utf8") if isinstance(value,str) else value
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"mode":"100644"}

def hash_entries(entries):
 entries=sorted(entries,key=lambda e:(e["path"]+("/" if e["type"]=="tree" else "")).encode())
 b=b"".join(("40000" if e["type"]=="tree" else e["mode"]).encode()+b" "+e["path"].encode()+b"\0"+bytes.fromhex(e["sha"]) for e in entries)
 return hashlib.sha1(b"tree "+str(len(b)).encode()+b"\0"+b).hexdigest()

def tree_hash(rows):
 nodes={"":[]}
 for r in rows:
  parts=r["path"].split("/");parent="/".join(parts[:-1])
  nodes.setdefault(parent,[]).append({"path":parts[-1],"mode":r["mode"],"type":"blob","sha":r["git_blob_sha1"]})
  for i in range(1,len(parts)):
   nodes.setdefault("/".join(parts[:i]),[])
 for path in sorted((p for p in nodes if p),key=lambda p:p.count("/"),reverse=True):
  parent,_,name=path.rpartition("/")
  nodes.setdefault(parent,[]).append({"path":name,"mode":"040000","type":"tree","sha":hash_entries(nodes[path])})
 return hash_entries(nodes[""])

def verify(data):
 F,rows,G=data["files"],data["rows"],data["git"]
 checks=[]
 def ck(n,v): checks.append({"check":n,"passed":bool(v)})
 def eq(n,a,b):ck(n,a==b)
 def j(n):return json.loads(F[n])
 def pincheck(n,body,row):eq(n,fingerprint(body),{k:row[k] for k in ("bytes","sha256","git_blob_sha1","mode")})
 def imp(s):return re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",s,re.M)
 def between(s,a,b):return s[s.index(a):s.index(b,s.index(a))]
 idx={r["path"]:r for r in rows};pins=j("gate_pins.json");req=j("CONTROL_REVIEW_REQUIREMENTS.json")
 ctl,wf=F["run_gate.py"],F["WORKFLOW.yml"];prior="prior/alias48_actual/"
 old=j(prior+"gate_pins.json");oldreview=j(prior+"INDEPENDENT_CONTROL_REVIEW.json")
 recipe=j("REFLEXIVITY_DATA_INPUT_RECIPE.json");targets=pins["targets"]
 eq("actual_candidate_identity",G["RAW_COMMIT"]["sha"],CANDIDATE)
 eq("actual_sole_genuine_source_parent",[p["sha"] for p in G["RAW_COMMIT"]["parents"]],[SOURCE_REVIEW])
 eq("actual_candidate_root",G["RAW_COMMIT"]["tree"]["sha"],"8657a8b90c357b92c54bbd976c114472b09ddb1c")
 eq("actual_3152_unique_rows",len(idx),3152);eq("actual_packet_reconstruction",tree_hash(rows),PACKET_TREE)
 rawidx={r["path"]:r for r in G["RAW_TREE"]["tree"] if r["type"]=="blob"}
 eq("actual_full_raw_domain",set(rawidx),set(idx))
 for name,r in sorted(idx.items()):
  eq("actual_raw_blob_mode_size:"+name,(r["git_blob_sha1"],r["mode"],r["bytes"]),(rawidx[name]["sha"],rawidx[name]["mode"],rawidx[name]["size"]))
  ck("safe_regular_identity:"+name,r["mode"]=="100644" and not name.startswith("/") and all(p not in ("",".","..") and p.upper()!="TRANSFER_PRIVATE.JSON" for p in name.split("/")) and bool(re.fullmatch("[0-9a-f]{64}",r["sha256"])))
  eq("operative_pin:"+name,r["sha256"],fingerprint(F[name])["sha256"] if name=="gate_pins.json" else pins["files"][name])
 eq("all_pins_domain",set(pins["files"]),set(idx)-{"gate_pins.json"})
 eq("exact_recipe_text_order",list(F),recipe["whole_text_paths"]);eq("exact_recipe_text_count",len(F),389)
 for name,text in F.items():pincheck("whole_current_text:"+name,text,idx[name])
 binary=data["binary"];component=j("TWELFTH_ACCEPTED_COMPONENT.json");binary_name=component["product_files"]["object"]
 pincheck("whole_original_twelfth_object",binary,idx[binary_name])
 eq("whole_original_twelfth_object_crc",format(zlib.crc32(binary)&0xffffffff,"08x"),"87cf2839")
 for document in ("RAW_TREE","BASELINE_TREE"):
  doc=G[document];groups={"":[]};wanted={"":doc["sha"]}
  ck("raw_tree_complete:"+document,doc["truncated"] is False)
  for e in doc["tree"]:
   parent,_,name=e["path"].rpartition("/");groups.setdefault(parent,[]).append({**e,"path":name})
   if e["type"]=="tree":wanted[e["path"]]=e["sha"];groups.setdefault(e["path"],[])
  for name,es in sorted(groups.items()):eq("actual_recursive_tree:"+document+":"+name,hash_entries(es),wanted[name])
 for k in ("ROOT_TREE","RESEARCH_TREE","CHECKPOINTS_TREE","PARENT_ROOT_TREE","PARENT_RESEARCH_TREE","PARENT_CHECKPOINTS_TREE"):
  eq("actual_path_spine_hash:"+k,hash_entries(G[k]["tree"]),G[k]["sha"])
 for oldkey,newkey,changed in (("PARENT_ROOT_TREE","ROOT_TREE","research"),("PARENT_RESEARCH_TREE","RESEARCH_TREE","checkpoints")):
  eq("outside_root_unchanged:"+newkey,[e for e in G[oldkey]["tree"] if e["path"]!=changed],[e for e in G[newkey]["tree"] if e["path"]!=changed])
 rootname="f86-eight18-thirteenth-reflexivity-native-20261225"
 oldcp=G["PARENT_CHECKPOINTS_TREE"]["tree"];newcp=G["CHECKPOINTS_TREE"]["tree"]
 eq("only_new_checkpoint",oldcp,[e for e in newcp if e["path"]!=rootname])
 eq("actual_new_checkpoint_tree",[e["sha"] for e in newcp if e["path"]==rootname],[PACKET_TREE])
 eq("disabled_and_pending",(pins["enabled"],j("INDEPENDENT_CONTROL_REVIEW.json")["status"]),(False,"PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW"))
 eq("exact_scope",pins["new_scope"],SCOPE);eq("exact_limits",pins["limits"],LIMITS)
 eq("strict_toolchain",pins["toolchain"],"leanprover/lean4:v4.19.0")
 eq("runtime_unchanged",pins["runtime"],old["runtime"]);eq("inventory_authenticated_pin",pins["files"]["runtime_manifest.json"],RUNTIME)
 eq("review_descriptor",pins["control_review"],{"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"]})
 eq("closure_descriptor",pins["closure"],{"file":"accepted_imports.json","sha256":pins["files"]["accepted_imports.json"],"expected_import_count":49})
 ck("three_blockers",len(pins["activation_blockers"])==3)
 eq("requirements_status",req["required_approval_status"],STATUS);eq("requirements_scope",req["scope"],SCOPE);eq("requirements_limits",req["limits"],LIMITS)
 eq("requirements_counts",[req["current_file_count"],req["pin_count"],req["immutable_approval_count"]],[3152,3151,3150])
 eq("requirements_code_count",len(req["approved_code_files"]),18)
 eq("requirements_code_map",req["approved_code_sha256"],{n:pins["files"][n] for n in req["approved_code_files"]})
 eq("requirements_descriptor_keys",req["operative_review_descriptor_exact_keys"],["file","sha256"])
 for name in ("SOURCE_MANIFEST.json","BODY_BINDINGS.json"):
  manifest=j(name);excluded=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"]
  eq("map_exclusions:"+name,manifest["exclusions"],excluded)
  eq("map_complete_current:"+name,manifest["files"],[r for r in rows if r["path"] not in excluded])
 claim=j("ACTUAL_NATIVE_CLAIM.json")["task"]
 eq("exact_issued_claim",claim,{"taskId":"p196-r64-eight18-thirteenth-reflexivity-native-49-3-3","agentNumber":64,"owner":"bowen","fence":1,"expiresAt":1798327898356,"status":"active","resultEventId":None,"updatedAt":1798326998356})
 eq("claim_original_snapshot",claim,j("NATIVE49_OWNERSHIP_ORIGINAL.json")["task"]);eq("pins_fence",pins["native_task_fence"],1)
 ck("snapshot_not_current_lease_claim",j("ACTUAL_NATIVE_CLAIM.json")["snapshot_not_live_lease_assertion"] is True)
 eq("dedicated_route",[pins["proposed_branch"],pins["proposed_workflow"]],["research/"+rootname,".github/workflows/research-"+rootname+".yml"])
 ck("runtime_strict_fence", 'claim["fence"] == pins.get("native_task_fence") == 1' in ctl)
 for delta_name,filename,count in (("REFLEXIVITY_CONTROLLER_DELTA.json","run_gate.py",28),("REFLEXIVITY_WORKFLOW_DELTA.json","WORKFLOW.yml",7)):
  d=j(delta_name);text=F[d["baseline_file"]];eq("inverse_group_count:"+filename,len(d["groups"]),count)
  pincheck("inverse_before:"+filename,text,d["before"]);pincheck("inverse_after:"+filename,F[filename],d["after"])
  for i,g in enumerate(d["groups"]):
   eq("forward_occurrence:"+filename+":"+str(i),text.count(g["before"]),g["occurrences"]);text=text.replace(g["before"],g["after"])
  eq("whole_forward:"+filename,text,F[filename])
  for i,g in reversed(list(enumerate(d["groups"]))):
   eq("inverse_occurrence:"+filename+":"+str(i),text.count(g["after"]),g["occurrences"]);text=text.replace(g["after"],g["before"])
  eq("whole_inverse:"+filename,text,F[d["baseline_file"]])
 cfg=j("REFLEXIVITY_CONFIG_DELTA.json");eq("14_config_groups",len(cfg["groups"]),14);restored=dict(cfg["after"])
 for g in cfg["groups"]:
  eq("config_current:"+g["field"],restored[g["field"]],g["after"])
  if g["before_present"]:restored[g["field"]]=g["before"]
  else:restored.pop(g["field"])
 eq("whole_config_inverse",restored,cfg["before"])
 eq("all_config_current_fields",cfg["after"],{k:v for k,v in pins.items() if k!="files"})
 eq("all_config_previous_fields",cfg["before"],{k:v for k,v in old.items() if k!="files"})
 start,end="        def stage(","        need(len(record[\"targets\"])"
 stage=between(ctl,start,end);eq("unchanged_native_3921",stage,between(F[prior+"run_gate.py"],start,end))
 eq("native_stage_identity",(len(stage.encode()),fingerprint(stage)["sha256"]),(3921,"cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"))
 for n,h in HELPERS.items():eq("unchanged_helper:"+n,fingerprint(F[n])["sha256"],h);eq("baseline_helper_identity:"+n,pins["files"][n],old["files"][n])
 oldrows={r["path"]:r for r in j("ACTUAL_ALIAS48_BASELINE_ROWS.json")};oldraw={r["path"]:r for r in G["BASELINE_TREE"]["tree"] if r["type"]=="blob"}
 eq("actual_baseline_commit",G["BASELINE_COMMIT"]["sha"],BASELINE);eq("baseline_3013_rows",len(oldrows),3013);eq("baseline_path_domain",set(oldrows),set(oldraw));eq("baseline_packet_tree",tree_hash(list(oldrows.values())),BASELINE_TREE)
 preserve=j("ACTUAL_ALIAS48_BASELINE_PRESERVATION.json");eq("preservation_head",preserve["baseline_commit"],BASELINE)
 for item in preserve["files"]:
  n=item["original_path"];r=idx[item["current_path"]];o=oldrows[n]
  eq("actual_baseline_git:"+n,(o["mode"],o["bytes"],o["git_blob_sha1"]),(oldraw[n]["mode"],oldraw[n]["size"],oldraw[n]["sha"]))
  eq("retained_whole_identity:"+n,{**r,"path":n},o)
  eq("baseline_sha_pin:"+n,o["sha256"],fingerprint(F[prior+"gate_pins.json"])["sha256"] if n=="gate_pins.json" else old["files"][n])
 eq("all_baseline_paths_preserved",{x["original_path"] for x in preserve["files"]},set(oldrows));eq("unique_preservation_targets",len({x["current_path"] for x in preserve["files"]}),3013)
 eq("genuine_prior_review_hash",fingerprint(F[prior+"INDEPENDENT_CONTROL_REVIEW.json"])["sha256"],"c0fe854c90d18dacc0ee2bee98abbe6c50b106f5fc64cc89e5ef18c539dd881f")
 eq("genuine_prior_review_status",oldreview["status"],"PASS_EIGHT18_ALIAS_REPAIR48_SOURCE_CONTROL_REVIEW_INACTIVE")
 eq("genuine_prior_review_candidate",oldreview["candidate"]["commit"],"be7dd4fd86473e649c066b7de38236df559dbdfa")
 eq("genuine_prior_all_immutable",oldreview["approved_immutable_input_sha256"],{n:h for n,h in old["files"].items() if n!="INDEPENDENT_CONTROL_REVIEW.json"})
 eq("genuine_prior_all_code",oldreview["approved_code_sha256"],{n:old["files"][n] for n in req["approved_code_files"]})
 eq("genuine_prior_scope",oldreview["approved_scope"],old["new_scope"]);eq("genuine_prior_limits",oldreview["approved_limits"],LIMITS)
 eq("genuine_prior_workflow",oldreview["approved_workflow_sha256"],old["files"]["WORKFLOW.yml"])
 eq("genuine_prior_closure",oldreview["approved_operative_closure"],old["closure"])
 new=j("accepted_imports.json");previous=j(prior+"accepted_imports.json")
 eq("exact_unchanged_48_records",new["imports"][:48],previous["imports"]);eq("49th_only_new_input",new["imports"][48],component["row"]);eq("49_accepted",len(new["imports"]),49)
 eq("provider_catalog_unchanged",new["providers"],previous["providers"])
 excluded={"purpose","accepted_roots","imports","authority","twelfth_extension_authority"}
 eq("other_provider_fields_exact",{k:v for k,v in new.items() if k not in excluded},{k:v for k,v in previous.items() if k not in excluded})
 eq("selected_target_order",[t["module"] for t in targets],MODULES);ck("twelfth_not_reexecuted",TWELFTH not in MODULES)
 graph={r["module"]:r["imports"] for r in new["imports"]};tg={t["module"]:t["source_imports"] for t in targets};full={**graph,**tg};closure=j("EXACT_SOURCE_CLOSURE.json")
 eq("source_closure_accepted",closure["accepted_graph"],graph);eq("source_closure_targets",closure["target_graph"],tg);eq("source_closure_whole",closure["graph"],full)
 eq("closure_52_88_5",(len(full),sum(x.startswith("P196.") for ds in full.values() for x in ds),sum(x=="Std" for ds in full.values() for x in ds)),(52,88,5))
 seen=set();active=set()
 def visit(n):
  if n=="Std":return
  if n in active or n not in full:raise ValueError("Missing or cyclic import "+n)
  if n in seen:return
  active.add(n)
  for d in full[n]:visit(d)
  active.remove(n);seen.add(n)
 available=set(graph)
 for t in targets:
  ck("sequential_dependency:"+t["module"],all(d in available or d=="Std" for d in t["source_imports"]));available.add(t["module"]);visit(t["module"])
 eq("closure_no_unreachable_inputs",seen,set(full))
 admission=j("accepted_twelfth/ROOT_NATIVE_ACCEPTANCE.json");a=admission["targets"][0]
 eq("genuine_admission_blob",fingerprint(F["accepted_twelfth/ROOT_NATIVE_ACCEPTANCE.json"])["git_blob_sha1"],"887d468b5cb97e6b54558190993de75af608ecf7")
 eq("admission_status",admission["status"],"GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION")
 eq("admission_counts",(admission["accepted_modules"],admission["accepted_endpoints"],admission["accepted_inputs_before"],admission["branch_closure_count_after"]),(1,1,48,49))
 eq("admission_origin_parent",[x["sha"] for x in G["ADMISSION_COMMIT"]["parents"]],[CUSTODY])
 eq("admission_full_component",component["root_acceptance"],admission);eq("admission_component_commit",component["root_acceptance_commit"],ADMISSION)
 raw=component["raw_source_record"];operative=component["row"]
 eq("admission_original_source",raw["source"],a["source"]);eq("admission_original_object",raw["object"],a["object"]);eq("admission_original_target",raw["original_target_record"],a)
 adapted={**raw,"source":{**raw["source"],"git_blob":raw["source"]["git_blob_sha1"],"original_mode":raw["source"]["original_permission_mode"]},"object":{**raw["object"],"git_blob":raw["object"]["git_blob_sha1"],"original_mode":raw["object"]["original_permission_mode"]}}
 eq("provider_only_documented_aliases",operative,adapted)
 eq("provider_trace_null",operative["trace_sha256"],None);eq("provider_replay_null",operative["canonical_replay_key"],None)
 for role in ("source","audit","object"):
  spec=a[role];name=component["product_files"][role]
  eq("original_product_identity:"+role,{k:idx[name][k] for k in ("bytes","sha256","git_blob_sha1","mode")},{k:spec[k] for k in ("bytes","sha256","git_blob_sha1","mode")})
  eq("original_full_and_permission_modes:"+role,(spec["original_zip_mode"],spec["original_permission_mode"]),(33188,420))
  eq("original_saved_git_provider:"+role,(spec["kind"],spec["repository"],spec["commit"]),("repository_file","taco-jpg/p196-algorithm",CUSTODY))
 runroot="alias_attempt/selected_originals/r64-eight18-alias-repair-native/";run=j(runroot+"evidence/run.json")
 eq("original_run_head_scope",(run["source_commit"],run["scope"]),(BASELINE,old["new_scope"]))
 eq("failed_aggregate_preserved",(run["status"],len(run["targets"]),len(run["stages"]),run["native_processes_started"],run["native_launch_attempts"]),("failed",1,4,4,4))
 eq("original_three_plus_failed_order",[(s["module"],s["stage"]) for s in run["stages"]],[(TWELFTH,s) for s in ("compile","official_replay","imported_audit")]+[(MODULES[0],"compile")])
 eq("original_successful_stages_exact",run["stages"][:3],a["stages"]);eq("original_failed_stage_exact",run["stages"][3],admission["failed_next_original_stage"])
 eq("closed_original_slots",(admission["original_run"]["log_attempts"],admission["original_run"]["artifact_attempts"],admission["original_run"]["artifact_closed"]),(1,1,True))
 ck("log_transport_failure_not_retried","Transport closed" in admission["original_run"]["log_outcome"] and "no retry" in admission["original_run"]["log_outcome"])
 eq("old48_snapshot",run["accepted_import_snapshot"],{r["module"].replace(".","/")+".olean":r["object"]["sha256"] for r in previous["imports"]})
 for i,s in enumerate(run["stages"]):
  log=F[runroot+"evidence/"+s["log"]];eq("actual_stage_log:"+str(i),fingerprint(log)["sha256"],s["log_sha256"])
  eq("actual_stage_exit:"+str(i),(s["status"],s["returncode"]),("passed",0) if i<3 else ("failed",1))
  pc=s["postcheck"];eq("actual48_objects_preserved:"+str(i),(pc["status"],pc["accepted_import_count"],pc["actual_link_count"],pc["failures"],pc["mode_failures"]),("passed",48,48,[],[]))
  eq("same_original_object:"+str(i),pc["new_object_hashes"],{TWELFTH.replace(".","/")+".olean":a["object"]["sha256"]})
  rt=pc["runtime"];eq("actual_runtime_guard:"+str(i),(rt["status"],rt["declared_records"],rt["actual_entries"],rt["manifest_sha256"],rt["actual_records_sha256"],rt["expected_records_sha256"],rt["missing"],rt["extra"],rt["changed"]),("passed",5145,5151,RUNTIME,RUNTIME_RECORDS,RUNTIME_RECORDS,[],[],[]))
  if i<2:eq("original_empty_compile_replay:"+str(i),log,"")
  if i==2:
   m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",log);eq("original_audit_axioms",[x.strip() for x in m.group(1).split(",")],["propext","Classical.choice","Quot.sound"]);ck("no_original_sorry","sorryAx" not in log)
 eq("original_unattempted_later_count",admission["failed_next"]["later_modules_unattempted"],2)
 eps=j("ENDPOINTS.json")["endpoints"];contracts=j("TARGET_CONTRACTS.json")["targets"]
 for i,(t,e,c) in enumerate(zip(targets,eps,contracts)):
  n=str(i);authority=pins["source_authorities"][t["module"]];r=j(authority["file"]);p=j(authority["public_file"]);s,u=F[t["source_file"]],F[t["audit_file"]]
  eq("current_source_review_commit:"+n,authority["review_commit"],SOURCE_REVIEW)
  eq("current_source_review_actual_schema:"+n,(r["schema"],r["status"],r["candidate"]["commit"],r["static_verification"]["check_count"],r["native_acceptance"]),(1,"PASS_UNCOMPILED",SOURCE,513,False))
  eq("current_review_scope:"+n,r["exact_source_scope"],{"new_modules":1,"endpoints":1})
  eq("current_shared_source_scope:"+n,r["shared_chain_scope"],{"accepted_inputs":49,"new_modules":3,"endpoints":3,"prospective_native_stages":9})
  eq("current_admission_resolution:"+n,r["current_accepted_boundary"],j("CURRENT_NATIVE_ADMISSION_BINDING.json"))
  eq("current_source_review_bytes:"+n,(len(F[authority["file"]].encode()),fingerprint(F[authority["file"]])["sha256"]),(authority["bytes"],authority["sha256"]))
  eq("current_public_metadata_pin:"+n,fingerprint(F[authority["public_file"]])["sha256"],authority["public_sha256"])
  eq("current_source_pin:"+n,(len(s.encode()),fingerprint(s)["sha256"]),(t["source_bytes"],t["source_sha256"]))
  eq("current_audit_pin:"+n,(len(u.encode()),fingerprint(u)["sha256"]),(t["audit_bytes"],t["audit_sha256"]))
  eq("current_source_graft:"+n,s,F["reflexivity_source/"+c["source_graft_file"]]);eq("current_audit_graft:"+n,u,F["reflexivity_source/"+c["audit_graft_file"]])
  eq("current_review_graft:"+n,F[authority["file"]],F["reflexivity_source/"+c["review_graft_file"]])
  marker="theorem "+t["endpoints"][0].rsplit(".",1)[1];eq("unique_public_marker:"+n,s.count(marker),1);eq("unique_literal_audit:"+n,u.count("\nexample\n"),1)
  typ=s.split(marker,1)[1].split(" := by",1)[0];lit=u.split("\nexample",1)[1].split(" :=",1)[0];tel=typ.split(" :\n",1)[0]
  for name,val in (("complete_source_type",typ),("complete_literal_audit_type",lit),("public_telescope",tel)):
   eq("genuine_type:"+n+":"+name,r[name],val);eq("operative_type:"+n+":"+name,p[name],val)
  eq("endpoint_complete_type:"+n,e["literal_type"],typ);eq("endpoint_complete_audit:"+n,e["audit_literal_type"],lit)
  eq("literal_full_telescope:"+n,lit.split(" :\n",1)[0],tel);ck("one_initial_LF:"+n,typ.startswith("\n") and not typ.startswith("\n\n") and lit.startswith("\n") and not lit.startswith("\n\n"))
  args=re.findall(r"\(([A-Za-z0-9_]+)\s*:",tel);eq("original17_arguments:"+n,args,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"])
  eq("original14_propositions:"+n,len([x for x in args if x.startswith("h")]),14)
  branch_prefix="columnSum d L 4 = 9 → columnSum d L 5 = 8 → columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →"
  ck("original_five_outer_branch_implications:"+n," ".join(typ.split(" :\n",1)[1].split()).startswith(branch_prefix))
  for q in (r,p,e):eq("declared_original17_14_5:"+n+":"+("review" if q is r else "public" if q is p else "endpoint"),(q["original_binders"],q["original_premises"],q["conclusion_implications"]),(17,14,5))
  eq("actual_source_imports:"+n,imp(s),t["source_imports"]);eq("actual_audit_imports:"+n,imp(u),[t["module"]])
  eq("audit_exact_endpoint_print:"+n,re.findall(r"^#print axioms\s+(\S+)\s*$",u,re.M),t["endpoints"])
  eq("compile_print_contract:"+n,len(re.findall(r"^#print axioms\s+(\S+)\s*$",s,re.M)),c["compile_print_axioms"])
  eq("old_audits_byte_exact:"+n,u,F["alias_source/"+t["audit_file"]])
  if i>0:eq("unattempted_sources_byte_exact:"+n,s,F["alias_source/"+t["source_file"]])
 source_new=F[targets[0]["source_file"]];source_old=F["reflexivity_source/ORIGINAL_FAILED_ThirteenthSupport.lean.txt"]
 eq("actual_reflexivity_eight_byte_inverse",source_new.replace("hB hC hcB hBLow12 hCut (by rw [hB12]; decide) (by rw [hB12]; decide)","hB hC hcB hBLow12 hCut (by rw [hB12]) (by rw [hB12]; decide)"),source_old)
 for mapname,graftname,pref,count in (("REFLEXIVITY_SOURCE_BODY_BINDINGS.json","REFLEXIVITY_SOURCE_GRAFT.json","reflexivity_source/",35),("ALIAS_ATTEMPT_BODY_BINDINGS.json","ALIAS_ATTEMPT_GRAFT.json","alias_attempt/",36),("TWELFTH_ADMISSION_BODY_BINDINGS.json","TWELFTH_ADMISSION_GRAFT.json","accepted_twelfth/",3),("ALIAS_SOURCE_BODY_BINDINGS.json","ALIAS_SOURCE_GRAFT.json","alias_source/",112),("CURRENT_REPAIR_BODY_BINDINGS.json","CURRENT_REPAIR_GRAFT.json","current_repair/",191),("CURRENT_SOURCE_BODY_BINDINGS.json","SOURCE_CHAIN_GRAFT.json","source_chain/",131)):
  mp=j(mapname);g=j(graftname);eq("graft_counts:"+pref,(len(mp["rows"]),g["files"]),(count,count));eq("graft_tree:"+pref,tree_hash(mp["rows"]),g["packet_tree"])
  eq("graft_complete_domain:"+pref,{pref+r["path"] for r in mp["rows"]},{p for p in idx if p.startswith(pref)})
  for r in mp["rows"]:eq("graft_actual_binding:"+pref+r["path"],idx[pref+r["path"]],{"path":pref+r["path"],**{k:r[k] for k in ("mode","bytes","sha256","git_blob_sha1")}})
 # Current workflow data literals are parsed as JSON only; no YAML, Python or project AST evaluation.
 projection=between(wf,"          text_targets={","          try:")
 projpaths=re.findall(r'^\s+"([^"]+)":',projection,re.M)
 eq("projection21_unique",len(projpaths),21);eq("projection21_unique_domain",len(set(projpaths)),21)
 expectedpaths=["r64-eight18-thirteenth-reflexivity-bootstrap.log","r64-eight18-thirteenth-reflexivity-native/evidence/run.json","r64-eight18-thirteenth-reflexivity-native-export-manifest.json"]
 for t in targets:
  base="r64-eight18-thirteenth-reflexivity-native/";label=t["module"].rsplit(".",1)[1]
  expectedpaths += [base+"objects/"+t["module"].replace(".","/")+".olean",base+"lean/"+t["module"].replace(".","/")+".lean",base+"lean/Audits/"+label+".lean"]+[base+"evidence/"+label+"."+x+".log" for x in ("compile","official_replay","imported_audit")]
  for role in ("source","audit"):ck("projection_current_identity:"+label+":"+role,json.dumps({"bytes":t[role+"_bytes"],"sha256":t[role+"_sha256"]},separators=(",",":")) in projection)
 eq("exact21_projection_domain",set(projpaths),set(expectedpaths))
 expected=json.loads(re.search(r"TWELFTH_EXPECTED = json.loads\(r'''(.*?)'''\)",wf,re.S).group(1));eq("workflow_cache_provider_exact",expected,{k:operative[k] for k in ("source","object")})
 ck("exclusive_preseed_no_native",all(x in wf for x in ("os.O_EXCL | os.O_NOFOLLOW",'expected["original_zip_mode"] == 33188','expected["original_permission_mode"] == expected["original_mode"] == 420','matches[0][0] == 48','new_provider_requests": 0')))
 ck("archive_sealed_before_projection",wf.index("with zipfile.ZipFile(out,'w'")<wf.index("          text_targets={"))
 ck("projection_bound_and_preservation",all(x in wf for x in ("meta['bytes']<=16*1024*1024","total>16*1024*1024","Projection failure never changes the sealed artifact","      - uses: actions/upload-artifact@v4\n        if: always()")))
 ck("retained_upload_label", "name: f86-eight18-zero-tail-" in wf)
 ck("quoted_native_step_label", '      - name: "Verify repaired Thirteenth through FourteenthJoint: three new modules and three complete endpoints"' in wf)
 ck("workflow_read_only_permissions","  contents: read\n  actions: read" in wf and "contents: write" not in wf)
 omitted=j("PIN_EXPORT_DATA_MODEL.json");eq("honest7_old_object_omissions",omitted["omitted_paths"],sorted(p for p in idx if p.endswith(".olean")))
 eq("export_7_3144_rule",(omitted["omitted_pin_rows"],omitted["present_pin_rows"],omitted["all_pin_rows_checked"]),(7,3144,3151))
 final=j("FINALIZATION_CONTRACT.json");eq("finalization_scope",final["scope"],SCOPE);eq("finalization_roles",final["roles"],{"author":"root/audit_existing","independent_reviewer":"root/cap_continuation","finalizer_activator_original_collector":"root"})
 ck("root_only_bounded_finalization",all(s in final["allowed_root_finalization"]["gate_pins"] for s in ("enabled false to true","activation_blockers to []","Every other change requires separately reviewed exact current successor")))
 eq("accepted_proof_execution_zero",final["old_accepted_proof_processes"],0)
 ck("both_prefixes_restore_only",final["twelfth_restore_only"] is True and final["seven_restore_only"] is True)
 # The unchanged exact native unit enforces cumulative object hashes and stop-on-first-failure.
 for label,needle in (("same_object_replay",'need(digest(obj) == same_hash, "Same-object replay identity changed")'),("same_object_audit",'need(digest(obj) == same_hash, "Same-object imported audit identity changed")'),("failure_stops",'raise RuntimeError("Actual stage failure: " + label)'),("cumulative_objects",'objects[new_object] = digest(path)'),("full_runtime_postcheck",'result["runtime"] = helper.verify_runtime_inventory(*runtime_context)'),("all_restored_unchanged",'restore.verify_unchanged(import_root, snapshot)'),("all_49_mode_preservation",'for n in modules'),("nine_ordered_stages",'record["native_processes_started"] == 9 and record["native_launch_attempts"] == 9')):
  ck("operative_control:"+label,needle in ctl)
 author=json.loads(data["author_reproduced"]);eq("current_author_records_count",author["check_count"],26733);eq("current_author_failures",author["failed"],[])
 eq("current_author_full_exact_reproduction",data["author_reproduced"],F["REFLEXIVITY_DATA_CHECKS.json"])
 history=j("REFLEXIVITY_BASELINE_AUTHORITY.json");eq("old_author_report_not_relabelled",(history["historical_full_author_report"]["checks"],history["historical_full_author_report"]["rerun"],history["historical_independent_checks"]),(11887,False,12621))
 failed=[r for r in checks if not r["passed"]]
 return {"schema":1,"status":"PASS_INDEPENDENT_THIRTEENTH49_DATA" if not failed else "FAIL_INDEPENDENT_THIRTEENTH49_DATA","candidate":CANDIDATE,"scope":SCOPE,"check_count":len(checks),"failed":failed,"checks":checks,"execution":{"controller":0,"helper":0,"Python_AST":0,"Lean":0,"replay":0,"model":0,"original_endpoint":0,"ref":0},"qualification":"DATA-only static control review. Fresh complete 389 local UTF8 texts plus the saved original TwelfthZero object are authenticated against actual Git identities; remaining immutable historical bodies reuse genuine prior coverage. Frozen issuance is not a live lease assertion."}
