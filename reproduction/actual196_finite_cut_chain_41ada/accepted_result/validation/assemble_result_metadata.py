#!/usr/bin/env python3
"""Assemble actual original evidence without running any target or reopening ZIP."""
from pathlib import Path
import hashlib,json,os
R=Path("/tmp/p196_fixed_cut_chain_original_custody_51819971414")
O=R/"publication"
ROOT="/workspace/scratch/41adaf5a294f"
D=ROOT+"/profile_cut_chain/fixed_batch"
PREFIX="reproduction/actual196_finite_cut_chain_41ada/accepted_result"
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest()
def write(rel,value):
 p=O/rel;p.parent.mkdir(parents=True,exist_ok=True)
 b=(json.dumps(value,indent=2,sort_keys=True)+"\n").encode()
 with p.open("xb") as f:f.write(b)
 return desc(rel)
def link(src,rel):
 p=O/rel;p.parent.mkdir(parents=True,exist_ok=True);os.link(src,p);return desc(rel)
def desc(rel):
 b=(O/rel).read_bytes()
 return {"path":rel,"sha256":sha(b),"git_blob":blob(b),"bytes":len(b)}
assert not O.exists()
validation=json.loads((R/"evidence_validation.json").read_text())
assert validation["status"]=="PASS_ORIGINAL_FIXED_BATCH_EVIDENCE_PENDING_INDEPENDENT_ROOT_ACCEPTANCE"
O.mkdir()
members=json.loads((R/"original_member_inventory.json").read_text())["members"]
roles=json.loads((R/"original_role_inventory.json").read_text())["roles"]
rolemap={r["role"]:r for r in roles if r["status"]=="EXACT_ORIGINAL_MEMBER"}
lookup={r["canonical_path"]:r for r in members}
def retained(path):return Path(lookup[path.lstrip("/")]["local_path"])
for row in members:
 if not row["directory"]:link(Path(row["local_path"]),"original_members/"+row["canonical_path"])
for source,name in (
 ("original.zip","original_artifact.zip"),
 ("materialization_started.json","custody/materialization_started.json"),
 ("materialization_receipt.json","custody/materialization_receipt.json"),
 ("library_receipt.json","custody/library_receipt.json"),
 ("intake_started.json","custody/intake_started.json"),
 ("intake_receipt.json","custody/intake_receipt.json"),
 ("original_member_inventory.json","custody/original_member_inventory.json"),
 ("original_role_inventory.json","custody/original_role_inventory.json"),
 ("evidence_validation.json","validation/evidence_validation.json"),
 ("read_original_once.py","validation/read_original_once.py"),
 ("validate_retained_evidence.py","validation/validate_retained_evidence.py"),
 ("expected_source_inventory.json","validation/expected_source_inventory.json"),
 ("roles.json","custody/roles.json")):
 link(R/source,name)
for directory in ("provider","authority","history","metadata_history"):
 for p in sorted((R/directory).rglob("*")):
  if p.is_file():link(p,str(p.relative_to(R)))
for role,r in rolemap.items():link(Path(r["local_path"]),r["publication_path"])
plan=json.loads((R/"source/plan.json").read_text())
base=json.loads(retained(D+"/prepared_source/base_import_inventory.json").read_text())
context=json.loads(retained(D+"/execution_context.json").read_text())
modules=[];all_protected={};closures={};evidence_index={}
for i,validated in enumerate(validation["modules"]):
 name=validated["name"];module=validated["module"];path=module.replace(".","/")
 sd=ROOT+"/"+plan["stages"][i]["stage_directory"]
 src=link(Path(rolemap[f"{i}_source_snapshot"]["local_path"]),"sources/"+path+".lean.txt")
 obj=link(Path(rolemap[f"{i}_object"]["local_path"]),"objects/"+path+".olean")
 core={}
 names={"compile_receipt":"compile_receipt.json","compiler_log":"compiler.log",
        "official_receipt":"official/receipt.json","official_invocation":"invocation.json",
        "kernel_log":"official/official_kernel_replay.log","audit_log":"official/imported_axiom_audit.log",
        "audit_query":"official/AxiomAudit.lean.txt","official_plan":"actual_plan.json","stage_verified":"stage_verified.json"}
 for role,filename in names.items():
  original=rolemap[f"{i}_{role}"]
  core[role]=link(Path(original["local_path"]),"evidence/"+name+"/"+filename)|{"original_path":original["logical_path"]}
 source_row=src|{"original_path":rolemap[f"{i}_source_snapshot"]["logical_path"]}
 object_row=obj|{"original_path":rolemap[f"{i}_object"]["logical_path"],"encoding":"raw-lean-object"}
 invocation=json.loads(Path(rolemap[f"{i}_official_invocation"]["local_path"]).read_text())
 official=json.loads(Path(rolemap[f"{i}_official_receipt"]["local_path"]).read_text())
 cr=json.loads(Path(rolemap[f"{i}_compile_receipt"]["local_path"]).read_text())
 for p,h in invocation["protected_before"].items():
  p=p if p.startswith("/") else ROOT+"/"+p
  assert p not in all_protected or all_protected[p]==h
  all_protected[p]=h
 closures[name]=official["before"]
 row={k:validated[k] for k in ("name","module","source_sha256","source_bytes","object_sha256","object_bytes","endpoints","ordered_axiom_audit")}
 row.update(endpoint_count=validated["endpoint_count"],accepted_dependency_modules=validated["accepted_dependency_count"],
  closure_modules=validated["closure_count"],compile_protected_file_count=validated["compile_protected_entries"],
  official_protected_key_count=validated["official_protected_keys"],
  official_normalized_protection_count=validated["official_normalized_protected_paths"],
  compile_receipt_sha256=core["compile_receipt"]["sha256"],
  official_receipt_sha256=core["official_receipt"]["sha256"],
  invocation_receipt_sha256=core["official_invocation"]["sha256"],
  plan_sha256=core["official_plan"]["sha256"],wrapper_sha256=invocation["wrapper_sha256"],
  compile_seconds=validated["compile_seconds"],replay_seconds=validated["kernel_seconds"],
  audit_seconds=validated["audit_seconds"],first_strict_compile=True,first_official_replay=True,
  source_recompiles_during_official_gate=0,old_import_replays=0,
  files=list(core.values())+[source_row],object_transport=object_row,
  generated_stage_authorization_independent=False)
 modules.append(row)
 evidence_index[name]=core|{"source":source_row,"object":object_row}
primary={
 "schema":"p196-fixed-cut-chain-verification-v1","status":"PASS",
 "scope":"Original fixed CutExactness / FiniteCutClause / fixed-start Separator compile and same-object verification",
 "source_packet_commit":"b5d410e3f6b014dcaaeaf7d25389eac22f2cd41a",
 "source_packet_subdirectory":"reproduction/actual196_finite_cut_chain_41ada/hosted_fixed_batch",
 "source_preparation_commit":"bff2ff48c1ffc4cc0fb7c2db8aa5b423c042591e",
 "official_execution_commit":"b5d410e3f6b014dcaaeaf7d25389eac22f2cd41a",
 "official_execution_run":51819971414,"official_execution_job":160204397440,"official_execution_attempt":1,
 "module_count":3,"strict_compiles":3,"fresh_kernel_replays":3,"fresh_endpoint_audits":11,
 "axiom_free_endpoints":0,"incomplete_modules":0,"accepted_dependency_modules":81,"logical_module_count":84,
 "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"source_recompiles_during_official_gate":0,
 "runtime_restorations":1,"protected_file_count":len(all_protected),
 "compiler_sha256":cr["compiler_sha256"],"checker_sha256":official["checker_sha256"],
 "plan_sha256":context["plan_sha256"],"helper_sha256":plan["helper_sha256"],
 "independent_execution_review_sha256":context["execution_review_sha256"],
 "allowed_axioms":["propext","Classical.choice","Quot.sound"],
 "first_compile_seconds":60,"compile_stack_kib":262144,"compile_threads":1,"warning_as_error":True,
 "address_space_limit_bytes":8589934592,"timeout_per_step":1200,
 "modules":modules,"accepted_module_pins":{r["module"]:{"source":r["source_sha256"],"object":r["object_sha256"]} for r in base["modules"]},
 "closures":closures,"protected_inputs":all_protected,
 "actual_earlier_same_batch_success_required_before_each_install":True,
 "runtime_generated_bindings_are_independent_reviews":False,
 "independent_original_result_acceptance":None,
 "independent_original_result_acceptance_status":"PENDING_ROOT_REVIEW",
 "original_batch_certificate":desc("selected/batch_verification/batch_verified.json"),
 "original_evidence_validation":desc("validation/evidence_validation.json"),
 "original_archive":{"artifact_id":17861328355,"bytes":5742222,
  "sha256":"8416a3bb0be50938c77957102efea8c38607f65be52db06b56709321f5533780",
  "file":desc("original_artifact.zip"),"library_file_id":"libfile_86e3e7d055d881918dbd9af21988e6da","library_version":0,
  "provider_downloads":1,"archive_scans":1,"member_count":324,"uncompressed_bytes":29284989},
 "original_job_log_successful_reads":0,"original_job_log_failed_zero_byte_reads":2,"stdout_decoder_calls":0,
 "selected_original_roles":58,"present_original_roles":56,"missing_failure_only_roles":["coordinator_failure","restoration_failure"],
 "mathematical_scope":{"cut_equivalence_under_existing_forward_rows":True,"finite_native_atom_cover_clause":True,
  "separator_uses_both_original_DFA_transition_guards":True,"native_start_equality_is_definitional":True,
  "concrete_numeric_dimacs_correspondence_claimed":False,"efficient_cnf_equivalence_claimed":False,
  "invariant_existence_asserted":False},
 "assembly_compiler_calls":0,"assembly_checker_calls":0,"assembly_controls":0,"assembly_archive_downloads":0,
 "assembly_archive_scans":0,"native_queries":0,"solver_calls":0,
 "P196":"UNRESOLVED","original_dfa_lower_bound":21,"full_saved_native22_refutation":False
}
primary_desc=write("verification.json",primary)
for module,records in evidence_index.items():records["primary"]=primary_desc
write("dependency_evidence_roles.json",{"schema":"p196-fixed-cut-chain-actual-dependency-roles-v1",
 "modules":evidence_index,"base_module_count":81,"actual_final_closure":84,"independent_root_acceptance":None})
write("custody/publication_contract.json",{"schema":"p196-fixed-cut-chain-original-publication-contract-v1",
 "status":"ORIGINAL_EVIDENCE_COMPLETE_PENDING_ROOT_ACCEPTANCE","prefix":PREFIX,
 "original_proof_execution":1,"archive_reads":1,"original_members":324,"compiler_calls_during_assembly":0,
 "raw_originals_not_rewritten":True,"original_zip_library_preserved":True,"raw_job_log_unavailable_two_failures_preserved":True,
 "new_separate_two_target_followup":"SOURCE_PREPARATION_ONLY_UNBOUND_UNTIL_ROOT_ACCEPTS_THIS_RESULT"})
# Preserve the metadata assembler itself; it performs no proof or archive operation.
link(Path(__file__),"validation/assemble_result_metadata.py")
rows=[]
for p in sorted(O.rglob("*")):
 if p.is_file():rows.append(desc(str(p.relative_to(O))))
manifest=write("accepted_result_manifest.json",{"schema":"p196-fixed-cut-chain-accepted-result-manifest-v1",
 "status":"ORIGINAL_EVIDENCE_ASSEMBLED_PENDING_INDEPENDENT_ACCEPTANCE","module_count":3,"endpoint_count":11,
 "files":rows,"payload_count":len(rows),"original_member_count":324,"original_zip":primary["original_archive"]})
rows.append(manifest)
dump=R/"publication_inventory.json"
dump.write_text(json.dumps({"prefix":PREFIX,"local_root":str(O),"files":rows,"file_count":len(rows),
 "bytes":sum(r["bytes"] for r in rows),"verification":primary_desc,"manifest":manifest},indent=2,sort_keys=True)+"\n")
print(json.dumps({"status":"ASSEMBLED_ORIGINAL_FIXED_BATCH_RESULT","files":len(rows),"bytes":sum(r["bytes"] for r in rows),
 "verification":primary_desc,"manifest":manifest}))

