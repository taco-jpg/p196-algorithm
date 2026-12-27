from pathlib import Path
import hashlib,json,copy
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");B=R/"native635_reconstructed/sealed_author";O=R/"native636";C=O/"controls"
BASE="9df3bf616add0d8539184959d627095923b93bb9"
def load(p):return json.loads(Path(p).read_bytes())
def pp(p):
 b=Path(p).read_bytes();return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def put(rel,d):
 p=O/rel;p.parent.mkdir(parents=True,exist_ok=True);b=(json.dumps(d,indent=2)+"\n").encode()
 if p.exists():assert p.read_bytes()==b,rel
 else:p.write_bytes(b)
 return pp(p)
old=load(B/"controls/target_plan.json");plan=copy.deepcopy(old)
target=load(O/"preparation/plan_parts/target.json");provider=load(O/"preparation/plan_parts/provider.json")
core=pp(C/"core652.json");closure=pp(C/"accepted317_closure.json");catalog=pp(C/"provider_catalog.json")
plan.update(schema="p196-native636-ordered-new-target-plan/v1",status="INACTIVE_FIXED1_ROOT_REVIEW_AND_ACTIVATION_REQUIRED",accepted_catalog_unchanged=652,targets=[target],providers=[provider],activation_branch="ci/ffba-five-exclusion-repair636-20261223")
plan["authority"]={"core_sha256":core["sha256"],"core_git_blob":core["git_blob"],"core_file_in_packet":"core652.json","closure_file":"accepted317_closure.json","closure_git_blob":closure["git_blob"],"closure_sha256":closure["sha256"],"closure_original_context":652,"current652_tuple_identity_verified":True,"accepted_pairs":317,"maximum_ordinal":652,"current_native_acceptance_commit":BASE,"current_native_acceptance_file":"adopted_authority/current_native_acceptance.json","current_native_acceptance_sha256":pp(C/"adopted_authority/current_native_acceptance.json")["sha256"],"current_assessment_reexecuted":False}
plan["provider_catalog"]={"file":"provider_catalog.json","sha256":catalog["sha256"],"pairs":317,"selected_pairs":317,"excluded_pairs":0,"selected_bytes":230679447,"all_provider_output_bytes":791096025,"coverage":{"original635":{"available":317,"selected":317,"pair_bytes":230679447,"runtime_zip_bytes":560416578}},"selection_rule":"Exactly317 accepted652 tuples: literal prior313 plus four accepted original635 prefix results649-652. Accepted614 is outside this closure. Runtime ZIP is separate and never a Lean target."}
transport={"kind":"ORIGINAL635_PROVIDER_SAVED_RUNTIME_ZIP","provider_id":"original635","archive_relative":"runtime/P196_Completion36_Runtime_51818078399.zip","transport_artifact_id":17947780056,"transport_zip_sha256":"6d96b204c6ee535e75b9134c442fae030851c1576d235f5d27a445e189338ce7","additional_downloads":0}
plan["runtime"]["transport"]=transport
plan["builder"]["invocation_count"]=1
plan["builder"]["invocation_scope"]="Attempt the sole repaired old635 target5 once; stop on any failed or incomplete original. The four admitted predecessors are never builder targets."
plan["paths"]={"base_environment":"RUNNER_TEMP","preflight_work_child":"p196_native636_preflight","provider_work_children":{"original635":"p196_native636_original635_copy317"},"runtime_work_child":"p196_native636_runtime36_restore","new_target_work_child":"p196_native636_five_exclusion_remaining","accepted_staging":"lean","fresh_each":True,"separate_provider_roots":True}
plan["result_rules"]=[
 "Copy only634 accepted source/object bodies plus the pinned runtime ZIP from original635. Original logs remain permanently closed.",
 "Stage exact317 accepted inputs. Never pass an accepted module as a compiler or checker target.",
 "Attempt only repaired4ba50 once, with original compile, same-object checker and8 exact audits.",
 "Preserve receipts,snapshots,objects,logs and partial state. Stop at failure; no retry or catalog append.",
 "Rehash317 inputs,one source,tools and predecessors around the target; bind provider receipt,634 files and runtime ZIP before and after.",
 "Project full original result and receipt identities,plan/core/closure/catalog hashes,tools,actual post-binding flags and original_result.json SHA.",
 "Exclude only the exact newly downloaded enclosing original635 ZIP from upload; all copied inputs,runtime ZIP,controls and original evidence remain.",
 "No additional research source,accepted proof replay or global P196 completion claim."
]
plan["reuse_history"]={"executed_baseline_candidate":"4a4d07c5fa53e70c05009dd16b7774d251cf9864","baseline_plan_sha256":pp(B/"controls/target_plan.json")["sha256"],"current652_publication":BASE,"successful_old_prefix_reused_without_replay":[649,650,651,652],"failed_b847_preserved":True,"all_resources_literal":True,"independent_source_repair_peer_attached":True,"predecessor_reconstruction_history":"The exact executed635 reconstruction and Cap3701 review remain historical; this636 continuation is a distinct current revision."}
plan["scope_revision"]={"old_targets":5,"old_audits":30,"old_inputs":313,"new_targets":1,"new_audits":8,"new_inputs":317,"first_source_replaced":"b847_to_4ba50","additional_research_sources":0,"proposed_parent":BASE,"root_scope_file":"root_authority/ROOT_SCOPE.json","root_scope_sha256":pp(C/"root_authority/ROOT_SCOPE.json")["sha256"],"source_only_math_outside_scope":True}
assert plan["resources"]==old["resources"] and plan["acceptance"]==old["acceptance"]
p=put("controls/target_plan.json",plan)
put("controls/source_selection.json",{"schema":"p196-native636-fixed-source-selection/v1","current_accepted_count":652,"source_native_status":"PENDING_REPAIRED_NEW_ORIGINAL","final_target":target["module"],"target_count":1,"expected_audits":8,"source_bytes":12688,"accepted_input_count":317,"ordered_targets":[target],"selection":"Only repaired old635 target5; four earlier successful targets are accepted inputs.","additional_research_targets":0})
put("controls/runtime_provider_metadata.json",{"schema":"p196-native636-saved-runtime-provider-metadata/v1","runtime":plan["runtime"],"transport":transport,"runtime_sources_unchanged":True,"executed":False})
print(json.dumps({"plan":p,"scope":[1,8,317],"guards_literal":True}))
