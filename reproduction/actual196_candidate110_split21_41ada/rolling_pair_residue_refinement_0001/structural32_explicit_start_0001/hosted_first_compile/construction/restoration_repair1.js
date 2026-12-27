function constructStructural32RestorationRepair1(I,H){
"use strict";
const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n";
const texts={},deltas=[],ops=[];
const old=I.raws, cfg=I.config, scope="STRUCTURAL32_RESTORATION_REPAIR1_NOT_ACTIVATED";
function pin(path){return H.pinText(texts[path]===undefined?old[path]:texts[path]);}
function patch(path,remove,insert,expected){
 let raw=texts[path]===undefined?old[path]:texts[path];
 const count=raw.split(remove).length-1;if(count!==expected)throw Error("Exact occurrence count "+path+": "+count+" != "+expected);
 const before=raw;let at=0,changes=[];
 for(let i=0;i<count;i++){const offset=raw.indexOf(remove,at);changes.push({offset_utf16:offset,remove,insert});raw=raw.slice(0,offset)+insert+raw.slice(offset+remove.length);at=offset+insert.length;}
 let inverse=raw;for(const op of [...changes].reverse()){if(inverse.slice(op.offset_utf16,op.offset_utf16+op.insert.length)!==op.insert)throw Error("Inverse span mismatch");inverse=inverse.slice(0,op.offset_utf16)+op.remove+inverse.slice(op.offset_utf16+op.insert.length);}
 if(inverse!==before)throw Error("Exact inverse mismatch");
 texts[path]=raw;ops.push({path,before:H.pinText(before),after:H.pinText(raw),occurrences:count,changes,inverse_exact:true});
}
function changeJSON(path,mutate){const before=old[path],value=JSON.parse(before);mutate(value);texts[path]=j(value);}
const requirements=JSON.parse(old["requirements.json"]),basePlan=JSON.parse(old["plan.json"]);
if(requirements.status!=="BOUND_EXACT_ACCEPTED_CORE_AND_GENERIC16_FULL_INPUTS"||requirements.source_api_review_pending!==false||requirements.accepted_dependencies!==14||requirements.target_closure!==15)throw Error("Exact current fourteen-import requirements missing");
patch("restore_inputs.py","requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_INPUTS'","requirements['status'] == '"+requirements.status+"'",1);
patch("restore_inputs.py","'source_object_import_pairs': 13","'source_object_import_pairs': 14",1);
patch("workflow.yml.draft","preflight-repair1","restoration-repair1",4);
patch("workflow.yml.draft","preflight repair 1","restoration repair 1",1);
const first=clone(basePlan.preflight_repair.prior_actual_scope);
const current={
 actual:I.failure_manifest.actual,complete_custody:{commit:cfg.failure_commit,tree:cfg.failure_tree,prefix:cfg.failure_prefix,manifest:I.failure_manifest_pin},
 original_requests:1,decoder_invocations:1,archive_requests:0,permanently_closed:true,
 compile_helper_invocations:I.failure.compile_helper_invocations,official_helper_invocations:I.failure.official_helper_invocations,
 restoration_driver_invocations:1,restoration_input_loop_calls:0,
 phase:I.failure.phase,error_class:I.failure.error_class,
 coordinator_exception_message_captured:false,
 driver_exception_message_captured:true,
 exact_driver_exception:"RuntimeError: Genuine source/API-bound restoration inputs required",
 failure_export:I.failure_pin,driver_export:I.driver_pin,dependency_export:I.dependency_pin,
 mathematical_outcome:"UNCOMPILED_SETUP_FAILURE_ONLY"
};
const closed=[first,current];
const repair={
 name:"exact_requirements_status_repair1",donor_operations_commit:cfg.operations_commit,
 donor_source_manifest:I.donor_manifest_pin,source_program_changes:"Exactly two restorer scalar substitutions: the current requirements status discriminator and the produced import-pair receipt count. Coordinator changes only its dependent plan digest; workflow uses a distinct restoration-repair1 scope.",
 expected_requirements_status:requirements.status,source_api_review_pending_required:false,restoration_receipt_import_pairs:14,
 mathematical_source_unchanged:true,prior_target_compile_calls:0,prior_official_helper_calls:0,prior_actual_scopes:closed,
 known_coverage_gap:"Prior exact derivative and metadata reviews did not compare this consumed requirements status or the restorer's produced source_object_import_pairs literal with current fourteen-import data.",
 current_peer_required:true,Root_adoption_required:true,execution_authorized:false
};
for(const path of ["owned_decoder/binding_contract.json","original_intake_contract.json"]){
 changeJSON(path,x=>{x.branch=cfg.new_branch;x.workflow_path=cfg.new_workflow;x.current_scope=scope;x.prior_actual_scope=current;x.prior_actual_scopes=closed;x.prior_scope_not_reopened=true;});
}
changeJSON("plan.json",x=>{
 x.branch=cfg.new_branch;x.workflow_path=cfg.new_workflow;x.restorer_sha256=pin("restore_inputs.py").sha256;x.workflow_sha256=pin("workflow.yml.draft").sha256;
 x.owned_decoder_contract_sha256=pin("owned_decoder/binding_contract.json").sha256;
 x.restoration_repair=repair;x.current_scope=scope;x.prior_current_workflow_attempts=2;x.prior_current_target_compile_calls=0;x.prior_current_official_helper_calls=0;
});
patch("run_first_compile.py","PLAN_SHA = '"+I.donor_plan_pin.sha256+"'","PLAN_SHA = '"+pin("plan.json").sha256+"'",1);
for(const path of ["activation_dispatch_contract.json","metadata/named_dispatch_fields.json"]){
 changeJSON(path,x=>{
  if("branch"in x)x.branch=cfg.new_branch;if("workflow_path"in x)x.workflow_path=cfg.new_workflow;
  x.current_scope=scope;x.prior_actual_scopes_closed=true;
  for(const b of x.bindings){if(b.path==="source_manifest.json"){b.identity=null;b.binding="RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED";}else if(texts[b.path]!==undefined)b.identity=pin(b.path);}
 });
}
for(const path of ["source_only_boundary.json","scope_and_acceptance_contract.json"]){
 changeJSON(path,x=>{x.current_scope=scope;x.prior_actual_scope=current;x.prior_actual_scopes=closed;x.current_operations_parent=cfg.operations_commit;x.branch=cfg.new_branch;x.workflow_path=cfg.new_workflow;x.restoration_repair=repair.name;x.prior_target_compile_calls=0;});
}
changeJSON("metadata/source_only_custody.json",x=>{x.all_structural32_actual_values_scope="CURRENT_RESTORATION_REPAIR1_ONLY";x.prior_actual_scope=current;x.prior_actual_scopes=closed;});
changeJSON("metadata/current_construction_config.json",x=>{
 x.branch=cfg.new_branch;x.workflow_path=cfg.new_workflow;x.current_restoration_repair=repair;
 x.historical_template_dependency_counts={currently_FULL_dependencies:x.currently_FULL_dependencies,pending_FULL_dependencies:x.pending_FULL_dependencies,meaning:"Retained values from the earlier pending-input template; current accepted operational rows already bound 14 FULL imports and zero pending imports."};
 x.currently_FULL_dependencies=14;x.pending_FULL_dependencies=0;
});
changeJSON("metadata/current_validation_adoption.json",x=>{
 x.schema="p196.structural32.restoration_repair1.validation_adoption.v1";
 x.historical_preflight_adoption={path:"history/before_restoration_repair1/metadata/current_validation_adoption.json",...H.pinText(old["metadata/current_validation_adoption.json"])};
 x.prior_accepted_operations=I.prior_review;x.actual_failures=closed;
 x.missed_current_discriminators=["restorer requirements status","produced restoration receipt import-pair count"];
 x.prior_passes_not_a_claim_of_complete_future_runtime_success=true;x.current_comparison_source="validation/check_restoration_repair1_discriminators.js";
 x.current_outer_comparison_source="validation/check_restoration_repair1_outer_controls.js";x.current_outer_comparison_result="validation/restoration_repair1_outer_controls.json";
});
texts["metadata/restoration_repair1_closed_scopes.json"]=j({schema:"p196.structural32.restoration_repair1.closed_scopes.v1",prior_actual_scopes:closed,total_old_original_requests:2,total_old_decoder_invocations:2,total_old_archive_requests:0,total_old_target_compile_calls:0,total_old_official_calls:0,all_permanently_closed:true,new_actual_source_commit:null,new_actual_run_id:null,new_actual_job_id:null,execution_authorized:false,P196:"UNRESOLVED"});
texts["metadata/restoration_repair1_diagnosis.json"]=I.finding_raw;
texts["metadata/restoration_repair1_contract.json"]=j(repair);
texts["README.md"]="# Structural32 restoration-repair1 inert packet\n\nThe exact 9,311-byte mathematical source remains unchanged. Fourteen accepted imports form a fifteen-module target closure. The new source scope retains one target compile, one same-object kernel replay 和 a fresh audit of seven endpoints, each bounded to 60 seconds, with 8 GiB, one thread, stack 262144 和 fatal warnings.\n\nThe prior preflight attempt failed before restoration. The second attempt reached the restoration driver 和 rejected a stale Core-only status literal before any target compile. This packet changes that one strict expected status to the actual Core-plus-Generic16-FULL status 和 corrects the produced import-pair receipt count from 13 to 14. The pending-API flag remains strictly false. No guard is waived.\n\nBoth prior originals 和 decoders remain permanently closed. The current branch/workflow are distinct restoration-repair1 names. Current actual tuple/object/receipt slots remain null. Root owns independent source adoption, future reservation, activation 和 original intake. Source publication grants no execution authorization.\n\nPrevious exact derivative comparisons remain preserved. New static discriminator coverage binds the current restorer, installer, dependency guard, coordinator 和 compile helper to their consumed statuses, schemas, counts, direct imports, source/API selectors 和 operative hashes. It does not claim an actual target compile or future success.\n";
for(const[path,raw]of Object.entries(texts)){
 if(old[path]!==undefined&&raw!==old[path])deltas.push({path,before:H.pinText(old[path]),after:H.pinText(raw),kind:/\.py$|\.draft$/.test(path)?"exact_source_patch":"current_metadata_binding"});
}
return{schema:"p196.structural32.restoration_repair1.core_constructor_result.v1",texts,deltas,exact_source_operations:ops,closed_scopes:closed,repair,source_calls:0,compiler_calls:0,kernel_calls:0,decoder_calls:0,original_calls:0,ref_calls:0,execution_authorized:false};
}