function historyContinuationBudget(controller,base,providers,catalog,policy,copyPolicy,probe){
 const b=JSON.parse(JSON.stringify(base));
 b.schema="ORIGINAL196_HELD_HISTORY_CLOSURE_MINIMAL3_FINITE_BUDGET_V1";
 b.controller=controller;b.source_count=2;b.copy_count=3;b.archive_donors=0;b.selected_edges=catalog.selected_target_dependencies;
 b.continued_target_indices=[1];b.fresh_target_indices=[2];b.original_evidence_policy=policy;
 const originalPins=[...Object.values(copyPolicy.pins),...Object.values(policy.pins)];
 const uniqueOriginal=[...new Map(originalPins.map(p=>[p.git_blob,p])).values()];
 if(uniqueOriginal.length!==26)throw Error("Exact original metadata union differs");
 b.immutable_GETs={source_catalog:1,provider_catalog:1,copy_authorities:4,standard_catalog:1,nonproject_probe_sources:2,copied_sources:3,copied_payloads:3,accepted_mod11_and_original_zero_entry_texts:26,shared_original_provider_and_receipt_inputs:2,total:41,
  qualification:"The original14 mod11 copy texts and original14 zero-entry texts share exact provider8f198 and accepted receipt48ecd. Original controllers are cached by full bytes; JSON inputs use the immutable cache. Two literal legacy plus one original FULL PASS source/object pairs are hydrated."};
 b.original_metadata_inventory=uniqueOriginal;
 b.actual_run_metadata_GETs={run:1,activation_commit:1,preflight_live_owner:1,actual_jobs:1,total:4};
 b.binding_wait_GETs={normal_owner:1,normal_contents:2,normal_creation_commits:2,normal_total:5,maximum_owner:20,maximum_contents:40,maximum_creation_commits:2,maximum_total:62};
 b.continuation_preflight_GETs={preserved_original_history_contents:1,current_absence_paths:2,total:3};
 b.entered_target_GETs={continued_history_owner_original_contents_current_contents_commit:4,fresh_closure_owner_contents_commit:3,per_continuation_stage_owner_original_contents_current_contents_commit:4,maximum_continuation_stages:3,maximum_total:19};
 const calc=(entered,historyStages)=>{const count=entered.filter(Boolean).length,artifacts=3+2*count,entryGETs=(entered[0]?4+4*historyStages:0)+(entered[1]?3:0);return{normal_GETs:41+4+3+5+entryGETs+artifacts,conservative_GETs:41+4+3+62+entryGETs+3*artifacts,controller_artifacts:artifacts};};
 b.outcome_masks=Array.from({length:4},(_,mask)=>{const pass_choices=[Boolean(mask&1),Boolean(mask&2)],entered=[true,Boolean(mask&1)],effective_passes=[pass_choices[0],pass_choices[0]&&pass_choices[1]],v=calc(entered,3);return{mask,pass_choices,entered,effective_passes,entries:entered.filter(Boolean).length,project_native_processes_maximum:entered.filter(Boolean).length*3,controller_artifacts_maximum:v.controller_artifacts,normal_GETs:v.normal_GETs,conservative_GETs:v.conservative_GETs};});
 const meaning=["compile_rejected","checker_rejected","audit_rejected","full_PASS"];
 b.stage_patterns=Array.from({length:16},(_,pattern)=>{const stages=[pattern%4,Math.floor(pattern/4)],entered=[true,stages[0]===3],processes=Math.min(stages[0]+1,3)+(entered[1]?Math.min(stages[1]+1,3):0),historyStages=Math.min(stages[0]+1,3),v=calc(entered,historyStages);return{pattern,stages,meaning,entered,effective_status:stages.map((s,i)=>entered[i]?["COMPILE_REJECTED","CHECKER_REJECTED","AUDIT_REJECTED","FULL_PASS"][s]:"UNENTERED_BLOCKED"),project_processes:processes,continuation_guard_stages:historyStages,controller_artifacts:v.controller_artifacts,normal_GETs:v.normal_GETs,conservative_GETs:v.conservative_GETs};});
 b.cutoff_prefixes=Array.from({length:3},(_,n)=>{const entered=[n>=1,n>=2],v=calc(entered,n>=1?3:0);return{entered:n,unentered:2-n,project_processes_maximum:n*3,controller_artifacts_maximum:v.controller_artifacts,normal_GETs:v.normal_GETs,conservative_GETs:v.conservative_GETs};});
 b.normal_all_PASS_GETs=79;b.conservative_all_entered_GETs=150;
 b.maximum_project_processes=6;b.probe_processes=2;b.private_probe_no_project_credit=true;
 b.continuation_guard_budget={per_stage_metadata_seconds:60,maximum_stages:3,maximum_total_seconds:180,existing_post_entry_metadata_reserve_seconds:240,entry_cutoff_rechecked_after_initial_authority_reads:true};
 const pairs=[...providers.accepted_pairs,...providers.compiled_proof_providers];
 b.transport_payloads={...base.transport_payloads,largest_RAW_GIT_bytes:Math.max(...pairs.filter(p=>p.transport.kind==="RAW_GIT").map(p=>p.object.bytes)),total_source_bytes:pairs.reduce((n,p)=>n+p.source.bytes,0),total_payload_bytes:pairs.reduce((n,p)=>n+p.transport.payload.bytes,0),total_exact_decoded_object_bytes:pairs.reduce((n,p)=>n+p.object.bytes,0)};
 b.qualification="Exact held9a first continuation then fresh52ce, with two literal legacy providers plus the accepted mod11 original FULL PASS object. Four masks/sixteen stage patterns/three cutoff prefixes include the continuation on target1 and dependent fresh target2. All existing time/memory/thread, denial, once-only and artifact caps remain fixed. The original14+14 evidence union is26 exact cached texts. No original log endpoint, accepted proof rebuild or artifact archive acquisition is used.";
 return b;
}
