"use strict";
function continueProfile16Metadata(I,U){
 const checks=[],C=(id,p)=>checks.push({id,status:p?"PASS":"FAIL"}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),A=I.cohort,S=I.scope,T=I.inventory.types;
 C("exact_initial_failed_assertions",I.initial.checks_failed===3&&eq(I.initial.blockers,["fixed_two_targets_six_stages",...I.expected.map(t=>"full_public_type:"+t.endpoints[0])]));
 C("fixed_actual_counts",S.targets.length===2&&S.new_module_count===2&&S.new_endpoint_count===2&&S.new_native_stages===6&&A.native_processes===6&&A.strict_compilations===2&&A.official_same_object_replays===2&&I.result.native_stage_count===6);
 C("optional_cohort_audit_counter_absent",!Object.prototype.hasOwnProperty.call(A,"imported_audit_processes"));
 const auditStages=I.stages.filter(x=>x.receipt.kind==="audit");
 C("two_genuine_original_audits",auditStages.length===2&&eq(auditStages.map(x=>x.path),["stages/01-audit.json","stages/02-audit.json"])&&auditStages.every(x=>x.receipt.status==="PASS"&&x.receipt.returncode===0));
 C("six_original_phase_schedule",eq(I.stages.map(x=>x.receipt.kind),["compile","replay","audit","compile","replay","audit"]));
 C("actual_inventory_is_two_entry_array",Array.isArray(T)&&T.length===2&&I.inventory.endpoint_count===2);
 for(const t of I.expected){
  const endpoint=t.endpoints[0],matches=T.filter(x=>x.endpoint===endpoint),entry=matches[0],actual=I.extracted[endpoint];
  C("unique_actual_inventory_endpoint:"+endpoint,matches.length===1&&entry.module===t.module&&entry.name===endpoint.split(".").pop());
  C("inventory_complete_public_type:"+endpoint,!!entry&&entry.full_public_type===actual.source&&actual.source===t.full_public_types[endpoint]&&actual.source_review===actual.source);
  C("inventory_complete_expanded_type:"+endpoint,!!entry&&entry.full_expanded_type===actual.audit&&actual.audit===actual.source&&actual.review_audit===actual.source);
  C("inventory_exact_type_size:"+endpoint,!!entry&&entry.full_type_utf8_bytes===U.utf8encode(actual.source).length&&entry.byte_exact_full_type_match===true);
 }
 const failed=checks.filter(x=>x.status!=="PASS");
 return{schema:"p196-profile16-original-metadata-layout-continuation-v1",status:failed.length?"FAILED":"GENUINE_ORIGINAL_COUNTER_AND_TYPE_LAYOUT_BOUND",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.id),scope:"Only the absent optional cohort audit counter and the actual endpoint-indexed array inventory are bound. No original receipt, source, audit or type is edited.",core_validator_reexecutions:0,member_reinflations:0,original_artifact_requests:0,native_calls:0};
}
