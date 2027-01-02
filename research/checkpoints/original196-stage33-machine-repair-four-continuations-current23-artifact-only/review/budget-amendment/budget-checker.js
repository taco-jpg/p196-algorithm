function checkMixedBudgetAmendment(input, identityOf, exactMetadataDelta) {
  const checks = [];
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const ok = (topic,name,condition) => checks.push({topic,name,passed:!!condition});
  const oldController = input.old_controller.text;
  const controller = input.controller.text;
  const oldM = JSON.parse(input.old_manifest.text), M = JSON.parse(input.manifest.text);
  const oldB = JSON.parse(input.old_budget.text), B = JSON.parse(input.budget.text);
  const oldP = JSON.parse(input.old_protocol.text), P = JSON.parse(input.protocol.text);
  const D = JSON.parse(input.controller_delta.text);
  const clone = x => JSON.parse(JSON.stringify(x));
  for (const name of ["old_controller","controller","old_manifest","manifest","old_budget","budget","old_protocol","protocol","controller_delta","metadata_delta"]) {
    ok("identities", name, eq(identityOf(input[name].text),input[name].identity));
  }
  const before = "    target_reserve = 3 * 1200 + 2 * upload + 120 + 120\n";
  const after = "    target_reserve = 3 * 1200 + 2 * upload + 120 + 120 + 3 * 120\n";
  const at = oldController.indexOf(before);
  ok("exact_delta","unique_original_span",at>=0 && oldController.split(before).length===2);
  ok("exact_delta","unique_selected_span",controller.split(after).length===2);
  ok("exact_delta","whole_forward",oldController.replace(before,after)===controller);
  ok("exact_delta","whole_inverse",controller.replace(after,before)===oldController);
  ok("exact_delta","single_span",D.span_count===1 && D.spans.length===1);
  const s = D.spans[0];
  ok("exact_delta","span_exact",eq(s,{label:"configure_deadline.target_reserve",old_start:at,old_end:at+before.length,new_start:at,new_end:at+after.length,before,after}));
  ok("exact_delta","original_identity",eq(D.original,input.old_controller.identity));
  ok("exact_delta","selected_identity",eq(D.selected,input.controller.identity));
  const funcs = text => {
    const all=[...text.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)], out={};
    for(let i=0;i<all.length;i++)out[all[i][1]]=text.slice(all[i].index,i+1<all.length?all[i+1].index:text.length);
    return out;
  };
  const oldF=funcs(oldController), newF=funcs(controller);
  ok("functions","identical_name_order",eq(Object.keys(oldF),Object.keys(newF)));
  for(const [name,text] of Object.entries(oldF))
    ok("functions",name,name==="configure_deadline" ? text.replace(before,after)===newF[name] : text===newF[name]);
  ok("guards","three_live_guard_calls",(newF.check_target.match(/revalidate_continuation_before_process\(/g)||[]).length===3);
  ok("guards","actual_guard_policy_60",M.zero_entry_continuation_policy.per_native_guard_metadata_seconds===60);
  ok("guards","same_zero_entry_policy",eq(M.zero_entry_continuation_policy,oldM.zero_entry_continuation_policy));
  ok("guards","same_reservation_and_readbacks",newF.reserve_original===oldF.reserve_original);
  ok("guards","same_entry_gate",newF.require_entry_budget===oldF.require_entry_budget);
  ok("joins","controller_in_manifest",eq(M.controller_identity,input.controller.identity));
  ok("joins","budget_in_manifest",eq(M.review_evidence.static_budget,input.budget.identity));
  ok("joins","controller_in_protocol",eq(P.controller,input.controller.identity));
  ok("joins","manifest_in_protocol",eq(P.prepared_manifest,input.manifest.identity));
  ok("joins","budget_in_protocol",eq(P.bounds,input.budget.identity));
  const restoredM=clone(M);
  restoredM.controller_identity=oldM.controller_identity;
  restoredM.review_evidence.static_budget=oldM.review_evidence.static_budget;
  restoredM.execution_budget.qualification=oldM.execution_budget.qualification;
  ok("metadata","only_three_manifest_fields",eq(restoredM,oldM));
  const restoredP=clone(P);
  restoredP.controller=oldP.controller;
  restoredP.prepared_manifest=oldP.prepared_manifest;
  restoredP.bounds=oldP.bounds;
  restoredP.stages[0].action=oldP.stages[0].action;
  ok("metadata","only_four_protocol_fields",eq(restoredP,oldP));
  const restoredB=clone(B); delete restoredB.wall_entry_reserve;
  ok("metadata","only_budget_allocation_added",eq(restoredB,oldB));
  const md = JSON.parse(input.metadata_delta.text);
  ok("metadata","three_metadata_deltas",md.deltas.length===3 && eq(md.deltas.map(x=>x.label),["budget","prepared_manifest","protocol"]));
  const pairs={budget:["old_budget","budget"],prepared_manifest:["old_manifest","manifest"],protocol:["old_protocol","protocol"]};
  for(const d of md.deltas){
    ok("metadata",d.label+"_stored_inverse",d.forward_exact===true&&d.inverse_exact===true);
    const names=pairs[d.label], recomputed=exactMetadataDelta(input[names[0]],input[names[1]],d.label);
    ok("metadata",d.label+"_recomputed_full_delta",eq(d,recomputed)&&recomputed.forward_exact&&recomputed.inverse_exact);
  }
  const a=B.wall_entry_reserve, upload=M.preservation.transport_seconds+110;
  ok("arithmetic","upload710",upload===710&&a.upload_seconds===upload);
  ok("arithmetic","three_native1200",a.native_processes_reserved===3&&a.per_native_process_seconds===1200);
  ok("arithmetic","two_transports",a.preservation_transports_reserved===2);
  ok("arithmetic","inherited240_reserved",a.original_metadata_reserve_seconds===120+120);
  ok("arithmetic","three_separate_guard_reserves",a.continuation_guard_count===3&&a.reserve_per_continuation_guard_seconds===120&&a.added_guard_reserve_seconds===360);
  ok("arithmetic","actual_guard60_unchanged",a.actual_continuation_guard_limit_seconds===60&&a.reserve_per_continuation_guard_seconds>=a.actual_continuation_guard_limit_seconds);
  ok("arithmetic","old_target5260",a.old_target_reserve_seconds===3*1200+2*upload+120+120&&a.old_target_reserve_seconds===5260);
  ok("arithmetic","target5620",a.target_reserve_seconds===3*1200+2*upload+120+120+3*120&&a.target_reserve_seconds===5620);
  ok("arithmetic","final1010",a.final_reserve_seconds===upload+300&&a.final_reserve_seconds===1010);
  ok("arithmetic","new_cutoff13170",a.entry_cutoff_seconds_from_job_start===M.cohort_budget_seconds-a.target_reserve_seconds-a.final_reserve_seconds&&a.entry_cutoff_seconds_from_job_start===13170);
  ok("arithmetic","old_cutoff13530",a.old_entry_cutoff_seconds_from_job_start===M.cohort_budget_seconds-a.old_target_reserve_seconds-a.final_reserve_seconds&&a.old_entry_cutoff_seconds_from_job_start===13530);
  ok("arithmetic","earlier_by360",a.old_entry_cutoff_seconds_from_job_start-a.entry_cutoff_seconds_from_job_start===360&&a.earlier_cutoff_seconds===360);
  ok("arithmetic","no_cap_increase",M.cohort_budget_seconds===19800&&M.job_timeout_seconds===21600&&a.all_resource_and_request_caps_unchanged===true);
  ok("arithmetic","same_cutoff_for_all_targets",a.applies_conservatively_to_fresh_and_continued_targets===true);
  for(const k of ["source_catalog","provider_catalog","runtime","checker","limits","maximum_artifacts","preservation","cohort_budget_seconds","job_timeout_seconds","source_selection","unentered_original_admissions","root_binding_policy","root_binding_details","activation_policy","read_only_route","artifact_accounting","provider_policy","workflow_identity","launcher_identity","action_identity"])
    ok("unchanged_scope",k,eq(M[k],oldM[k]));
  ok("unchanged_scope","same_prepared_status",M.status===oldM.status && /PREPARED/.test(M.status));
  ok("unchanged_scope","zero_native_actions",M.preparation.native_processes===0&&M.preparation.ref_mutations===0&&M.preparation.source_entry_claims===0);
  return {schema:"P196_STAGE33_MIXED23_BUDGET_AMENDMENT_CHECKS_V1",checks,count:checks.length,failed:checks.filter(x=>!x.passed),unchanged_function_count:Object.keys(oldF).length-1,changed_function:"configure_deadline",inherited_base_reports:{comparisons:1251,typed_negatives:122,qualification:"Reused exact original six reports; this amendment independently checks the complete one-line inverse and derived joins."},qualification:"Pure JavaScript text and arithmetic verification. No Python/controller/native execution, source binding, endpoint access or ref mutation."};
}