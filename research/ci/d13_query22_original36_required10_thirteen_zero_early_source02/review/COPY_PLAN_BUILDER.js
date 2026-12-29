function buildRequired10CopyPlan(old,input,config,env){
 const clone=x=>JSON.parse(JSON.stringify(x)),p=clone(old),g=input.new_copy_group.body;
 p.schema="p196.original36-required10-thirteen-zero-early-source02-copy-plan.v1";
 p.context=clone(config.selected_context);p.actual_basis=clone(config.canonical_context);
 p.baseline_copy_plan=clone(env.baseline_copy_plan);
 p.previous_remaining16_source03_copy_plan=clone(env.baseline_copy_plan);
 p.previous_remaining16_source03_qualification=old.qualification;
 p.previous_remaining16_source03_original_hosted_custody=clone(old.original_hosted_custody);
 p.previous_remaining16_source03_newly_added_hosted_prefix=clone(old.newly_added_hosted_prefix);
 p.accepted_after322_groups.push(clone(g));
 for(const name of g.modules){if(p.additional_modules.includes(name)||p.selected_modules.includes(name))throw Error("admitted singleton collision");p.additional_modules.push(name);p.selected_modules.push(name);}
 p.selected_hosted_dual_copy=clone(env.dual);p.selected_hosted_adjacent_copy=clone(env.adjacent);
 p.counts=clone(env.counts);p.native_targets=clone(input.metadata.TARGET_SPEC.current.body.source_order);
 p.newly_added_hosted_prefix=clone(g.modules);
 p.original_hosted_custody={...clone(config.closed_previous_attempt),status:"ROOT_ADMITTED_ORIGINAL16_PREFIX1",root_admission:clone(config.root_admission),original_group:clone(input.new_copy_group.pin),original_target_count:16,original_endpoint_audits:21,accepted_modules:clone(g.modules),accepted_endpoint_audits:2,all_slots_closed:true};
 p.original_fresh16_inputs_dispatch=clone(env.original16_dispatch);
 p.all438_prior_selected_records_preserved=true;
 p.root_remaining16_prefix1_admission=clone(config.root_admission);
 p.complete_previous_runtime_context=clone(config.base438_context);
 p.current_selected_modules_authority=clone(config.selected_context);
 p.required10_source_records=clone(input.metadata.SOURCE_RECORDS.current.pin);
 p.required10_staged_files=clone(input.metadata.STAGED_FILES.current.pin);
 p.qualification="Copy-only selected439/canonical436 equals immutable438/435 plus the exact admitted original16 target0. Preserve all41 old hosted groups, all438 old module/file records, both local and both selective hosted routes. The new group keeps the historical16/21 helper/envelope. Only10 unfinished original36-required sources and12 audits are current; accepted ThirteenOne and5 unrelated drafts are outside compilation.";
 p.current_program_peer=clone(env.program_peer);
 p.minimum_descriptor=clone(config.minimum_descriptor);p.minimum_admission_update=clone(config.minimum_admission_update);
 return p;
}