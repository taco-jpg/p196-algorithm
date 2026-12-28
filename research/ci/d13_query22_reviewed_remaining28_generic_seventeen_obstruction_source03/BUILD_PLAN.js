function buildRemaining28Source03Plan(before,input){
 const cp=x=>JSON.parse(JSON.stringify(x)),p=cp(before),cfg=input.config;
 p.schema="p196.reviewed-remaining28-obstruction-source03-native-plan.v1";
 p.status="FROZEN28_TARGETS41_AUDITS_SOURCE03_CURRENT_CALLER_AND_ROOT_ACTIVATION_PENDING";
 for(const k of["package","branch","workflow_path","output_prefix","report_prefix","parent","parent_tree","copy_operation_id","adjacent_copy_operation_id"])p[k]=cfg[k];
 p.guard_label_only=cfg.guard;
 p.historical_source02_plan=cp(input.baseline_plan);p.historical_source02_baseline=cp(before.baseline);p.historical_source02_scope=before.scope;p.historical_source02_source_repair=cp(before.source_repair);
 p.baseline=cp(input.baseline);p.counts.old_public_pins=input.old_public_count;
 p.frozen_inventory=cp(input.source_inventory);p.source_inventory=cp(input.source_inventory);p.source_records=cp(input.source_records);p.source_recipe=cp(input.source_recipe);p.target_spec=cp(input.target_spec);p.closure=cp(input.closure);p.staged_file_map=cp(input.staged_file_map);
 p.copy_plan=cp(input.copy_plan);p.copy_plan_delta=cp(input.copy_plan_delta);p.selected_hosted_dual_copy=cp(input.dual);p.selected_hosted_adjacent_copy=cp(input.adjacent);
 p.controls=cp(input.controls);p.controller_delta=cp(input.program_deltas.gate);p.dual_helper_delta=cp(input.program_deltas.selected_hosted_helper);p.wrapper_delta=cp(input.program_deltas.wrapper);
 p.closed_original_outcome=cp(input.closed_handoff);
 p.historical_source02_publication_labels={reporter_actual_helper_sha256:before.publication.reporter_actual_helper_sha256,helper_count_assertion:before.publication.helper_count_assertion,report_count_assertion:before.publication.report_count_assertion,qualification:"Previously qualified inert inherited labels are retained here; current declarative labels below now match the literal reviewed helper/report controls."};
 p.publication.helper=cp(input.controls.publication_helper);p.publication.preflight=cp(input.controls.publication_preflight);p.publication.reporter_actual_helper_sha256=input.controls.publication_helper.sha256;p.publication.helper_count_assertion=41;p.publication.report_count_assertion=41;
 p.source_repair=cp(input.source_repair);p.source_repair.source_records=cp(input.source_records);
 p.current_program_input=cp(input.program_input);p.current_author_program_checks=cp(input.author_checks);p.current_program_review_request=cp(input.program_request);p.current_independent_controls_peer=cp(input.program_peer);p.staged_program_review=cp(input.program_peer);
 p.checkout=cp(input.checkout);
 p.scope="Exactly the same 28 targets and 41 audits after the zero-credit SOURCE02 failure. Only GenericSeventeenObstruction SOURCE03 changes; 27 later records and every raw audit selector stay literal. Accepted426/canonical423, all 39 accepted groups, accepted proof reuse and strict limits remain unchanged. Fresh exact branch/guard requires Root admission and sole activation. No accepted proof is recompiled, replayed or audited.";
 p.current_baseline_runtime_binding=cp(input.baseline_runtime_binding);
 p.current_qualification="Zero-credit SOURCE02 continuation: all old originals permanently CLOSED1/0/0, no new accepted group or context transition. Current operative status remains PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT. Historical schema labels and all predecessor qualifications remain preserved.";
 p.closed_source02_zero_credit=cp(input.closed_binding);p.root_source02_zero_credit_adoption=cp(input.zero_credit_adoption);
 p.current_program_correction={status:"NO_PROGRAM_DEFECT_REPAIR",source_changes:1,program_regions:26,scope:"Fresh identities, source0 hash and actual current helper/inventory joins only; all protected executable functions remain literal."};
 p.operations={original:0,helper:0,decoder:0,compiler:0,replay:0,audit:0,ref:0};
 return p;
}
