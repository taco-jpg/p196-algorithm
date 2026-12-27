function(Q,S,H,U,sources) {
 const {clone,json,put,alias}=U;
 const pins={};for(const[name,text]of Object.entries(sources))pins[name]=put("metadata/report_literal_correction_0001/"+name,text);
 Q.repair_derivation_pin=json("metadata/report_literal_correction_0001/derivations.json",{
 schema:"p196-seeded-exact-report-output-correction-source-deltas-v1",predecessor:Q.predecessor_operations_commit,
 deltas:Q.repair_derivations,old_compiler_calls:0,new_compiler_calls:0});
 Q.derivations_pin=json("metadata/seeded_program_derivations.json",{
 schema:"p196-seeded-edge-trace-source-program-derivations-v1",historical_donor_commit:Q.constants.donor_commit,
 predecessor_operations_commit:Q.predecessor_operations_commit,derivations:Q.derivations,
 current_additive_source_delta:Q.repair_derivation_pin,forward_and_inverse_are_exact:true,source_program_invocations:0,
 official_helper_unchanged:Q.official_helper_pin});
 Q.repair_checks_pin=json("metadata/report_literal_correction_0001/checks.json",{
 schema:"p196-seeded-edge-trace-independent-finding-delta-checks-v1",records:Q.repair_checks,new_passes:Q.repair_checks.length,new_failures:0,
 prior_70_author_passes_retained_without_replay:true,prior_777_peer_derivative_passes_retained_without_replay:true,
 prior_1435_peer_data_passes_retained_without_replay:true,original_author_coverage_incomplete:true,subject_calls:0});
 Q.repair_notice_pin=json("metadata/report_literal_correction_0001/correction.json",{
 schema:"p196-seeded-edge-trace-source-correction-from-independent-review-v1",
 status:"SOURCE_CORRECTION_COMPLETE_PENDING_INDEPENDENT_DELTA_REVIEW",
 predecessor_commit:Q.predecessor_operations_commit,predecessor_status:"FAILED_SOURCE_ONLY_OPERATIONS_ATTEMPT_NEVER_ACTIVATED",
 published_independent_finding:Q.finding_pin,
 second_finding:{prior_manifest_rows:Q.report_initial_manifest_rows,current_identity:null,current_policy:"RUNTIME_BOUND_SELF_HASH_EXCLUDED"},
 previous_plan:S.plan_pin,current_plan:Q.plan_pin,previous_coordinator:S.coordinator_pin,current_coordinator:Q.coordinator_pin,
 current_delta:Q.repair_derivation_pin,current_checks:Q.repair_checks_pin,summary:Q.repair_summary,
 accepted_Lean_and_all_import_bytes_unchanged:true,Root_activation_absent:true,subject_calls:0,original_calls:0,
 decoder_invocations:0,proof_calls:0,activation_calls:0,P196:"UNRESOLVED"});
 Q.repair_construct_pin=json("metadata/report_literal_correction_0001/construction_contract.json",{
 schema:"p196-seeded-edge-trace-corrected-source-construction-chain-v1",
 historical_constructor_contract:S.construction_pin,current_correction:Q.repair_notice_pin,
 exact_current_data_constructor_sources:pins,data_constructor_stage_A_invocations:1,data_constructor_stage_B_invocations:1,
 subject_program_invocations:0,old_validator_calls:0,old_checks_replayed:0,accepted_sources_rewritten:false});
 for(const path of ["source_manifest.json","review_request.json","owned_decoder/review_request.json"])
 alias("history/reviewed_source_attempt_a754/"+path,S.mapping[path]);
 const manifest=clone(S.manifest);
 manifest.source_derivations=Q.derivations_pin;manifest.consumer_path_coverage=Q.coverage_pin;
 manifest.historical_author_checks=S.checks_pin;manifest.current_author_checks=Q.repair_checks_pin;
 manifest.historical_construction_contract=S.construction_pin;manifest.construction_contract=Q.repair_construct_pin;
 manifest.current_independent_findings_correction=Q.repair_notice_pin;
 manifest.historical_author_coverage_boundary="Earlier author PASS records remain exact. Independent review found two uncovered issues; only those issues and their dependent pins are corrected here.";
 manifest.files=Object.values(Q.mapping).filter(x=>!["source_manifest.json","review_request.json","owned_decoder/review_request.json"].includes(x.path))
 .sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 Q.manifest=manifest;Q.manifest_pin=json("source_manifest.json",manifest);
 const review=clone(S.review);
 review.parent_commit=Q.repair_parent_commit;review.parent_tree=Q.repair_base_tree;
 review.plan=Q.plan_pin;review.source_manifest=Q.manifest_pin;
 review.required_review_fields.plan_sha256=Q.plan_pin.sha256;
 review.required_review_fields.coordinator_sha256=Q.coordinator_pin.sha256;
 review.required_review_fields.source_manifest_sha256=Q.manifest_pin.sha256;
 review.source_derivations=Q.derivations_pin;review.current_consumer_path_coverage=Q.coverage_pin;
 review.historical_author_checks=S.checks_pin;review.author_current_checks=Q.repair_checks_pin;
 review.predecessor_operations_commit=Q.predecessor_operations_commit;
 review.current_independent_findings_correction=Q.repair_notice_pin;
 review.review_scope.unshift("Preserve prior independent comparisons without replay. Check only the report import-count literal 40, the three runtime-bound/null manifest coverage identities, and changed dependent fields.");
 review.new_metadata_validation_summary={current_delta_passes:Q.repair_checks.length,current_delta_failures:0,
 historical_author_passes:70,historical_resolved_author_failure:1,independent_findings_corrected:2,
 old_comparisons_replayed:0,subject_or_source_program_invocations:0};
 Q.review=review;Q.review_fields=review.required_review_fields;Q.request_pin=json("review_request.json",review);
 const decoder=JSON.parse(S.bodies[S.mapping["owned_decoder/review_request.json"].git_blob]);
 decoder.plan=Q.plan_pin;decoder.source_manifest=Q.manifest_pin;
 decoder.required_current_bindings.plan_sha256=Q.plan_pin.sha256;
 decoder.required_current_bindings.source_manifest_sha256=Q.manifest_pin.sha256;
 decoder.current_operations_delta={predecessor:Q.predecessor_operations_commit,decoder_and_producer_sources_unchanged:true,correction:Q.repair_notice_pin};
 Q.decoder_request_pin=json("owned_decoder/review_request.json",decoder);
 Q.report_repair_stage="B_CORRECTED_PACKET_FROZEN_PENDING_PUBLICATION";
 return {summary:Q.repair_summary,paths:Object.keys(Q.mapping).length,manifest_rows:manifest.files.length,
 plan:Q.plan_pin,coordinator:Q.coordinator_pin,manifest:Q.manifest_pin,operations_request:Q.request_pin,
 decoder_request:Q.decoder_request_pin,source_delta:Q.repair_derivation_pin,delta_checks:Q.repair_checks_pin};
}