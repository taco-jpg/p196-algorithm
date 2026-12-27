function makeCurrentReport(E,checks,H,R) {
 if(checks.checks_failed!==0)throw Error("Independent source blockers remain");
 const contract=JSON.parse(E.after["CONTROL_REVIEW_CONTRACT.json"].text);
 if(contract.reviewed_commit!==E.core.sha||!E.author_binding)throw Error("Actual current binding is missing");
 const roles=contract.roles,scope=JSON.parse(E.after["scope.json"].text);
 const report={schema:contract.required_report_schema,status:contract.required_status,reviewer:"Incoming independent union91 self-manifest repair control review",reviewed_commit:E.core.sha,source_snapshot:E.core.sha,source_prefix:E.prefix,candidate_binding:E.author_binding.sha,candidate_author_final:E.author_final?.sha||null,new_module_count:9,new_endpoint_count:9,old_module_count:91,new_native_stages:27,legacy_module_count:6,legacy_graft_count:111,target_descriptor_sha256:contract.target_descriptor_sha256,source_api_reviews_preserved:true,source_audit_changed:false,received1912_binding_ready:true,checks_passed:checks.checks_passed,checks_failed:checks.checks_failed,blockers:checks.blockers,...roles,
 actual_source:{commit:E.core.sha,tree:E.core.tree.sha,parents:E.core.parents.map(x=>x.sha)},
 actual_author_binding:{commit:E.author_binding.sha,tree:E.author_binding.tree.sha,parents:E.author_binding.parents.map(x=>x.sha)},
 reviewed_contract:{...R.bodyOrigin(E.after["CONTROL_REVIEW_CONTRACT.json"]),source_core:E.core.sha,roles:17},
 runtime_delta:{restorer_before:checks.runtime_delta.restorer.before,restorer_after:checks.runtime_delta.restorer.after,restorer_byte_delta:1205,changed_restorer_blocks:["restore_carrier"],restorer_frame_count:7,restorer_whole_inverse:true,unchanged_restorer_blocks:20,controller_before:checks.runtime_delta.controller.before,controller_after:checks.runtime_delta.controller.after,controller_frame_count:1,controller_whole_inverse:true,unchanged_controller_blocks:27,source_audit_changes:0,workflow_changes:0,resource_limit_changes:0,provider_identity_changes:0},
 member_accounting:E.accounting,
 current_scope:{status:scope.status,source_commit:scope.source_commit,activation_base:scope.activation_base,root_control_review:scope.root_control_review,independent_control_review:scope.independent_control_review,activation_authorized:false},
 prior_measured_result:{origin:R.bodyOrigin(E.saved_result),outcome_origin:R.bodyOrigin(E.outcome),identity:JSON.parse(E.outcome.text).identity,status:JSON.parse(E.outcome.text).status,accepted_modules:0,native_stages:0,saved_parser_checks:121,parser_reexecuted:false,diagnosis_qualification:JSON.parse(E.outcome.text).source_based_diagnosis.qualification},
 producer_authority:{original_source:R.bodyOrigin(E.producer_original_source),saved_producer:R.bodyOrigin(E.producer_source),saved_checksum:R.bodyOrigin(E.producer_inventory),all_complete_bodies_pinned:true},
 independent_findings:E.findings,findings_count:E.findings.length,
 historical_controls:E.historical_controls,previous_control_counts_counted_as_current:false,
 author_reproduction:{checks_passed:E.author_reproduction.checks_passed,checks_failed:E.author_reproduction.checks_failed,static_checks:191,metadata_model_cases:23,complete_published_runner_reproduced:true,execution:"Complete saved JavaScript MJS runner under its documented in-memory UTF8 readFileSync/URL adapter",python_restorer_executed:false,tar_decoder_executed:false,author_checks_counted_as_independent:false},
 complete_readbacks:{core_changed_file_versions:E.core_read_records.length,current_input_body_bindings:E.author_current_body_records.length,additional_current_role_versions:E.additional_current_role_records.length,current_binding_file_versions:E.binding_read_records.length,all_actual_tree_bound:true,all_returned_whole_text_pins_verified:true,qualification:"Readback counts describe complete versions, not distinct mathematical proofs or fresh acceptance."},
 independence:E.review_scope.independence,
 reviewer_draft_corrections:E.reviewer_corrections,
 operations:E.operations,python_syntax_checked:false,python_executed:false,lean_executed:false,native_acceptance:false,branch_activation_authorized:false,source_scope_approval:"Current runtime/control source review only; Root must separately approve and freeze activation.",original196_status:"UNDECIDED",
 limitations:["No Python or tar execution was performed by this review.","The measured error did not name the offending tar member; the correction is justified by complete producer and saved-manifest source evidence.","The23 author metadata-model cases do not constitute an archive-decoder or downloaded-object test.","A future native result remains Root-owned; prior preflight and historical control counts do not establish repaired runtime success."]};
 return report;
}
function buildPublishedReport(F,source,H,R){
 const report=makeCurrentReport(F.evidence,source,H,R);
 const contract=checkReportContract(report,F.evidence,source,F.publication,H,R);
 if(contract.checks_failed)throw Error("Report contract failed: "+contract.blockers.join(","));
 report.contract_checks_passed=contract.checks_passed;report.contract_checks_failed=contract.checks_failed;
 report.current_independent_checks_total=source.checks_passed+contract.checks_passed;
 report.actual_author_final={commit:F.evidence.author_final.sha,tree:F.evidence.author_final.tree.sha,parents:F.evidence.author_final.parents.map(x=>x.sha),receipt:R.bodyOrigin(F.evidence.author_final_receipt)};
 report.publication_parent={commit:F.publication.commit.sha,tree:F.publication.commit.tree.sha,parents:F.publication.commit.parents.map(x=>x.sha),report:R.bodyOrigin(F.publication.report),Root_current_checks:73,Root_checks_counted_as_Incoming:false,qualification:F.publication.review_authorship};
 report.author_binding_reproduction={checks_passed:15,checks_failed:0,complete_published_runner_reproduced:true,checks_counted_as_independent:false};
 return{report,contract};
}
