
function buildEightControlReport(I,S,Cfg){
const C=I.current_runtime,K=C.bound_contract;
return {schema:K.required_report_schema,status:K.required_status,reviewer:Cfg.reviewer,reviewed_commit:C.core_metadata.sha,
actual_source_tree:C.core_metadata.tree.sha,actual_author_binding:C.binding.commit,actual_author_final:C.author_final.metadata.sha,actual_receiving_commit:C.receiving_metadata.sha,actual_retirement_base:C.retirement_metadata.sha,
new_module_count:8,new_endpoint_count:8,old_module_count:93,new_native_stages:24,legacy_module_count:6,legacy_graft_count:111,target_descriptor_sha256:K.target_descriptor_sha256,
...K.required_literals,...K.roles,checks_passed:S.checks_passed,checks_failed:S.checks_failed,independent_current_checks:true,control_source_approval:true,native_acceptance:false,native_executions:0,activation_performed:false,
source_and_audit_status:"EXACT_EXISTING_GENUINE_REPORTS_PRESERVED_NATIVE_PENDING",
complete_text_version_bindings:Cfg.read_records.length,current_core_texts:155,current_binding_text_versions:10,current_author_receipts:1,complete_current_roles:24,findings:Cfg.findings,source_participation:Cfg.source_participation,review_method:Cfg.review_method,prior_failure_preserved:Cfg.prior_failure,
author_reproductions:{original_runtime:{checks:624,failed:0,boundary_models:38,generated_files:68,status:"HISTORICAL_BLOCKED_SNAPSHOT_STATIC_REPRODUCED"},original_binding:{checks:38,failed:0,status:"HISTORICAL_DOCUMENTARY_REPRODUCED"},receiving:{checks:21,failed:0,outputs:4},current_namespace:{checks:103,failed:0,boundary_models:16,method:"Complete published MJS runner on immutable in-memory text; historical624+38 reconstructed separately"},current_binding:{checks:204,failed:0,outputs:6,method:"Complete published binding function; all six outputs exact"}},
current_qualified_print_revision:{controller_bytes:K.roles.controller.bytes,exact_byte_delta:53,mathematical_source_changes:0,audit_changes:0,source_finding_author:"R134",correcting_author:"Incoming",observed_native_failure:false},
preceding_native_outcome:K.actual_preceding_nine_result,no_new_original_authority:true,no_old_proof_credit:true,
operations:{python_executions:0,lean_executions:0,accepted_proof_replays:0,original_endpoint_requests:0,original_log_body_reads:0,opaque_payload_reads:0,native_processes:0,ref_mutations:0},
report_parent:C.author_final.metadata.sha,publication_status:"Report publication is authenticated by subsequent actual Git metadata and full readbacks.",current_root_control:null,activation_base:null,
qualification:"This report approves the exact current executable source and control interfaces only. Native restoration, strict compilation, official same-object replay, full imported-type audit and activation remain pending Root-owned execution. P196 remains UNDECIDED."};
}
