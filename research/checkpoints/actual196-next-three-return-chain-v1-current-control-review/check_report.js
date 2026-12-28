
function checkControlReport(report,contract,F,B,H,total){
 const checks=[];const ck=(name,ok)=>{checks.push({name,ok:!!ok});if(!ok)throw Error(name);};
 ck("strict current report schema/status",report.schema===contract.required_report_schema&&report.status===contract.required_status);
 ck("actual current source identity",report.reviewed_commit===B.source&&report.source_core===B.source&&report.source_binding_commit===B.binding&&report.source_author_final==="8fac5274bda9ca8c179b6f93a6a4f3a79d426990");
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ck("report "+k,report[k]===contract[k]);
 for(const [k,v]of Object.entries(contract.required_literals))ck("report required "+k,same(report[k],v));
 for(const k of contract.required_positive_fields)ck("positive report "+k,typeof report[k]==="number"&&report[k]>0);
 for(const k of contract.required_nonempty_fields)ck("nonempty report "+k,typeof report[k]==="string"&&report[k].trim().length>0);
 const roles=pythonJSON(receiverBlocks(F["prepare_next_history_gate.py"]).bind_control_review,"expected");
 ck("literal reader has72 role fields",Object.keys(roles).length===72);
 for(const [role,name]of Object.entries(roles))ck("strict actual reader role "+role,same(report[role],{path:B.prefix+"/"+name,...H(F[name])})&&same(report[role],contract.roles[role]));
 ck("all source-control checks counted once",report.checks_passed===total&&report.checks_failed===0&&same(report.blockers,[]));
 ck("distinct current author and reviewer disclosed",report.reviewer===B.reviewer&&report.current_runtime_author==="Native117 /root/native117_retry"&&report.reviewer!==report.current_runtime_author&&report.authorship_disclosure.prior_runtime_baseline_authorship===true&&report.authorship_disclosure.selected_mathematical_source_authorship===true);
 ck("mathematics genuines reused without self-credit",report.authorship_disclosure.current_review_is_mathematical_genuine===false&&report.source_api_review_authority.length===3);
 ck("no native or activation authority",report.native_acceptance===false&&report.activation_performed===false&&report.original_requests===0&&report.opaque_body_reads===0&&report.native_processes===0&&report.accepted_proof_replays===0&&report.ref_mutations===0&&report.workflow_mutations===0);
 ck("retained subset excludes separately receivedTask33",report.selected_retained_provider_count===124&&report.prospective_selected_module_count===127&&report.task33_selected_or_imported===false);
 return {schema:"p196-v1-next3-strict-current-control-report-checks-v1",checks_passed:checks.length,checks_failed:0,checks};
}
