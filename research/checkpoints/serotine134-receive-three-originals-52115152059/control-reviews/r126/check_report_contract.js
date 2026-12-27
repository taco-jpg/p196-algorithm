function checkReport(I,R,H){
 const rows=[],ck=(id,v)=>rows.push({id,passed:v===true}),C=JSON.parse(I.external.current_contract.content);
 ck("runtime_required_fields",C.required_report_fields.every(k=>Object.hasOwn(R,k)));
 ck("schema_status_source",R.schema===C.report_schema&&R.status==="PASS"&&R.source_commit===I.config.source);
 ck("nonauthor_distinct",R.reviewer!=="R134 / verification_access"&&R.reviewer!==JSON.parse(I.external.root_report.content).reviewer);
 for(const[k,f]of [["receiver_sha256","receive_three.py"],["restorer_sha256","restore_received_git3.py"],["workflow_sha256","workflow_candidate.yml.txt"],["prepared_plan_sha256","RECEIVE_PLAN.json"]])ck("runtime_pin:"+k,R[k]===H(I.source[f].content).sha256);
 ck("positive_complete_checks",R.checks_passed===R.checks.length&&R.checks_passed>0&&R.checks_failed===0&&R.checks.every(x=>x.passed));
 ck("required_report_directory",R.report_path.startsWith(C.report_directory));
 ck("actual_linear_parent",R.publication_parent===I.config.parent&&I.metadata[I.config.parent].parents.length===1&&I.metadata[I.config.parent].parents[0].sha===I.config.final);
 ck("current_contract",R.current_contract.git_blob===I.external.current_contract.pin.git_blob&&R.current_contract.commit===I.config.final);
 ck("whole_source_read",R.full_receiver_read&&R.full_installer_read&&R.full_current_plan_read&&R.complete_text_versions===Object.keys(I.source).length+Object.keys(I.external).length);
 ck("no_correction_or_blocker",R.source_corrections_requested.length===0&&R.blockers.length===0);
 ck("old_draft_not_approval",R.runtime_reset_qualification.unpublished_draft.approval===false&&R.runtime_reset_qualification.unpublished_draft.commit===null);
 ck("attribution_separate",R.author_counts.reexecuted_by_this_reviewer===false&&R.preceding_root_control.checks_reexecuted===0);
 ck("no_original_or_python",R.original_requests===0&&R.original_endpoint_requests===0&&R.original_payload_reads===0&&R.python_execution_claimed===false);
 ck("no_native_proof_or_ref",R.native_processes===0&&R.accepted_proof_replays===0&&R.ref_mutations===0&&R.canonical_keys_created===0&&R.p196==="UNDECIDED");
 return {schema:"p196-r126-three-receiver-report-contract-v1",status:rows.every(x=>x.passed)?"PASS":"FAIL",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows};
}
