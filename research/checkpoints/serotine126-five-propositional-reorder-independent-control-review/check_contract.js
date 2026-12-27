function checkNativeReportContract(R,T,H,input) {
 const checks=[],c=(name,pass)=>checks.push({name,pass:!!pass});
 c("native control schema",R.schema===T.required_schema);c("native control status",R.status===T.required_status);
 c("required reviewed core",R.reviewed_commit===T.reviewed_commit);c("required source snapshot",R.source_snapshot===T.source_snapshot);
 for(const k of ["new_module_count","new_endpoint_count","new_native_stages","old_module_count","target_descriptor_sha256","source_api_reviews_preserved","source_audit_changed"])c(k,R[k]===T[k]);
 c("zero blockers and failures",Array.isArray(R.blockers)&&R.blockers.length===0&&R.checks_failed===0);
 c("actual independent counts",R.checks_passed===input.core.checks_passed+input.documentary.checks_passed&&R.checks.length===R.checks_passed&&R.checks.every(x=>x.status==="PASS"));
 for(const [role,pin] of Object.entries(T.roles))c(role+" full native pin",["path","bytes","sha256","git_blob"].every(k=>R[role][k]===pin[k]));
 c("actual joint final identity",R.final_documentary_commit===input.documentary.joint_final&&R.final_binding_commit===R.final_documentary_commit&&R.standalone_binding_commit===null);
 c("complete147 current versions",R.complete_current_core_versions===139&&R.complete_current_final_versions===8&&R.complete_current_versions===147);
 c("all5 full API records",R.source_type_bindings.length===5&&R.caller_counts.join(",")==="5,9,9,13,13");
 c("both failure baselines exclude accepted credit",R.accepted_exclusions===55&&R.measured_failed_native_base==="d58e4f5fc4525c869515d18bf279f1c16c965315");
 c("old6/111 preserved",R.old_module_count===6&&R.original_grafts===111);
 c("current independent reviewer disclosure",R.independence.historical_control_author&&R.independence.selected_TwoSix_and_Eleven_source_author&&R.independence.FourEven_tactic_compatibility_suggestion&&R.independence.current_control_checks_independently_derived);
 c("no native or original operations",Object.values(R.operations).every(x=>x===0)&&R.native_acceptance===false&&R.current_native_approval===false);
 c("author results separately attributed",R.author_preparation_result.not_independent_review_credit&&R.preparer_documentary_result.not_independent_review_credit);
 c("Root standalone failure not invented",R.root_peer_joint_publication.standalone_root_report_commit===null);
 c("eight role names fixed",Object.keys(T.roles).length===8);
 c("findings retained",R.findings.length===20);
 return{schema:"p196-r126-reordered-five-native-report-contract-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
