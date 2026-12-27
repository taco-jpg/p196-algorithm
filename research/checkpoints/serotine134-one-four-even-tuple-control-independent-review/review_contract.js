function checkReviewContract(R,P,H){
 const C=[],add=(name,ok)=>C.push({name,pass:!!ok});
 const K=JSON.parse(P.bound_files["CONTROL_REVIEW_CONTRACT.json"]);
 add("report schema",R.schema===K.required_schema);
 add("source control status",R.status===K.required_status);
 add("exact actual reviewed core",R.reviewed_commit===P.candidate.core&&R.source_snapshot===P.candidate.core);
 for(const k of ["new_module_count","new_endpoint_count","new_native_stages","old_module_count"])add(k,R[k]===K[k]);
 add("current descriptor",R.target_descriptor_sha256===K.target_descriptor_sha256);
 add("approved source copies preserved",R.source_api_reviews_preserved===true&&R.source_audit_changed===false&&typeof R.source_audit_qualification==="string"&&R.source_audit_qualification.length>100);
 add("empty blockers",Array.isArray(R.blockers)&&R.blockers.length===0);
 add("independent current checks pass",R.checks_failed===0&&R.checks_passed===106&&R.checks.length===106&&R.checks.every(x=>x.pass));
 add("distinct current reviewer",R.reviewer==="R134 / verification_access"&&R.reviewer!==JSON.parse(P.root_control_report).reviewer);
 for(const [role,expected]of Object.entries(K.roles)){
  add("role path "+role,R[role].path===expected.path);
  add("role complete bytes "+role,["bytes","sha256","git_blob"].every(k=>R[role][k]===expected[k]&&R[role][k]===H(P.role_texts[role])[k]));
 }
 add("current bound preparation identity",R.current_preparer_final===P.candidate.binding);
 add("actual Root report origin",R.root_control_report_origin.commit===P.candidate.root_report&&R.root_control_report_origin.git_blob===H(P.root_control_report).git_blob);
 add("old checks inherited only",R.old_broad_checks_reexecuted===false&&R.baseline_controls.checks_reexecuted===false);
 add("current native pending",R.native_runs===0&&R.activation_allowed===false&&R.scope_status==="UNFROZEN");
 add("no original proof parser or scalar action",R.original_endpoint_requests===0&&R.accepted_proof_replays===0&&R.original_parser_reruns===0&&R.scalar_census===0&&R.ref_updates===0&&R.binary_reads===0);
 add("readback count literal",R.complete_file_version_read_count===P.readbacks.length&&R.complete_readbacks.length===P.readbacks.length);
 add("substantive findings retained",R.findings_count===14&&R.manual_findings.length===14);
 add("P196 unresolved",R.original196_status==="UNDECIDED");
 return{schema:"p196-r134-one-tuple-report-contract-checks-v1",checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C};
}