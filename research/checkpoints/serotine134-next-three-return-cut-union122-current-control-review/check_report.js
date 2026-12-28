
function checkNextThreeReport(I,B,R,C){
 const expected=JSON.parse(B.bound_contract),checks=[],ck=(id,ok)=>checks.push({id,pass:!!ok});
 ck("report-schema",R.schema===expected.required_report_schema);
 ck("report-status",R.status===expected.required_status);
 ck("current-core",R.reviewed_commit===I.core&&R.reviewed_tree===I.core_tree);
 ck("reviewer-distinct",R.reviewer.includes("/root/verification_access")&&R.source_author.includes("/root/native117_retry"));
 ck("bound-contract",R.current_bound_contract.commit===I.binding&&R.current_bound_contract.path===I.prefix+"/CONTROL_REVIEW_CONTRACT.json");
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ck("count-or-descriptor:"+k,R[k]===expected[k]);
 for(const[k,v]of Object.entries(expected.required_literals))ck("required-literal:"+k,JSON.stringify(R[k])===JSON.stringify(v));
 for(const[k,v]of Object.entries(expected.roles))ck("exact-role:"+k,JSON.stringify(R[k])===JSON.stringify(v));
 ck("independent-checks",R.checks_passed===C.checks_passed&&R.checks_failed===C.checks_failed&&C.checks_failed===0);
 ck("whole-reference-count",R.complete_ordinary_references===Object.keys(I.references).length);
 ck("whole-reference-bytes",R.complete_ordinary_bytes===Object.values(I.references).reduce((a,r)=>a+r.bytes,0));
 ck("full-current-findings",R.findings_count===18&&R.findings.length===18);
 ck("source-only",R.native_acceptance===false&&R.native_execution_performed===false&&R.lean_parse_verified===false&&R.activation_base===null);
 ck("no-original-native-mutation",Object.entries(R.operations).every(([k,v])=>k==="review_only_immutable_publication"?v===true:v===0));
 ck("author-counters-separate",R.author_checks.attributed_only===true&&R.author_checks.rerun_by_this_review===false&&R.author_checks.total_checks===1597);
 const failed=checks.filter(x=>!x.pass);return{checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failures:failed};
}
