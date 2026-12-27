function checkControlReport(I,R,H){
const C=[],a=(name,ok)=>C.push({name,passed:!!ok}),K=JSON.parse(I.bound_files["CONTROL_REVIEW_CONTRACT.json"]),pin=(x,y)=>["bytes","sha256","git_blob"].every(k=>x[k]===y[k]);
a("exact_report_schema",R.schema===K.required_report_schema);
a("exact_source_status",R.status===K.required_status&&R.reviewed_commit===I.source_core&&R.reviewed_commit===K.reviewed_commit);
for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])a("count_or_descriptor:"+k,R[k]===K[k]);
for(const [k,v]of Object.entries(K.required_literals))a("required_literal:"+k,JSON.stringify(R[k])===JSON.stringify(v));
a("positive_current_checks",R.checks_passed>0&&R.checks_failed===0&&R.reviewer.trim().length>0);
for(const [role,p]of Object.entries(K.roles))a("current_role:"+role,R[role].path===p.path&&pin(R[role],p));
a("no_native_claim",R.native_acceptance===false&&R.native_processes===0&&R.original_endpoint_requests===0&&R.object_payload_reads===0&&R.ref_mutations===0);
a("source_author_separated",R.authorship.current_runtime_author==="R134 /root/verification_access"&&R.authorship.current_runtime_reviewer==="Incoming /root/incoming_repair_gate");
return {schema:"p196-independent-current-control-report-checks-v1",checks_passed:C.filter(x=>x.passed).length,checks_failed:C.filter(x=>!x.passed).length,checks:C,failures:C.filter(x=>!x.passed)};
}