function checkNineReportContract(R,C,H,F){
const q=[];const check=(id,pass)=>q.push({id,pass:!!pass});
const canonical=v=>JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x);
const eq=(a,b)=>canonical(a)===canonical(b);
check("schema",R.schema===C.required_report_schema);
check("status",R.status===C.required_status);
check("reviewed_commit",R.reviewed_commit===C.reviewed_commit);
for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])check(k,R[k]===C[k]);
for(const [k,v] of Object.entries(C.required_literals))check(k,eq(R[k],v));
for(const k of C.required_positive_fields)check(k,Number.isInteger(R[k])&&R[k]>0);
for(const k of C.required_nonempty_fields)check(k,typeof R[k]==="string"&&R[k].trim().length>0);
for(const [role,pin] of Object.entries(C.roles)){
 const actual=R[role];check("role."+role,eq(actual,pin)&&eq(H(F[pin.path.slice(R.source_prefix.length+1)]),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}));
}
check("counts_measured",R.independent_checks.checks_passed===R.checks_passed&&R.independent_checks.checks_failed===0);
check("author_separate",R.author_reproduction.checks_passed===986&&R.author_reproduction.checks_failed===0&&R.author_checks_included_in_independent_count===false);
check("no_candidate_changes",R.candidate_corrections===0&&R.source_audit_changed===false);
check("findings24",R.findings.length===24&&R.findings.every(x=>x.status==="PASS"));
check("actual_candidate_final",R.candidate_author_final==="625a797703ab9ec86e52f4defbcbbc71054eeb58"&&R.candidate_binding==="94eec3561025b605c21fbbdb98339aa326452fd2");
check("no_native_claim",R.native_acceptance===false&&R.python_executed===false&&R.lean_executed===false&&R.original196_status==="UNDECIDED");
check("operations_zero",Object.values(R.operations).every(x=>x===0));
check("reviewer_correction_disclosed",R.reviewer_corrections.length===1&&R.reviewer_corrections[0].candidate_changes===0);
return{schema:"p196-incoming-nine-native-report-contract-checks-v1",checks_passed:q.filter(x=>x.pass).length,checks_failed:q.filter(x=>!x.pass).length,checks:q};
}