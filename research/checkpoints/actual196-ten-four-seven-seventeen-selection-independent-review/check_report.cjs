"use strict";
const {H}=require("./hash_runtime.cjs");
function checkReport(R,I,C){
const checks=[],ok=(id,x)=>checks.push({id,pass:!!x}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),api=JSON.parse(I.refs.api.content);
ok("schema",R.schema==="p196-independent-source-api-review-v1");ok("status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");ok("distinct-actual-authors",R.reviewer_agent!==R.source_author_agent&&R.reviewer_participation.current_source_authored_by_reviewer===false);ok("participation-disclosed",R.reviewer_participation.preliminary_composition_proposed_by_reviewer===true);
for(const k of ["module","endpoints","source_origin","audit_origin","raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"])ok("api:"+k,eq(R[k],api[k]));
ok("source-pin",R.source.git_blob===H(I.refs.source.content).git_blob);ok("audit-pin",R.audit.git_blob===H(I.refs.audit.content).git_blob);
ok("current-check-count",R.checks_passed===C.checks_passed&&R.checks_failed===C.checks_failed&&C.checks_failed===0);
ok("complete-refs",R.whole_input_reference_count===C.whole_input_reference_count&&R.whole_input_reference_bytes===C.whole_input_reference_bytes);
ok("one-full-endpoint",R.full_endpoint_count===1&&R.full_type_count===1&&R.explicit_imported_types===1);
ok("no-blocker-or-correction",R.blockers.length===0&&R.candidate_source_corrections.length===0&&R.reviewer_only_corrections.length===0);
ok("source-only",R.native_acceptance===false&&R.lean_compiler_invoked===false&&R.lean_parse_verified===false&&R.kernel_verified===false&&R.observed_axioms===null);
ok("undecided",R.p196_resolved===false&&R.original196_status==="UNDECIDED");
ok("no-extra-actions",Object.values(R.operations).every(v=>v===0));
ok("no-historical-suite-replay",R.check_counting.old_source_suites_reexecuted===0&&R.check_counting.author_suites_reexecuted===0&&R.check_counting.scalar_suites_reexecuted===0);
ok("ten-findings",R.findings.length===10);ok("unchanged-fixed-batch",R.dependency_boundary.current_fixed_batch_changed===false);
return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}module.exports={checkReport};
