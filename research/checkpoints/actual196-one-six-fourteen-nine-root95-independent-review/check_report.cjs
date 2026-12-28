"use strict";
module.exports=function(input,sourceResult,report,H){
const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass});
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),f=Object.fromEntries(input.refs.map(r=>[r.id,r])),B=JSON.parse(f.api.content);
ck("standard schema",report.schema==="p196-independent-source-api-review-v1");
ck("source-only status",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.native_acceptance===false&&report.lean_parse_verified===false&&report.observed_current_axioms===null);
ck("current independent reviewer",report.reviewer==="Root95 /root"&&report.authorship_disclosure.current_task40_author===false&&report.authorship_disclosure.current_repair_author===false&&report.authorship_disclosure.earlier_task33_original_author===true);
for(const key of ["source","audit","module","endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","full_parent_extension"])ck("complete report binding:"+key,eq(report[key],B[key]));
for(const key of ["source_origin","source_origin_commit","reviewed_commit"])ck("source alias:"+key,report[key]===B.source.commit);
for(const key of ["audit_origin","audit_origin_commit"])ck("audit alias:"+key,report[key]===B.audit.commit);
ck("full statement counts",report.full_type_count===7&&report.full_endpoint_count===7&&report.explicit_imported_types===7);
ck("current source result",sourceResult.checks_failed===0&&report.checks_passed===sourceResult.checks_passed&&report.checks_failed===0);
ck("whole read and exact imported types",report.whole_source_and_audit_read&&report.full_expanded_audit_matches_public_type_byte_for_byte);
for(const e of B.endpoints){ck("raw public pin:"+e,eq(H(B.raw_public_types[e]),report.raw_public_type_pins[e]));ck("raw audit pin:"+e,eq(H(B.raw_expanded_types[e]),report.raw_expanded_type_pins[e]));}
ck("all findings declared",report.findings.length===13&&report.findings_count===13&&report.findings.every(x=>x.status==="PASS")&&report.blockers.length===0);
ck("all operations zero",Object.values(report.operations).every(x=>x===0));
ck("all actual input references",report.input_reference_count===input.refs.length&&report.input_reference_bytes===input.refs.reduce((n,x)=>n+x.bytes,0));
ck("no source or audit edit",report.reviewer_changed_source===false&&report.reviewer_changed_audit===false);
ck("scalar support not Lean acceptance",report.current_scalar_check_scope.assignments===228&&report.current_scalar_check_scope.satisfying_models===9&&report.current_scalar_check_scope.counterexamples===0&&report.current_scalar_check_scope.lean_verified===false);
ck("prior author checks separate",report.author_checks_attribution.source===295&&report.author_checks_attribution.binding===48&&report.author_checks_attribution.rerun_by_reviewer===false);
ck("native obligations explicit",report.pending_native_obligations.length===3&&report.original196_status==="UNDECIDED");
return{schema:"p196-root95-task40-report-contract-checks-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks};
};
