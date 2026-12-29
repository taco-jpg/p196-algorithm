"use strict";
function run(input,report,H){
 const c=[],ck=(id,pass)=>c.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),a=JSON.parse(input.refs["API_BINDINGS.json"].text);
 ck("explicit-rejection",report.status==="SOURCE_API_BLOCKED"&&report.independent_source_approved===false&&report.source_defects===1&&report.blockers.length===4);
 ck("actual-source-origin",report.reviewed_commit===input.config.source&&report.source_origin===input.config.source&&report.audit_origin===input.config.source);
 ck("distinct-reviewer",report.reviewer_agent==="/root/native117_retry"&&report.source_author_agent==="/root"&&report.reviewer_agent!==report.source_author_agent);
 for(const k of ["source","audit","endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls","source_axiom_commands","audit_axiom_commands"])ck("complete-report-api:"+k,eq(report[k],a[k]));
 ck("numeric-imported-count",report.explicit_imported_types===2&&report.full_type_count===2);
 ck("defect-and-evidence-distinction",report.checks_passed===110&&report.checks_failed===0&&report.checks_qualification.includes("not a passing source verdict"));
 ck("no-native-claim",report.native_acceptance===false&&report.original196_status==="UNDECIDED");
 ck("no-source-edit",report.candidate_modified_by_reviewer===false);
 ck("no-replay",Object.values(report.operations).every(x=>x===0));
 ck("no-orbit-counterexample-claim",report.findings.find(x=>x.id==="G3").example.qualification.includes("no assertion of an orbit196 occurrence"));
 ck("author-scalar-qualified",report.author_evidence.new_scalar_assignments===114&&report.author_evidence.reviewer_reran_scalar_suite===false&&report.author_evidence.diagnostic_scope_objection==="G2");
 const failures=c.filter(x=>!x.pass);return{schema:"native117-blocked-source-report-contract-checks-v1",checks_passed:c.length-failures.length,checks_failed:failures.length,failures,checks:c};
}
module.exports={run};
