"use strict";
function canonical(v){if(Array.isArray(v))return "["+v.map(canonical).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";return JSON.stringify(v);}
function run(report,contract,expected){
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>canonical(a)===canonical(b);
 test("exact current schema",report.schema===contract.required_report_schema);
 test("exact current status",report.status===contract.required_status);
 test("actual current source commit",report.reviewed_commit===contract.reviewed_commit&&report.reviewed_commit===expected.core);
 test("actual binding and author final",report.binding_commit===expected.binding&&report.author_final===expected.authorFinal);
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])test("required scalar "+k,report[k]===contract[k]);
 for(const[k,v]of Object.entries(contract.required_literals))test("required literal "+k,eq(report[k],v));
 for(const k of contract.required_positive_fields)test("required positive "+k,Number.isInteger(report[k])&&report[k]>0);
 for(const k of contract.required_nonempty_fields)test("required string "+k,typeof report[k]==="string"&&report[k].trim().length>0);
 for(const[k,v]of Object.entries(contract.roles))test("required runtime role "+k,eq(report[k],v));
 test("current964 checks only",report.checks_passed===964&&report.checks_failed===0);
 test("source-control only",report.native_acceptance===false&&report.original196_status==="UNDECIDED"&&report.native_processes===0&&report.lean_compiler_executions===0);
 test("all original custody and ref actions absent",["original_requests","original_log_reads","original_parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"].every(k=>report[k]===0));
 test("author and prior control suites not replayed",report.author_suite_executions===0&&report.prior_control_suite_executions===0&&report.synthetic_transcript_suite_executions===0&&report.accepted_proof_replays===0);
 test("full provenance and no candidate correction",report.findings.length===17&&report.current_source_correction_requested===false&&report.current_source_changed===false&&report.reviewer_corrections.length===1);
 const failures=checks.filter(x=>!x.pass);return {schema:"p196-task42-v1-current-report-contract-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures};
}
module.exports={run};