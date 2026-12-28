"use strict";
function checkReport(report,contract){
 const checks=[],ok=(id,p)=>checks.push({id,pass:!!p}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ok("schema",report.schema===contract.required_report_schema);
 ok("status",report.status===contract.required_status);
 ok("reviewed_commit",report.reviewed_commit===contract.reviewed_commit);
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ok(k,report[k]===contract[k]);
 for(const[k,v]of Object.entries(contract.required_literals))ok("literal."+k,same(report[k],v));
 for(const k of contract.required_positive_fields)ok("positive."+k,typeof report[k]==="number"&&report[k]>0);
 for(const k of contract.required_nonempty_fields)ok("nonempty."+k,typeof report[k]==="string"&&report[k].trim().length>0);
 for(const[k,p]of Object.entries(contract.roles))ok("role."+k,same(report[k],p));
 ok("distinct-current-author",report.reviewer!==report.source_author&&report.source_author==="v1_minimal_review");
 ok("source-only",report.native_acceptance===false&&report.preflight_executed===false&&report.restoration_executed===false);
 ok("no-prohibited-operation",Object.values(report.operations).every(n=>n===0));
 ok("all-four-target-maps",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>Object.keys(report.full_target_contract[k]).length===4));
 ok("full-findings-count",report.findings_count===report.findings.length&&report.findings_count===17);
 return {schema:"p196-native117-one-target-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,failures:checks.filter(x=>!x.pass)};
}
module.exports={checkReport};
