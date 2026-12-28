"use strict";
function checkReport(report,inputs,checks,binding,helpers){
 const {H,equal}=helpers,by=Object.fromEntries(inputs.references.map(r=>[r.id,r])),contract=JSON.parse(by["binding:contract"].content),rows=[],ck=(id,ok)=>rows.push({id,pass:!!ok});
 for(const k of contract.required_report_fields)ck("required-field:"+k,Object.prototype.hasOwnProperty.call(report,k));
 ck("schema-status",report.schema===contract.report_schema&&report.status==="PASS");
 ck("current-source",report.source_commit===inputs.source_commit&&report.source_tree===inputs.source_tree&&report.source_commit===contract.reviewed_source_commit);
 ck("non-author-reviewer",report.reviewer==="V1 /root/v1_minimal_review"&&report.reviewer!==contract.author&&report.source_author===contract.author);
 ck("current-counts",report.checks_passed===checks.checks_passed+binding.checks_passed&&report.checks_failed===0&&checks.checks_failed===0&&binding.checks_failed===0);
 for(const [field,path] of [["receiver_sha256","receive_originals.py"],["validator_sha256","validate_originals.py"],["workflow_sha256","workflow_candidate.yml.txt"],["prepared_plan_sha256","RECEIVE_PLAN.json"]])ck("exact-report-pin:"+field,report[field]===H(by["current:"+path].content).sha256);
 ck("exact-scope",equal(report.scope,{groups:1,providers:5,endpoints:13,members:38,receipts:15,historical_providers:133}));
 ck("full-inputs",report.complete_input_reference_count===inputs.references.length&&report.complete_input_reference_bytes===inputs.references.reduce((n,r)=>n+r.bytes,0));
 ck("substantive-findings",report.findings.length===11&&report.findings.every(x=>x.topic&&x.finding.length>100));
 ck("rejected-initial-disclosed",report.rejected_initial.status==="BLOCKED_NO_APPROVAL"&&report.rejected_initial.source==="3f04c9c6966540fb297e9d3cd1e5953f3ac6bcaa");
 ck("prior-participation-disclosed",report.prior_participation.disclosed===true&&report.prior_participation.historical_native_checks_credited===0&&report.prior_participation.historical_author_checks_credited===0);
 ck("no-custody-promotion",report.portable_custody_claimed===false&&report.original196_status==="UNDECIDED");
 ck("zero-current-operations",Object.values(report.operations).every(x=>x===0));
 ck("actual-author-binding",report.binding_commit===by["binding:actual"].ref&&report.author_final===inputs.author_final);
 return {schema:"p196-five-object-v1-report-contract-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows};
}
module.exports={checkReport};
