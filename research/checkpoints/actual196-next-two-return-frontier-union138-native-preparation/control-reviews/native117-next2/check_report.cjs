"use strict";
module.exports=function check(report,contract,results){
const checks=[],failures=[],ck=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)failures.push({id});},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const [key,value]of Object.entries({schema:contract.required_report_schema,status:contract.required_status,reviewed_commit:contract.reviewed_commit,new_module_count:2,new_endpoint_count:3,old_module_count:138,new_native_stages:6,legacy_module_count:contract.legacy_module_count,legacy_graft_count:contract.legacy_graft_count,target_descriptor_sha256:contract.target_descriptor_sha256,...contract.required_literals}))ck("report:"+key,eq(report[key],value));
for(const [role,pin]of Object.entries(contract.roles))ck("report:role:"+role,eq(report[role],pin));
ck("report:positive-current-count",report.checks_passed===results.reduce((n,r)=>n+r.checks_passed,0)&&report.checks_passed>0&&results.every(r=>r.checks_failed===0));
ck("report:distinct-author",report.reviewer==="Native117 /root/native117_retry"&&contract.excluded_runtime_author_agent==="/root/verification_access");
ck("report:no-unperformed-operation",Object.values(report.review_actions).every(v=>v===0)&&report.native_acceptance===false&&report.candidate_correction_requested===false);
ck("report:all-sixteen-findings",report.findings.length===16&&report.prior_roles.length===3);
return {schema:"p196-native117-next2-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:failures.length,failures,checks};
};