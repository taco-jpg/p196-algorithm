"use strict";
function checkReport(r,c){
 const checks=[],ck=(name,x)=>checks.push({name,pass:!!x});
 ck("schema",r.schema===c.required_report_schema);ck("status",r.status===c.required_status);ck("source",r.reviewed_commit===c.reviewed_commit);
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ck(k,r[k]===c[k]);
 for(const [k,v]of Object.entries(c.required_literals))ck("literal "+k,JSON.stringify(r[k])===JSON.stringify(v));
 for(const k of c.required_positive_fields)ck("positive "+k,Number.isInteger(r[k])&&r[k]>0);
 for(const k of c.required_nonempty_fields)ck("nonempty "+k,typeof r[k]==="string"&&r[k].length>0);
 for(const [k,v]of Object.entries(c.roles))ck("whole role "+k,JSON.stringify(r[k])===JSON.stringify(v));
 ck("zero failures",r.checks_failed===0);ck("no native authority",r.native_acceptance===false);ck("focused suite only",r.author_suite_executions===0&&r.prior_control_suite_executions===0&&r.synthetic_transcript_suite_executions===0);
 return {schema:"p196-current-control-report-contract-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={checkReport};
