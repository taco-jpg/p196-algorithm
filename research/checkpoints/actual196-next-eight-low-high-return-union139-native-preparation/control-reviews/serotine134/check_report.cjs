"use strict";
const {eq}=require("./review_utils.cjs");
function checkReport(report,contract){
 const checks=[],c=(name,pass)=>checks.push({name,pass:pass===true});
 c("schema",report.schema===contract.required_report_schema);c("status",report.status===contract.required_status);c("source",report.reviewed_commit===contract.reviewed_commit);
 for(const key of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])c(key,report[key]===contract[key]);
 for(const [key,value]of Object.entries(contract.required_literals))c(key,eq(report[key],value));
 for(const [key,value]of Object.entries(contract.roles))c("role:"+key,eq(report[key],value));
 for(const key of contract.required_positive_fields)c(key,typeof report[key]==="number"&&report[key]>0);
 for(const key of contract.required_nonempty_fields)c(key,typeof report[key]==="string"&&report[key].trim().length>0);
 c("current non-author",report.reviewer_agent!==contract.excluded_runtime_author_agent);
 c("source-only acceptance boundary",report.native_acceptance===false);
 c("all current actions closed",Object.values(report.review_actions).every(n=>n===0));
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={checkReport};