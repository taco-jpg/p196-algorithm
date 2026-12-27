function checkReportContract(report,contract){
 const checks=[],ck=(name,ok)=>checks.push({name,passed:!!ok}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("schema",report.schema===contract.required_report_schema);ck("status",report.status===contract.required_status);ck("reviewed_commit",report.reviewed_commit===contract.reviewed_commit);
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ck(k,report[k]===contract[k]);
 for(const[k,v]of Object.entries(contract.required_literals))ck("required literal "+k,same(report[k],v));
 for(const k of contract.required_positive_fields)ck("positive "+k,Number.isInteger(report[k])&&report[k]>0);
 for(const k of contract.required_nonempty_fields)ck("nonempty "+k,typeof report[k]==="string"&&report[k].length>0);
 for(const[k,v]of Object.entries(contract.roles))ck("complete current role "+k,same(report[k],v));
 ck("distinct current reviewer",report.reviewer!=="Root95 /root");
 return {schema:"p196-current-control-report-contract-checks-v1",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks};
}
