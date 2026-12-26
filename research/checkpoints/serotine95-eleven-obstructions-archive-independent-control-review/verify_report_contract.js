function verifyReportContract(report,contract){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],c=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 c("required schema",report.schema===contract.required_report_schema);
 c("required status",report.status===contract.required_report_status);
 c("required reviewed core",report.reviewed_commit===contract.required_report_reviewed_commit);
 c("current source snapshot",report.source_snapshot===contract.source_snapshot);
 c("eight exact input roles",Object.keys(report.input_roles).length===8&&Object.keys(contract.input_roles).length===8);
 for(const[name,pin]of Object.entries(contract.input_roles))c("role "+name,eq(report.input_roles[name],pin));
 for(const[key,value]of Object.entries(contract.required_report_values))c("required value "+key,eq(report[key],value));
 for(const[role,name]of Object.entries(contract.top_level_roles))c("top-level "+role,eq(report[role],report.input_roles[name]));
 c("independent control authorship",report.reviewer==="Incoming /root/incoming_repair_gate"&&report.control_author==="R134 /root/verification_access"&&report.source_or_gate_edits===false);
 c("original failed cohort",report.original.conclusion==="failure"&&report.scope.accepted_modules===2&&report.scope.full_endpoints===4&&report.scope.accepted_original_stages===6&&report.scope.failed_third_compile&&report.scope.unattempted_modules===1);
 return{checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status!=="PASS").length};
}

