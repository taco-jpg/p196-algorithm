function checkFive104ReviewReport(report, contract) {
  const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(name,ok)=>checks.push({name,pass:!!ok});
  add("report schema",report.schema===contract.required_report_schema);
  add("report status",report.status===contract.required_status);
  add("actual current core",report.reviewed_commit===contract.reviewed_commit);
  for(const key of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])add("count/descriptor "+key,report[key]===contract[key]);
  for(const [key,value] of Object.entries(contract.required_literals))add("literal "+key,eq(report[key],value));
  for(const key of contract.required_positive_fields)add("positive "+key,Number.isInteger(report[key])&&report[key]>0);
  for(const key of contract.required_nonempty_fields)add("nonempty "+key,typeof report[key]==="string"&&report[key].length>0);
  for(const [role,pin] of Object.entries(contract.roles))add("exact current role "+role,eq(report[role],pin));
  add("reviewer independence",report.reviewer!==report.authorship.current_runtime_author);
  add("native not claimed",report.native_acceptance===false&&report.actions.native_processes===0&&report.actions.ref_mutations===0&&report.actions.original_requests===0);
  add("all current source checks",report.checks_passed===1017&&report.checks_failed===0);
  add("no candidate correction",report.candidate_changes===0);
  const failed=checks.filter(x=>!x.pass);return {schema:"p196-five104-incoming-contract-checks-v1",status:failed.length?"FAIL":"PASS",passed:checks.length-failed.length,failed:failed.length,checks,failures:failed};
}
