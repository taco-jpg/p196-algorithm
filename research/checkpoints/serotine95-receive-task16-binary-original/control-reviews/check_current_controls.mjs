export function checkReceiverReport(report,B,H) {
  const c=JSON.parse(B.contract),checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
  for(const key of c.required_report_fields)ck("required."+key,Object.hasOwn(report,key));
  ck("schema",report.schema===c.report_schema);ck("status",report.status==="PASS");
  ck("current.source",report.source_commit==="15e9c46605993eb726b2900c5f449265e07c95a2");
  ck("non.author",typeof report.reviewer==="string"&&report.reviewer!==c.author);
  ck("positive.current.checks",report.checks_passed>0&&report.checks_failed===0);
  for(const [field,role]of [["receiver_sha256","receiver"],["validator_sha256","validator"],["workflow_sha256","workflow"],["prepared_plan_sha256","plan"]])ck(field,report[field]===H(B[role]).sha256);
  ck("substantive.findings",report.findings.length>=12&&report.findings_count===report.findings.length);
  ck("zero.original.execution",(report.operations ? Object.values(report.operations) : ["original_endpoint_requests","original_archive_requests","original_log_reads","original_parser_executions","receiver_executions","native_processes","accepted_proof_replays","ref_mutations","workflow_mutations"].map(k=>report[k])).every(v=>v===0));
  return {checks_passed:checks.length,checks_failed:0,checks};
}
