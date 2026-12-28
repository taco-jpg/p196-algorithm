function checkReport(report,contract,sourceChecks,T,H){
const out=[],q=(name,ok)=>out.push({name,pass:!!ok});
for(const key of contract.required_report_fields)q("required report field "+key,Object.hasOwn(report,key));
q("current schema and PASS",report.schema===contract.report_schema&&report.status==="PASS");
q("exact reviewed current source",report.source_commit===contract.reviewed_source_commit&&report.source_tree===contract.actual_source_tree&&report.source_subtree===contract.actual_source_subtree);
q("independent distinct author",report.reviewer==="Root95 /root"&&report.reviewer!==contract.author&&report.independent_review===true&&report.source_author===contract.author);
q("all actual source checks pass",sourceChecks.length===390&&sourceChecks.every(x=>x.pass)&&report.checks_passed===sourceChecks.length&&report.checks_failed===0&&JSON.stringify(report.checks)===JSON.stringify(sourceChecks));
for(const [field,file]of[["receiver_sha256","receive_originals.py"],["validator_sha256","validate_originals.py"],["workflow_sha256","workflow_candidate.yml.txt"],["prepared_plan_sha256","RECEIVE_PLAN.json"]])q("report current whole pin "+field,report[field]===H(T[file]).sha256);
q("exact current one three nine scope",report.current_scope.groups===1&&report.current_scope.modules===3&&report.current_scope.endpoints===9&&report.current_scope.stage_receipts===9&&report.current_scope.selected_members===24);
q("exact current archive and closed intake",report.current_scope.artifact_id===18077828936&&report.current_scope.archive_requests===0&&report.current_scope.original_requests===1&&report.current_scope.wrapper_invocations===1&&report.current_scope.generic_invocations===1);
q("all ordinary references retained",report.reference_count===33&&report.reference_bytes===1955203);
q("eleven substantive current findings",report.findings.length===11&&contract.required_findings.length===11);
q("current custody remains pending",report.receiving_performed===false&&report.native_acceptance_newly_claimed===false&&report.original196_status==="UNDECIDED");
for(const[k,v]of Object.entries(report.operations))q("review operation boundary "+k,v===0);
return out;
}
module.exports={checkReport};