function checkReportContract(report,I,H){
const c=JSON.parse(I.current_contract),F=I.files,checks=[],add=(id,p)=>checks.push({id,pass:!!p});
for(const key of c.required_report_fields)add("required report field "+key,Object.hasOwn(report,key));
add("exact required schema and pass",report.schema===c.report_schema&&report.status==="PASS"&&report.checks_failed===0&&report.checks_passed>0);
add("actual reviewed source",report.source_commit===I.source_commit&&c.reviewed_source_commit===I.source_commit);
for(const [key,file]of [["receiver_sha256","receive_originals.py"],["validator_sha256","validate_originals.py"],["workflow_sha256","workflow_candidate.yml.txt"],["prepared_plan_sha256","RECEIVE_PLAN.json"]])add("whole current pin "+key,report[key]===H(F[file]).sha256);
add("reviewer identity distinct from author",report.reviewer===I.reviewer&&report.reviewer!==c.author);
add("participation disclosed",report.participation_disclosure===I.participation_disclosure&&report.participation_disclosure.includes("earlier exact-three"));
add("six exact modules and eight endpoints",report.scope.module_order.length===6&&report.scope.full_endpoints===8&&report.scope.selected_members===48&&report.scope.group_count===2);
add("future outcome remains null",report.receiving_outcome===null&&report.activation_authority==="Root95 only");
add("all reviewer prohibited actions zero",Object.values(report.review_actions).every(x=>x===0));
add("independent counters separate from author",report.current_source_checks===276&&report.current_boundary_models===46&&report.checks_passed===322&&report.author_reproduction.result.source.source_checks_passed===217);
add("all findings substantively addressed",report.findings.length===16&&report.findings.every(x=>x.result==="PASS"));
return {schema:"p196-r134-receiver6-report-contract-check-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}