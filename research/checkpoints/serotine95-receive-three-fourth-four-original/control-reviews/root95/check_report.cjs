"use strict";
function verifyReport(T,report,current,H){
 const checks=[],ck=(name,p)=>checks.push({name,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("exact current report schema",report.schema==="p196-one-bundle-three-fourth-four-receiver-control-review-v1");
 ck("exact PASS status and positive current checks",report.status==="PASS"&&report.checks_failed===0&&report.checks_passed===current.checks_passed&&current.checks_failed===0);
 ck("actual reviewed source core",report.source_commit==="fb7ed819f4c66800efc6fb71cb7183845aab7c42");
 ck("actual current source tree",report.source_tree==="275b1561c4c70f3c84e82e8c63617d921b8a85fa");
 ck("actual current binding",report.actual_binding==="236f2a697f2b90e2dede969b1458d3305d751b51");
 ck("distinct non-author identity",report.reviewer==="Root95 /root"&&report.source_author==="Native117 /root/native117_retry"&&report.independent_review===true);
 for(const [field,path]of [["receiver_sha256","receive_originals.py"],["validator_sha256","validate_originals.py"],["workflow_sha256","workflow_candidate.yml.txt"],["prepared_plan_sha256","RECEIVE_PLAN.json"]])ck("whole current "+field,report[field]===H(T[path]).sha256);
 ck("whole findings and counts",report.findings.length===12&&report.current_scope.groups===1&&report.current_scope.modules===3&&report.current_scope.endpoints===7&&report.current_scope.members===24&&report.current_scope.original_receipts===9);
 ck("whole current source leaves",eq(report.source_files,JSON.parse(T["binding/ACTUAL_SOURCE_BINDING.json"]).source_files));
 ck("all current source checks included",eq(report.checks,current.checks));
 ck("all complete ordinary references",report.reference_count===current.reference_count&&report.reference_bytes===current.reference_bytes);
 ck("honest execution method",report.reproduction.execution.includes("Node CLI is provided but not executed"));
 ck("reviewer historical role disclosed",report.reviewer_participation.historical_control_author===true&&report.reviewer_participation.current_receiver_author===false);
 ck("reviewer-only observer correction disclosed",report.reviewer_only_correction.includes("No candidate source/data changed"));
 ck("no new native or P196 conclusion",report.native_acceptance_newly_claimed===false&&report.original196_status==="UNDECIDED");
 for(const [k,v]of Object.entries(report.operations))ck("zero current operation "+k,v===0);
 return {schema:"p196-root95-three-fourth-four-report-contract-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={verifyReport};
