"use strict";
function run(I,report){
 const ref=I.references[I.selection.binding["CONTROL_REVIEW_CONTRACT.json"]],contract=JSON.parse(I.bodies[ref.body].content),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(name,ok)=>checks.push({name,ok:!!ok});
 ck("exact current strict schema",report.schema===contract.required_report_schema);
 ck("exact current strict status",report.status===contract.required_status);
 ck("actual reviewed executable",report.reviewed_commit===contract.reviewed_commit&&report.reviewed_commit===I.actual.core.sha);
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ck("exact strict field "+k,eq(report[k],contract[k]));
 for(const [k,v]of Object.entries(contract.required_literals))ck("required literal "+k,eq(report[k],v));
 for(const k of contract.required_positive_fields)ck("required positive "+k,Number.isInteger(report[k])&&report[k]>0);
 for(const k of contract.required_nonempty_fields)ck("required nonempty "+k,typeof report[k]==="string"&&report[k].trim().length>0);
 for(const [k,pin]of Object.entries(contract.roles))ck("complete current role "+k,eq(report[k],pin));
 ck("source and binding commit authority",report.source_core===I.actual.core.sha&&report.source_tree===I.actual.core.tree.sha&&report.source_binding_commit===I.actual.binding.sha);
 ck("all current genuine origins retained",eq(report.source_api_review_authority,contract.current_source_genuine_reports));
 ck("historical scope qualification present",Object.keys(report.retained_scope_provenance.historical_fields).length===4&&report.retained_scope_provenance.current_source===I.actual.core.sha);
 ck("current private source versions honestly qualified",report.selected_source_versions_changed_from_baseline===true&&report.original_audits_literal===true&&typeof report.source_audit_changed_qualification==="string"&&report.source_audit_changed_qualification.length>100);
 ck("reviewer provenance disclosed",report.authorship_disclosure.includes("Native117")&&report.authorship_disclosure.includes("reviewer"));
 ck("no native acceptance or P196 resolution",report.native_acceptance===false&&report.original196_status==="UNDECIDED");
 ck("no prior suite or prohibited execution",["lean_compiler_executions","native_processes","accepted_proof_replays","original_requests","original_log_reads","archive_requests","opaque_body_reads","actual_parser_invocations","ref_mutations","workflow_mutations","author_suite_executions","prior_control_suite_executions","prior_synthetic_suite_executions"].every(k=>report[k]===0)&&report.activation_performed===false);
 ck("substantive findings preserved",report.findings_count===12&&report.findings.length===12&&report.findings.every(f=>f.id&&f.statement&&f.significance));
 ck("exact557 independent current checks",report.checks_passed===557&&report.checks_failed===0&&Object.values(report.check_groups).reduce((n,g)=>n+g.passed,0)===557);
 const failed=checks.filter(x=>!x.ok);return {schema:"p196-current-control-report-contract-checks-v1",passed:checks.length-failed.length,failed:failed.length,checks,native_execution:false};
}
module.exports={run};
