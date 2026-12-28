"use strict";
function checkControlReport(report,contract,source,expectedIndependentChecks,U){
 const checks=[],check=(id,p)=>checks.push({id,pass:Boolean(p)}),eq=(a,b)=>JSON.stringify(U.stable(a))===JSON.stringify(U.stable(b));
 check("report.schema",report.schema===contract.required_report_schema);
 check("report.status",report.status===contract.required_status);
 check("report.actual-reviewed-source",report.reviewed_commit===source&&contract.reviewed_commit===source&&contract.source_identity_binding_pending===false);
 for(const key of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])check("report.scope."+key,report[key]===contract[key]);
 for(const [key,value]of Object.entries(contract.required_literals))check("report.literal."+key,eq(report[key],value));
 for(const key of contract.required_positive_fields)check("report.positive."+key,Number.isInteger(report[key])&&report[key]>0);
 for(const key of contract.required_nonempty_fields)check("report.nonempty."+key,typeof report[key]==="string"&&report[key].trim().length>0);
 for(const [role,pin]of Object.entries(contract.roles))check("report.role."+role,eq(report[role],pin));
 check("report.exact-independent-count",report.checks_passed===expectedIndependentChecks&&report.checks_failed===0);
 check("report.no-blockers",eq(report.blockers,[])&&report.current_source_correction_requested===false);
 check("report.findings",report.findings.length===report.findings_count&&report.findings_count>=12&&new Set(report.findings.map(x=>x.id)).size===report.findings_count);
 check("report.current-author-excluded",report.reviewer==="Native117 /root/native117_retry"&&report.source_author==="V1 /root/v1_minimal_review"&&report.reviewer!==report.source_author);
 check("report.prior-omission-disclosed",report.prior_control_report_superseded==="46ab62ebdbfcc0d6e0b51582f4fa6aa036e56d21"&&report.prior_check_counts_excluded===true&&report.findings.some(x=>x.id==="prior-review-omission"));
 check("report.current-binding-and-author",/^[0-9a-f]{40}$/.test(report.current_binding_commit)&&/^[0-9a-f]{40}$/.test(report.author_final)&&report.current_bindings_verified===true);
 check("report.no-native-acceptance",report.task33_native_acceptance===false&&report.original196_status==="UNDECIDED"&&report.mathematical_source_changes===0&&report.accepted_provider_count===124);
 for(const k of ["original_requests","original_log_reads","original_parser_invocations","artifact_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations","workflow_mutations"])check("report.operation."+k,report[k]===0);
 return {schema:"p196-native117-project-edge-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={checkControlReport};
