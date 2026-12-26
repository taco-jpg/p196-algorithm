function verifyReportContract(report,I,H){
const c=JSON.parse(I.inputs["final:CONTROL_REVIEW_CONTRACT.json"].content),checks=[];
const check=(name,pass)=>checks.push({name,pass:!!pass});
check("schema",report.schema===c.required_schema);
check("status",report.status===c.required_status);
check("reviewed core",report.reviewed_commit===c.reviewed_commit);
check("four modules/full six",report.new_module_count===4&&report.new_endpoint_count===6);
check("old six/twelve stages",report.old_module_count===6&&report.new_native_stages===12);
check("descriptor",report.target_descriptor_sha256===c.target_descriptor_sha256);
check("source review preservation",report.source_api_reviews_preserved===true&&report.source_audit_changed===false);
check("zero blockers and failures",Array.isArray(report.blockers)&&report.blockers.length===0&&report.checks_failed===0);
for(const [role,p] of Object.entries(c.roles)){
 const a=report[role],short=p.path.slice(I.identity.prefix.length+1),entry=I.inputs[short]||I.inputs["role:"+role],hash=H(entry.content);
 check("role exact binding "+role,!!a&&a.path===p.path&&a.bytes===p.bytes&&a.sha256===p.sha256&&a.git_blob===p.git_blob);
 check("role actual bytes "+role,hash.bytes===a.bytes&&hash.sha256===a.sha256&&hash.git_blob===a.git_blob);
}
check("all actual check results successful",report.actual_checks.length===report.checks_passed&&report.actual_checks.every(x=>x.pass));
check("six full API maps",Object.keys(report.full_public_types).length===6&&Object.entries(report.full_public_types).every(([k,v])=>report.full_expanded_types[k]===v));
check("four genuine paired sources",report.selected_sources.length===4&&report.selected_sources.every(x=>x.source.commit===x.audit.commit));
check("all 26 accepted excluded",report.accepted_targets_excluded.length===26&&new Set(report.accepted_targets_excluded).size===26);
check("no reviewer native or original operation",Object.values(report.reviewer_operations).every(x=>x===0)&&report.native_acceptance===false);
check("independence disclosure",report.independence_disclosure.current_control_or_source_edit===false&&report.reviewer!==report.control_author);
return {schema:"p196-static-current-report-contract-check-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,controller_invoked:false};
}
