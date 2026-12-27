function checkRetryReport(report,contract,checks,root){
 const rows=[],ck=(name,pass)=>rows.push({name,passed:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("current schema and pending native status",report.schema===contract.required_report_schema&&report.status===contract.required_status&&report.native_acceptance===false);
 ck("exact current source core",report.reviewed_commit===contract.reviewed_commit&&report.reviewed_commit==="43d0e88a6b54e57d51e5298a47241047ef15be4c");
 ck("fixed complete counts and descriptor",["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"].every(k=>report[k]===contract[k]));
 ck("all required exact literals",Object.entries(contract.required_literals).every(([k,v])=>eq(report[k],v)));
 ck("all52 current role pins equal actual Root control",Object.keys(contract.roles).length===52&&Object.entries(contract.roles).every(([k,v])=>eq(report[k],v)&&eq(root[k],v)));
 ck("current checks123 and zero failures",checks.checks_passed===123&&checks.checks_failed===0&&report.checks_passed===123&&report.checks_failed===0);
 ck("distinct current reviewers",typeof report.reviewer==="string"&&report.reviewer.trim()&&report.reviewer!==root.reviewer&&root.reviewed_commit===report.reviewed_commit);
 ck("honest actual source-bound contract",contract.source_identity_binding_pending===false&&contract.current_approval===null&&contract.future_activation_base===null);
 ck("nine findings and authorship disclosure",report.findings.length===9&&report.authorship_disclosure.includes("R134")&&report.authorship_disclosure.includes("Root"));
 ck("source mirror qualification explicit",report.source_audit_changed===false&&report.source_audit_changed_semantics.includes("Relative to the failed runtime"));
 ck("separate historical and author counters",report.inherited_control.checks_passed===566&&report.author_results.source_checks===506&&report.current_w11_source_review.checks_passed===43);
 ck("no original proof or ref actions",Object.values(report.operations).every(v=>v===0));
 return{schema:"p196-native117-retry-independent-report-contract-v1",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows};
}
