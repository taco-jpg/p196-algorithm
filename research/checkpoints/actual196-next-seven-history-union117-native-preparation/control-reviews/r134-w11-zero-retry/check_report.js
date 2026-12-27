function checkExplicitZeroReport(report,contract,current,binding,root){
 const checks=[],test=(name,pass)=>checks.push({name,passed:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 test("current schema and pending native status",report.schema===contract.required_report_schema&&report.status===contract.required_status&&report.native_acceptance===false);
 test("exact current source core",report.reviewed_commit===contract.reviewed_commit&&report.reviewed_commit==="f443a3094737188294c7449b53adf6074c728985");
 test("fixed complete counts and descriptor",["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"].every(k=>report[k]===contract[k]));
 test("all required exact literals",Object.entries(contract.required_literals).every(([k,v])=>eq(report[k],v)));
 test("all52 role pins equal distinct current Root control",Object.keys(contract.roles).length===52&&Object.entries(contract.roles).every(([k,v])=>eq(report[k],v)&&eq(root[k],v)));
 test("current121 plus14 zero-failure components",current.checks_passed===121&&binding.checks_passed===14&&current.checks_failed===0&&binding.checks_failed===0&&report.checks_passed===135&&report.checks_failed===0);
 test("distinct actual current reviewers",report.reviewer.trim()&&report.reviewer!==root.reviewer&&root.reviewed_commit===report.reviewed_commit&&root.checks_failed===0);
 test("source-bound contract has no activation identity",contract.source_identity_binding_pending===false&&contract.current_approval===null&&contract.future_activation_base===null);
 test("nine findings and explicit role disclosure",report.findings.length===9&&report.authorship_disclosure.includes("R134")&&report.authorship_disclosure.includes("Root")&&report.authorship_disclosure.includes("native117_retry"));
 test("selected source mirror qualification explicit",report.source_audit_changed===false&&report.source_audit_changed_semantics.startsWith("Relative to the failed runtime"));
 test("separate inherited and author results",report.inherited_control.checks_passed===123&&report.inherited_control.report_contract_checks===12&&report.author_results.source_checks===507&&report.author_results.actual_parent_normalization===14&&report.author_results.documentary_binding===12);
 test("current source review and original audit",report.current_w11_source_review.checks_passed===28&&report.current_w11_source_review.report_contract_checks===17&&report.current_w11_source_review.reviewed_commit==="cdab7505376c38aaf40eb62ee4570618c7e956de"&&report.current_w11_source_review.original_audit_commit==="0deb5686023c895e8702182f240da76c662602a9");
 test("exact actual-parent unfreeze authority",report.actual_parent_normalization.approved_parent==="39b7a3d060b5c1b805073ad66e35bf68e8c8fe76"&&eq(report.actual_parent_normalization.freeze_fields,contract.freeze_fields));
 test("no original proof native opaque or ref actions",Object.values(report.operations).every(v=>v===0));
 return{schema:"p196-native117-explicit-zero-retry-report-contract-v1",checks_passed:checks.filter(r=>r.passed).length,checks_failed:checks.filter(r=>!r.passed).length,checks};
}
