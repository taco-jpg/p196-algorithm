function checkNative117Report(report,contract,checks,root){
 const rows=[],ck=(name,v)=>rows.push({name,passed:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("current exact report schema",report.schema===contract.required_report_schema);
 ck("current source/native-pending status",report.status===contract.required_status&&report.native_acceptance===false);
 ck("actual reviewed source core",report.reviewed_commit===contract.reviewed_commit&&report.reviewed_commit==="af78dcf521d4ac0a1feab9b87c7258a573766139");
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ck("exact selected "+k,report[k]===contract[k]);
 for(const[k,v]of Object.entries(contract.required_literals))ck("current literal "+k,eq(report[k],v));
 for(const[k,v]of Object.entries(contract.roles))ck("current role "+k,eq(report[k],v)&&eq(root[k],v));
 ck("whole current566 checks",report.checks_passed===checks.checks_passed&&checks.checks_passed===566&&checks.checks_failed===0&&report.checks_failed===0);
 ck("distinct current reviewer",typeof report.reviewer==="string"&&report.reviewer.trim()&&report.reviewer!==root.reviewer&&root.reviewed_commit===report.reviewed_commit);
 ck("current exact source-bound contract",contract.source_identity_binding_pending===false&&Object.keys(contract.roles).length===52);
 ck("current findings and disclosure",report.findings.length===14&&typeof report.authorship_disclosure==="string"&&report.authorship_disclosure.includes("R134"));
 return {schema:"p196-native117-independent-report-contract-checks-v1",status:rows.every(x=>x.passed)?"PASS":"FAIL",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows,qualification:"Report/preflight contract checks are separate from566 substantive current source/metadata checks."};
}
