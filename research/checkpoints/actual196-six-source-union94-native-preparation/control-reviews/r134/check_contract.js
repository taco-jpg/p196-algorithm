function checkSixReviewContract(report,contract,root,meta,H){
 const checks=[],c=(name,ok)=>checks.push({name,passed:!!ok}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 c("current runtime report schema",report.schema===contract.required_report_schema);
 c("current source-only status",report.status===contract.required_status);
 c("actual reviewed core",report.reviewed_commit===contract.reviewed_commit&&report.reviewed_commit==="7638d53c5a6e78b7289f4de9c327a153460c7b49");
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])c("contract value "+k,report[k]===contract[k]);
 for(const[k,v]of Object.entries(contract.required_literals))c("required literal "+k,same(report[k],v));
 c("positive current independent checks",report.checks_passed===803&&report.checks_failed===0&&report.independent_components.runtime===673&&report.independent_components.received_protocol===61&&report.independent_components.source_selection===69);
 c("distinct substantive current reviewer",typeof report.reviewer==="string"&&report.reviewer.trim().length>0&&report.reviewer!==root.reviewer);
 c("root current core and status",root.reviewed_commit===report.reviewed_commit&&root.schema===report.schema&&root.status===report.status&&root.checks_failed===0&&root.checks_passed===31);
 for(const[role,p]of Object.entries(contract.roles))c("exact role across both controls "+role,same(report[role],p)&&same(root[role],p));
 c("author final then Root control lineage",meta.root_report.sha==="0daa681db37deb97fb69c0a89ea37ebce51de81b"&&meta.root_report.parents.length===1&&meta.root_report.parents[0].sha==="7d4f08b5c7b971b15023f941f11cfb2c5b1c70fe"&&meta.root_final.sha==="d9b9a47199347117f33b9734be4f972edf4e3524"&&meta.root_final.parents.length===1&&meta.root_final.parents[0].sha===meta.root_report.sha);
 c("actual full Root report pin",same(H(meta.root_report_text),{bytes:141209,sha256:"c4603e6a63a12ae6540c054678b647ca9d55aa1623f98ef2d9ad4a01f9088471",git_blob:"d124c791df73189d37c676f88772a8fa0031ce50"}));
 c("separate historical and author counts",report.author_reproduction.checks_passed===509&&report.author_reproduction.generated_files===56&&report.author_binding_reproduction.checks_passed===38&&report.historical_protocol_checks===54&&report.historical_protocol_checks_in_current_count===0);
 c("no current restoration or native claim",report.native_acceptance===false&&report.runtime_restoration_status==="PENDING"&&report.python_executions===0&&report.lean_executions===0&&report.original_endpoint_requests===0&&report.saved_log_body_reads===0&&report.opaque_payload_reads===0&&report.ref_mutations===0);
 c("authorship disclosures complete",report.authorship_disclosure.receiver_installer_author==="R134"&&report.authorship_disclosure.current_runtime_author==="Incoming"&&report.authorship_disclosure.independent_scope==="Current Incoming runtime integration and exact authority transport");
 return {schema:"p196-r134-six-current-control-contract-checks-v1",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks};
}
