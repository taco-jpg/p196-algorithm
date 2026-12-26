function verifyResidualFourReport(report,contract,result){
 const checks=[],norm=v=>v&&typeof v==="object"?Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),check=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 check("required schema",report.schema===contract.required_schema);
 check("required status",report.status===contract.required_status);
 check("exact reviewed source core",report.reviewed_commit===contract.reviewed_commit&&report.source_snapshot===contract.source_snapshot);
 for(const k of ["new_module_count","new_endpoint_count","new_native_stages","old_module_count","target_descriptor_sha256"])check(k,report[k]===contract[k]);
 check("source reviews preserved",report.source_api_reviews_preserved===true&&report.source_audit_changed===false);
 check("zero current blockers",eq(report.blockers,[])&&report.checks_failed===0&&report.checks_passed===result.checks_passed);
 for(const[role,p]of Object.entries(contract.roles))check("exact input role "+role,eq(report[role],p)&&eq(report.input_roles[role],p));
 check("independent current control author",report.reviewer_agent==="/root/incoming_repair_gate"&&report.control_author==="R134 / verification_access"&&report.independent_of_control_author===true&&report.source_or_gate_edits===false);
 check("five complete endpoint maps",Object.keys(report.full_public_types).length===5&&eq(report.full_public_types,result.full_public_types)&&eq(report.full_expanded_types,result.full_expanded_types)&&eq(report.raw_public_types,result.raw_public_types)&&eq(report.raw_expanded_types,result.raw_expanded_types));
 check("four actual source roles",report.complete_type_bindings.length===4&&eq(report.complete_type_bindings,result.source_bindings));
 check("truthful pending runtime",report.operations.native_actions===0&&report.operations.compiler_actions===0&&report.operations.checker_replays===0&&report.operations.accepted_proof_reexecutions===0);
 check("zero original and binary operations",report.operations.original_endpoint_requests===0&&report.operations.binary_reads===0&&report.operations.intake_invocations===0&&report.operations.production_validator_invocations===0);
 check("zero activation and ref mutation",report.operations.activation===0&&report.operations.ref_changes===0);
 check("partial original and null trace kept",report.original_import_reuse.ninefour_original_cohort_status==="FAILED"&&report.original_import_reuse.ninefour_cohort_receipt===null&&report.original_import_reuse.trace===null&&report.original_import_reuse.canonical_replay_key===null);
 check("preceding accepted proof excluded",report.preceding_native_result.accepted_module_count===2&&report.preceding_native_result.accepted_endpoint_count===3&&report.preceding_native_result.partition.accepted.every(m=>!report.targets.some(t=>t.module===m)));
 check("own source uses actual external peer",report.source_authors[1].author.startsWith("Incoming")&&report.source_authors[1].genuine_reviewer==="Root95"&&report.complete_type_bindings[1].genuine_peer.commit==="fb0d455e69353ded2337c1b0819c9083341a7ad7");
 check("all22 accepted targets remain excluded",report.preceding_native_result.known_accepted_targets_excluded.length===22&&report.preceding_native_result.known_accepted_targets_excluded.every(m=>!report.targets.some(t=>t.module===m)));
 return{schema:"p196-incoming-residual-four-report-contract-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks};
}
