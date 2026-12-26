function verifyReviewContract(report,contract,result){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 check("required schema",report.schema===contract.required_schema);
 check("required status",report.status===contract.required_status);
 check("exact reviewed source core",report.reviewed_commit===contract.reviewed_commit&&report.source_snapshot===contract.source_snapshot);
 for(const k of ["new_module_count","new_endpoint_count","new_native_stages","old_module_count","target_descriptor_sha256"])check(k,report[k]===contract[k]);
 check("preserved source reviews",report.source_api_reviews_preserved===true&&report.source_audit_changed===false);
 check("zero blockers",eq(report.blockers,[])&&report.checks_failed===0&&report.checks_passed===result.checks_passed);
 for(const[role,pin]of Object.entries(contract.roles))check("exact role "+role,eq(report[role],pin)&&eq(report.input_roles[role],pin));
 check("independent current control author",report.reviewer_agent==="/root/incoming_repair_gate"&&report.control_author==="R134 / verification_access"&&report.independent_of_control_author===true&&report.source_or_gate_edits===false);
 check("full endpoint map count",Object.keys(report.full_public_types).length===3&&eq(report.full_public_types,result.full_public_types)&&eq(report.full_expanded_types,result.full_expanded_types));
 check("actual source role count",report.complete_type_bindings.length===3&&eq(report.complete_type_bindings,result.source_bindings));
 check("truthful pending runtime",report.operations.native_actions===0&&report.operations.compiler_actions===0&&report.operations.checker_replays===0&&report.operations.accepted_proof_reexecutions===0);
 check("no original object or intake operation",report.operations.original_endpoint_requests===0&&report.operations.binary_reads===0&&report.operations.intake_invocations===0&&report.operations.production_validator_invocations===0);
 check("no activation or ref mutation",report.operations.activation===0&&report.operations.ref_changes===0);
 check("original partial cohort not promoted",report.original_import_extension.original_cohort_status==="FAILED"&&report.original_import_extension.cohort_receipt===null&&report.original_import_extension.original_partition.accepted.length===1);
 check("original trace and key remain null",report.original_import_extension.trace===null&&report.original_import_extension.canonical_replay_key===null);
 return{schema:"p196-incoming-next-three-report-contract-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks};
}
