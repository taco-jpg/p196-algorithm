
function verifyOneNineSevenReport(r,R){
 const checks=[],need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 need("schema",r.schema==="p196-independent-source-api-review-v1");need("status",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 need("reviewed_pair",r.reviewed_commit===R.source.commit&&r.source.commit===r.audit.commit);
 need("module",r.module===R.module);need("full1",eq(r.endpoints,[R.endpoint]));
 need("source_exact_role",eq(r.source,R.source));need("audit_exact_role",eq(r.audit,R.audit));
 need("source_git_alias",r.source.git_blob_sha1===r.source.git_blob);need("audit_git_alias",r.audit.git_blob_sha1===r.audit.git_blob);
 need("complete_public_map",eq(r.full_public_types,R.publicTypes));need("complete_audit_map",eq(r.full_expanded_types,R.expandedTypes));
 need("raw_map_equality",eq(r.raw_public_types,R.rawPublic)&&eq(r.raw_expanded_types,R.rawExpanded)&&eq(r.raw_public_types,r.raw_expanded_types));
 need("all_nine_callers",r.explicit_argument_counts[R.endpoint]===9&&eq(r.argument_order[R.endpoint],R.args));
 need("expanded_full_audit_flag",r.full_audit===true&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
 need("genuine_independence",r.independent_of_source_author===true&&r.reviewer_agent==="/root/incoming_repair_gate"&&r.source_author==="R126 /root/earlier_witness_source");
 need("no_source_edits",r.source_or_audit_edits_by_reviewer===false&&r.source_correction_required===false&&r.requested_source_changes.length===0);
 need("native_pending",r.native_acceptance===false&&r.native_axiom_output_status==="PENDING_NO_CURRENT_NATIVE_EXECUTION");
 need("actual_check_accounting",r.checks_passed===R.checks.length&&r.checks_failed===0&&eq(r.checks,R.checks)&&r.blockers.length===0);
 need("twelve_separate_findings",r.findings.length===12&&r.findings.every(f=>f.status==="PASS"));
 need("no_native_original_or_census_action",r.operations.native_executions===0&&r.operations.original_endpoint_requests===0&&r.operations.binary_reads===0&&r.operations.independent_scalar_census_executions===0&&r.operations.ref_mutations===0);
 return checks;
}

