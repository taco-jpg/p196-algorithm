function verifyElevenNineReport(r,R){
 const c=[],n=(id,v)=>{c.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 n("schema",r.schema==="p196-independent-source-api-review-v1");n("status",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 n("reviewed_pair",r.reviewed_commit===r.source.commit&&r.reviewed_commit===r.audit.commit);
 n("module",r.module===R.module);n("full1",r.endpoints.length===1);
 n("source_sha_alias",r.source.git_blob_sha1===R.pins.source.git_blob);n("audit_sha_alias",r.audit.git_blob_sha1===R.pins.audit.git_blob);
 n("source_bytes",r.source.bytes===16856);n("audit_bytes",r.audit.bytes===2542);
 n("complete_public_map",JSON.stringify(r.full_public_types)===JSON.stringify(R.publicTypes));n("complete_audit_map",JSON.stringify(r.full_expanded_types)===JSON.stringify(R.expandedTypes));
 n("raw_map_equality",JSON.stringify(r.raw_public_types)===JSON.stringify(r.raw_expanded_types));n("nine_callers",r.explicit_argument_counts[R.endpoint]===9);
 n("full_audit_flag",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
 n("independent_reviewer",r.reviewer_agent==="/root/incoming_repair_gate"&&r.source_author==="R126 / earlier_witness_source"&&r.independent_of_source_author===true);
 n("no_edits",r.source_or_audit_edits_by_reviewer===false);n("source_pending",r.native_acceptance===false);
 n("checks_zero_failure",r.checks_failed===0&&r.blockers.length===0);n("twelve_findings",r.findings.length===12);
 n("no_native_original_calls",r.operations.native_executions===0&&r.operations.original_endpoint_requests===0);
 return c;
}
