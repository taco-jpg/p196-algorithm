
function checkTask19Report(R,C,I){
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
 ck("standard current review schema and status",R.schema==="p196-independent-source-api-review-v1"&&R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.native_acceptance===false&&eq(R.blockers,[]));
 ck("exact reviewed/source origin",R.reviewed_commit===I.files.source.origin.commit&&R.source_origin===R.reviewed_commit&&R.source.commit===R.source_origin);
 ck("complete source identity",R.source.path===I.files.source.origin.path&&["bytes","sha256","git_blob"].every(k=>R.source[k]===I.files.source.pin[k]));
 ck("original audit authority",R.audit_origin===I.files.audit.origin.commit&&R.audit.commit===R.audit_origin&&R.audit.path===I.files.audit.origin.path&&["bytes","sha256","git_blob"].every(k=>R.audit[k]===I.files.audit.pin[k]));
 ck("exact endpoints",eq(R.endpoints,Object.keys(C.maps.full_public_types)));
 ck("exact imported count and complete counts",Number.isInteger(R.explicit_imported_types)&&R.explicit_imported_types===5&&R.full_type_count===5&&R.full_endpoint_count===5);
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("complete report "+k,eq(R[k],C.maps[k]));
 ck("complete imported type equality flag",R.full_expanded_audit_matches_public_type_byte_for_byte===true&&eq(R.full_public_types,R.full_expanded_types)&&eq(R.raw_public_types,R.raw_expanded_types));
 ck("exact caller map",eq(R.explicit_argument_counts,C.explicit_argument_counts));
 ck("exact argument vectors",eq(R.argument_order,C.argument_order));
 ck("genuine checks attributed separately",R.checks_passed===C.passed&&R.checks_failed===C.failed&&C.passed===86&&C.failed===0&&R.author_checks_attributed.original_task19===61&&R.author_checks_attributed.replayed_by_reviewer===false);
 ck("limited prior scalar consultation disclosed",R.participant_disclosure.prior_related_scalar_consultation===true&&R.participant_disclosure.reviewer_authored_current_source===false&&R.participant_disclosure.reviewer_edited_current_source===false&&R.participant_disclosure.independence_scope.length>100);
 ck("exact candidate repair resolved",R.resolved_candidate_correction.status==="RESOLVED_IN_ACTUAL_CORRECTED_SOURCE"&&R.resolved_candidate_correction.corrected_source_core===R.reviewed_commit&&R.resolved_candidate_correction.deleted_bytes===15&&R.resolved_candidate_correction.public_types_changed===false&&R.resolved_candidate_correction.audit_changed===false);
 ck("ten substantive current findings",R.genuine_review_findings.length===10&&R.genuine_review_findings.every(f=>f.status.endsWith("_PASS")&&f.finding.length>80));
 ck("no native or original activity",R.native_processes===0&&R.original_requests===0&&R.opaque_body_reads===0&&R.ref_mutations===0&&R.accepted_proof_replays===0&&R.new_scalar_enumerations===0&&R.new_graph_census_executions===0);
 ck("no closed-family or original196 claim",R.original196_status==="UNDECIDED"&&R.source_status==="SOURCE_ONLY_UNCOMPILED"&&R.limitations.length===4);
 return{schema:"p196-task19-genuine-report-contract-checks-v1",passed:checks.length,failed:0,checks};
}
export {checkTask19Report};
