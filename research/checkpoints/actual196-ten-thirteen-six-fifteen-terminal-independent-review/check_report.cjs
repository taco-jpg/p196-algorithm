function checkTask49Report(R,I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const A=I.source.api,B=I.binding.binding;
 ck("schema",R.schema==="p196-independent-source-api-review-v1");
 ck("status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("reviewer",R.reviewer==="Root95 /root");
 ck("source_commit",R.reviewed_commit===B.source_origin_commit&&R.source_origin===B.source_origin_commit&&R.source_origin_commit===B.source_origin_commit);
 ck("audit_commit",R.audit_origin===B.audit_origin_commit&&R.audit_origin_commit===B.audit_origin_commit);
 ck("source_complete_pin",eq(R.source,B.source)&&eq(H(I.source.source),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,R.source[k]]))));
 ck("audit_complete_pin",eq(R.audit,B.audit)&&eq(H(I.source.audit),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,R.audit[k]]))));
 ck("current_author_final",R.author_final===I.binding.actual_final.sha);
 ck("full_api_module",R.module===A.module);
 for(const k of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck(k,eq(R[k],A[k]));
 ck("counts_numeric",R.explicit_imported_types===2&&R.full_type_count===2&&R.full_endpoint_count===2);
 ck("representation",R.source_review_representation==="standard-endpoint-maps-trimmed");
 ck("full_imported_expansion",R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const e of A.endpoints){ck("raw_pin:"+e,eq(R.raw_type_pins[e],H(A.raw_public_types[e])));ck("full_pin:"+e,eq(R.full_type_pins[e],H(A.full_public_types[e])));}
 ck("current_review_counts",R.checks_passed===234&&R.source_checks_passed===198&&R.current_binding_checks_passed===36&&R.checks_failed===0);
 ck("findings_complete",Array.isArray(R.findings)&&R.findings.length===12&&R.findings.every(x=>x.id&&x.finding));
 ck("prior_participation_disclosed",R.reviewer_participation.includes("Task44")&&R.reviewer_participation.includes("not R134"));
 ck("no_census_or_author_replay",R.author_checks_replayed===false&&R.scalar_diagnostics_replayed===false);
 ck("author_attributed",R.attributed_author_checks===320);
 ck("no_native_acceptance",R.native_acceptance===false&&R.original196_status==="UNDECIDED");
 ck("zero_native_original_operations",Object.values(R.operations).every(x=>x===0));
 ck("parent_genuine_current",eq(R.parent_current_genuine,I.binding.current_status.parent.genuine_report));
 ck("no_blockers",eq(R.blockers,[]));
 return C;
}
module.exports={checkTask49Report};
