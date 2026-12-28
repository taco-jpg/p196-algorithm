function reviewTask51Report(R,I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 ck("schema",R.schema==="p196-independent-source-api-review-v1");ck("status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("current_commit",R.reviewed_commit===I.actual_source.sha&&R.source_origin===I.actual_source.sha&&R.source_origin_commit===I.actual_source.sha&&R.audit_origin===I.actual_source.sha&&R.audit_origin_commit===I.actual_source.sha);
 ck("source_pin",eq(Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,R.source[k]])),H(I.source)));
 ck("audit_pin",eq(Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,R.audit[k]])),H(I.audit)));
 ck("current_author",R.author_final===I.actual_final.sha);
 for(const k of ["module","endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck(k,eq(R[k],I.api[k]));
 ck("numeric_three",R.explicit_imported_types===3&&R.full_type_count===3&&R.full_endpoint_count===3);
 ck("representation",R.source_review_representation==="standard-endpoint-maps-trimmed"&&R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const e of I.api.endpoints)ck("raw_pin:"+e,eq(R.raw_type_pins[e],H(I.api.raw_public_types[e])));
 ck("review_counts",R.checks_passed===91&&R.checks_failed===0&&eq(R.blockers,[]));
 ck("fourteen_findings",R.findings.length===14);
 ck("participation_disclosed",R.reviewer_participation.includes("Task50")&&R.reviewer_participation.includes("did not author"));
 ck("author_attributed_not_replayed",R.author_checks_attributed===134&&R.author_checks_replayed===false&&R.scalar_censuses===0);
 ck("native_pending",R.native_acceptance===false&&R.original196_status==="UNDECIDED");
 return C;
}
module.exports={reviewTask51Report};
