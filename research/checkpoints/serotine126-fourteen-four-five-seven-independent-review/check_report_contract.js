function check(r,i,R){
 const checks=[],add=(name,p)=>checks.push({name,pass:p===true});
 add("standard schema",r.schema==="p196-independent-source-api-review-v1");
 add("source-only current status",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false);
 add("exact reviewed pair",r.reviewed_commit===i.pair);
 add("both paired origins",r.source.commit===i.pair&&r.audit.commit===i.pair);
 add("source complete identity and aliases",r.source.bytes===i.source.bytes&&r.source.sha256===i.source.sha256&&r.source.git_blob_sha1===i.source.git_blob_sha1&&r.source.git_blob===r.source.git_blob_sha1);
 add("audit complete identity and aliases",r.audit.bytes===i.audit.bytes&&r.audit.sha256===i.audit.sha256&&r.audit.git_blob_sha1===i.audit.git_blob_sha1&&r.audit.git_blob===r.audit.git_blob_sha1);
 const api=JSON.parse(i.docs["API_BINDINGS.json"].content);
 add("sole full FQN",r.endpoints.length===1&&JSON.stringify(r.endpoints)===JSON.stringify(api.endpoints));
 add("complete public type map",JSON.stringify(r.full_public_types)===JSON.stringify(R.full_public_types));
 add("complete expanded type map",JSON.stringify(r.full_expanded_types)===JSON.stringify(R.full_expanded_types));
 add("all literal raw maps",JSON.stringify(r.raw_public_types)===JSON.stringify(R.raw_public_types)&&JSON.stringify(r.raw_expanded_types)===JSON.stringify(R.raw_expanded_types));
 add("strict equality truthful",r.full_expanded_audit_matches_public_type_byte_for_byte===true&&r.endpoints.every(n=>r.raw_public_types[n]===r.raw_expanded_types[n]));
 add("full thirteen caller frame",r.endpoints.every(n=>r.explicit_argument_counts[n]===13&&JSON.stringify(r.argument_order[n])===JSON.stringify(R.argument_order[n])));
 add("current counts and no blockers",r.checks_passed===R.checks_passed&&r.checks_failed===0&&r.blockers.length===0);
 add("provider authorship and no forbidden action",r.independence_disclosure.includes("R126 authored both provider sources")&&r.native_actions===0&&r.original_endpoint_actions===0&&r.scalar_census_invocations===0&&r.ref_mutations===0);
 return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}
