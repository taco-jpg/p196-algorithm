function check(r,i,R,pin){
 const checks=[],add=(name,p)=>checks.push({name,pass:p===true});
 add("standard schema",r.schema==="p196-independent-source-api-review-v1");
 add("source-only PASS status",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false);
 add("exact reviewed source pair",r.reviewed_commit===i.pair);
 add("both exact paired origins",r.source.commit===i.pair&&r.audit.commit===i.pair);
 add("source complete identity",r.source.bytes===i.source.bytes&&r.source.sha256===i.source.sha256&&r.source.git_blob_sha1===i.source.git_blob_sha1&&r.source.git_blob===r.source.git_blob_sha1);
 add("audit complete identity",r.audit.bytes===i.audit.bytes&&r.audit.sha256===i.audit.sha256&&r.audit.git_blob_sha1===i.audit.git_blob_sha1&&r.audit.git_blob===r.audit.git_blob_sha1);
 add("ordered full2 FQNs",JSON.stringify(r.endpoints)===JSON.stringify(i.api.endpoints));
 add("all full public types",JSON.stringify(r.full_public_types)===JSON.stringify(R.full_public_types));
 add("all full expanded types",JSON.stringify(r.full_expanded_types)===JSON.stringify(R.full_expanded_types));
 add("all raw maps exact",JSON.stringify(r.raw_public_types)===JSON.stringify(R.raw_public_types)&&JSON.stringify(r.raw_expanded_types)===JSON.stringify(R.raw_expanded_types));
 add("strict equality flag truthful",r.full_expanded_audit_matches_public_type_byte_for_byte===true&&r.endpoints.every(n=>r.raw_public_types[n]===r.raw_expanded_types[n]));
 add("full2 nine-caller frames",r.endpoints.every(n=>r.explicit_argument_counts[n]===9&&r.argument_order[n].length===9));
 add("no blockers and correct actual check counts",r.blockers.length===0&&r.checks_failed===0&&r.checks_passed===R.checks_passed);
 add("honest independence and action boundaries",r.independence_disclosure.includes("donor")&&r.native_actions===0&&r.scalar_census_invocations===0&&r.original_endpoint_actions===0&&r.ref_mutations===0);
 return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}
