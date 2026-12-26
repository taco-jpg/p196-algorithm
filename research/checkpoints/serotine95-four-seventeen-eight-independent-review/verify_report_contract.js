function verifySourceReport(report,i,result,H){
 const checks=[],add=(name,v)=>checks.push({name,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("native source-review schema",report.schema==="p196-independent-source-api-review-v1");
 add("source pass native pending status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("current paired reviewed commit",report.reviewed_commit===i.config.pair);
 add("actual module and endpoint",report.module===result.module&&eq(report.endpoints,result.endpoints));
 for(const name of ["source","audit"]){
  const r=report[name],a=i[name],p=H(a.content);
  add(name+" exact origin",r.commit===a.commit&&r.path===a.path);
  add(name+" whole actual pin",r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob===p.git_blob&&r.git_blob_sha1===p.git_blob);
 }
 for(const name of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])add("complete actual "+name,eq(report[name],result[name]));
 add("raw and expanded equality flags",report.full_expanded_audit_matches_public_type_byte_for_byte===true&&report.raw_public_and_audit_byte_identical===true);
 add("actual full nine callers",eq(report.explicit_argument_counts,result.explicit_argument_counts)&&eq(report.argument_order,result.argument_order));
 add("actual Foundation only imports",eq(report.direct_imports,["P196.Foundations.LychrelDigitSums"]));
 add("actual complete check result",report.checks_passed===result.checks_passed&&report.checks_failed===0&&result.checks_failed===0);
 add("no current source blocker",report.blockers.length===0&&report.source_corrections_requested.length===0);
 add("current native remains unobserved",report.native_acceptance===false&&report.observed_native_axioms===null);
 add("current expected allowed axioms",eq(report.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 add("full source and audit read",report.source_read_completely===true&&report.audit_read_completely===true);
 add("current document origins",report.candidate_documentation.commit===i.config.docs&&report.candidate_documentation.final===i.config.final);
 add("accepted reuse exact twelve",report.literal_private_reuse.length===12&&eq(report.literal_private_reuse,result.donors));
 add("two actual accepted source records",eq(report.accepted_donor_bindings,result.accepted_donor_bindings));
 add("review authority stays static",Object.values(report.operations).every(x=>x===0));
 add("original196 unresolved",report.original196_status==="UNDECIDED");
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
