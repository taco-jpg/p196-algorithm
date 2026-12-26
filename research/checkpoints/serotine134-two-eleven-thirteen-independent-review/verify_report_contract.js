function checkReport(R,I,S,H,P){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(name,pass)=>checks.push({name,pass:!!pass});
 const ep=I.module+"."+I.endpoint,p=P.declarations(I.source.content).find(x=>!x.private),a=P.auditExamples(I.audit.content)[0],args=P.explicitArguments(p.raw_type);
 add("schema",R.schema==="p196-independent-source-api-review-v1");
 add("status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("reviewed actual R1",R.reviewed_commit===I.source.commit&&I.source.commit===I.audit.commit);
 add("module and sole endpoint",R.module===I.module&&eq(R.endpoints,[ep]));
 add("full1",R.explicit_imported_types===1);
 for(const role of ["source","audit"]){
  const x=I[role],r=R[role],h=H(x.content);
  add(role+" immutable origin",r.commit===x.commit&&r.path===x.path);
  add(role+" complete bytes",r.bytes===h.bytes&&r.bytes===x.pin.bytes);
  add(role+" sha256",r.sha256===h.sha256&&r.sha256===x.pin.sha256);
  add(role+" both git aliases",r.git_blob===h.git_blob&&r.git_blob_sha1===h.git_blob&&x.reported_git===h.git_blob);
 }
 add("complete raw source type",R.raw_public_types[ep]===p.raw_type);
 add("complete raw audit type",R.raw_expanded_types[ep]===a.raw_type);
 add("complete trimmed source type",R.full_public_types[ep]===p.raw_type.trim());
 add("complete trimmed audit type",R.full_expanded_types[ep]===a.raw_type.trim());
 add("literal raw and expanded flags",R.raw_public_and_audit_byte_identical===true&&R.full_expanded_audit_matches_public_type_byte_for_byte===true&&p.raw_type===a.raw_type);
 add("all thirteen ordered callers",eq(R.argument_order[ep],args)&&R.explicit_argument_counts[ep]===13&&args.length===13);
 add("actual169 static checks",R.checks_passed===S.passed&&R.checks_failed===S.failed&&S.passed===169&&S.failed===0&&eq(R.checks,S.checks.map(x=>({name:x.id,pass:x.status==="PASS"}))));
 add("zero current blockers",R.blockers.length===0&&R.source_corrections_requested.length===0);
 add("native and parse pending",R.native_acceptance===false&&R.lean_parse_verified===false);
 add("expected axioms not executed claim",eq(R.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 add("current reviewer not author",R.source_author==="Root95"&&R.reviewer==="R134 / verification_access"&&R.independence.current_source_authorship===false);
 add("upstream and accepted-donor authorship disclosed",R.independence.upstream_FiveTwoSix_author===true&&R.independence.accepted_FiveThreeSeven_source_author===true);
 add("no independent-discovery claim",R.independence.independent_discovery===false&&R.independence.prior_outline_received===true);
 add("preventive finding preserved",R.resolved_static_finding.classification===I.lint_delta.classification&&R.resolved_static_finding.current_pair===R.reviewed_commit&&R.resolved_static_finding.byte_delta===1);
 add("bound8 obligation preserved",R.source_new_scalar_proofs===1&&R.bound_extension.new_mathematical_obligation===true&&R.bound_extension.current.whole===I.bound_delta.current.whole);
 add("no scalar replay or original operation",R.reviewer_new_scalar_diagnostics===0&&R.original_endpoint_requests===0&&R.accepted_proof_reruns===0&&Object.values(R.operation_counts).every(x=>x===0));
 add("sixteen explicit findings",R.findings.length===16&&R.findings.every(x=>typeof x.statement==="string"&&x.statement.length>0));
 add("reviewer-only observation correction retained",R.reviewer_correction_history.length===1&&R.reviewer_correction_history[0].source_or_audit_change===false);
 add("not a P196 decision",R.original196_status==="UNDECIDED");
 return {schema:"p196-independent-source-review-report-contract-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
