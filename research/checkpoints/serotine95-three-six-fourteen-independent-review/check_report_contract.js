function checkReportContract(I,R,M,F) {
 const out=[],add=(name,pass)=>out.push({name,pass:!!pass});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("native source review schema",M.schema==="p196-independent-source-api-review-v1");
 add("native pending pass status",M.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("actual reviewed pair",M.reviewed_commit===I.pair);
 add("exact module and endpoint",M.module===R.module&&same(M.endpoints,R.endpoints));
 for(const role of ["source","audit"]){
  add(role+" exact origin",M[role].commit===I.pair&&M[role].path===I[role].path);
  add(role+" exact bytes and SHA",M[role].bytes===I[role].bytes&&M[role].sha256===I[role].sha256);
  add(role+" both Git aliases",M[role].git_blob===I[role].git_blob&&M[role].git_blob_sha1===I[role].git_blob);
 }
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])add("complete exact "+k,same(M[k],R[k]));
 add("literal full source audit equality flag",M.full_expanded_audit_matches_public_type_byte_for_byte===true&&same(M.full_public_types,M.full_expanded_types));
 add("literal raw source audit equality flag",M.raw_public_and_audit_byte_identical===true&&same(M.raw_public_types,M.raw_expanded_types));
 add("full1 and raw/trim convention",M.explicit_imported_types===1&&M.raw_type_bytes===204&&M.trimmed_type_bytes===198);
 add("exact direct imports both aliases",same(M.direct_imports,R.direct_imports)&&same(M.imports,R.direct_imports));
 add("executed independent check totals",M.checks_passed===R.checks_passed&&M.checks_failed===0&&R.checks_failed===0);
 add("all independent checks actually pass",R.checks.length===R.checks_passed&&R.checks.every(x=>x.pass===true));
 add("manual findings separate and complete",M.mathematical_findings_count===17&&F.length===17&&same(M.mathematical_findings,F));
 add("no source blockers or requested correction",M.blockers.length===0&&M.source_corrections_requested.length===0);
 add("complete source and audit read flags",M.source_read_completely===true&&M.audit_read_completely===true);
 add("native and Lean parse remain pending",M.native_acceptance===false&&M.lean_parse_verified===false&&M.observed_native_axioms===null);
 add("only expected standard axioms",same(M.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 add("actual author documentation",M.candidate_documentation.commit===I.docs_commit&&M.candidate_documentation.final===I.author_final&&M.candidate_documentation.source_audit_unchanged===true);
 add("independent reviewer and author distinct",M.reviewer==="Incoming /root/incoming_repair_gate"&&M.source_author==="R134 /root/verification_access");
 add("shared contribution and prior donor roles disclosed",M.independence_disclosure===I.reviewer_context.independence_disclosure&&M.independence_disclosure.includes("not independent discovery"));
 add("author checks not accumulated",M.author_checks.checks_passed===147&&M.author_checks.executed_by_reviewer===false);
 add("no prohibited execution or acquisitions",["scalar_census_invocations","accepted_proof_reexecutions","native_actions","original_endpoint_actions","original_log_requests","binary_reads","ref_mutations","intake_actions"].every(k=>M[k]===0));
 add("current native cohort unmodified",M.current_native_cohort_modified===false);
 add("P196 undecided",M.original196_status==="UNDECIDED"&&M.P196_status==="UNDECIDED");
 add("complete input read scope",M.read_scope.candidate_file_versions===25&&M.read_scope.fresh_saved_provider_texts===11&&M.read_scope.cached_complete_foundation===1);
 add("failed Contents read explicitly retained",same(M.read_qualification,I.read_qualification)&&M.read_qualification.source_contents_error.status==="rejected");
 return {checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};
}
