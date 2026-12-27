function checkReport(R,I,C,H,P){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pub=P.declarations(I.source.content).find(x=>!x.private),aud=P.auditExamples(I.audit.content)[0];
 const N=JSON.parse(I.actual_acceptance.content);
 ck("native-format genuine source/API schema",R.schema==="p196-independent-source-api-review-v1");
 ck("source PASS with native pending",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("actual reviewed source pair",R.reviewed_commit===I.source.commit&&R.reviewed_commit===I.audit.commit);
 ck("actual author documentation and final",R.reviewed_author_documents===I.publication.docs_metadata.sha&&R.reviewed_author_final===I.publication.final_metadata.sha);
 ck("exact module and sole full endpoint",R.module===I.module&&eq(R.endpoints,[I.full_endpoint]));
 ck("one complete imported public statement",R.explicit_imported_types===1);
 for(const role of ["source","audit"]){
   const f=I[role],pin=H(f.content);
   ck(role+" exact immutable origin",R[role].commit===f.commit&&R[role].path===f.path);
   ck(role+" complete bytes and SHA256",R[role].bytes===pin.bytes&&R[role].sha256===pin.sha256);
   ck(role+" both Git aliases exact",R[role].git_blob===pin.git_blob&&R[role].git_blob_sha1===pin.git_blob);
 }
 ck("raw full source map",eq(R.raw_public_types,{[I.full_endpoint]:pub.raw_type}));
 ck("raw full audit map",eq(R.raw_expanded_types,{[I.full_endpoint]:aud.raw_type}));
 ck("trimmed complete source map",eq(R.full_public_types,{[I.full_endpoint]:pub.raw_type.trim()}));
 ck("trimmed complete audit map",eq(R.full_expanded_types,{[I.full_endpoint]:aud.raw_type.trim()}));
 ck("literal raw and trimmed flags",R.full_expanded_audit_matches_public_type_byte_for_byte===true&&R.raw_public_and_audit_byte_identical===true);
 ck("all thirteen explicit callers",eq(R.argument_order,{[I.full_endpoint]:P.explicitArguments(pub.raw_type)})&&eq(R.explicit_argument_counts,{[I.full_endpoint]:13}));
 ck("Foundation-only direct import",eq(R.direct_imports,["P196.Foundations.LychrelDigitSums"]));
 ck("source and audit completely read",R.source_read_completely===true&&R.audit_read_completely===true);
 ck("all current independent checks exact",eq(R.checks,C.checks)&&R.checks_passed===176&&R.checks_failed===0&&C.checks_passed===176&&C.checks_failed===0);
 ck("zero source blockers or requested corrections",R.blockers.length===0&&R.source_corrections_requested.length===0);
 ck("native and parsing claims remain pending",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_native_axioms===null);
 ck("expected standard axioms are not observed claim",eq(R.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 ck("reviewer is not current author",R.independence.authored_current_source===false&&R.source_author==="Root95");
 ck("upstream authorship disclosed",R.independence.authored_upstream_EighteenFiveFour===true);
 ck("current scalar participation boundary",R.independence.current_new_scalar_derivation_supplied_before_publication===false&&R.independence.independent_current_source_and_mathematics_review===true);
 ck("eleven actual literal donor declarations",R.accepted_donor.literal_declarations.length===11&&R.accepted_donor.literal_declarations.every(x=>x.complete_current_and_donor_declarations_identical));
 ck("partial accepted authority retained",R.accepted_donor.acceptance_status===N.status&&R.accepted_donor.whole_cohort_native_acceptance===false&&eq(R.accepted_donor.partition,N.partition));
 ck("actual saved accepted record exact",eq(R.accepted_donor.actual_accepted_record,N.accepted[0]));
 ck("author checks only attributed",R.author_checks_attributed.checks_passed===54&&R.author_checks_attributed.executed_by_this_reviewer===false);
 ck("once-only author diagnostic not rerun",R.author_scalar_diagnostic_attributed.assignments===304&&R.author_scalar_diagnostic_attributed.antecedents===4&&R.author_scalar_diagnostic_attributed.author_execution_count===1&&R.author_scalar_diagnostic_attributed.executed_by_this_reviewer===false);
 ck("eighteen manual findings separate",eq(R.findings,I.findings)&&R.findings.length===18);
 ck("all eight SAME outputs retained",R.mathematical_outcome.same_predecessor_fields===8&&R.mathematical_outcome.same_time==="k-1");
 ck("width five deliberately retained",R.mathematical_outcome.minimum_width===5&&R.mathematical_outcome.width5==="b=1; both c bits retained");
 ck("no source or diagnostic correction",R.reviewer_correction_history.length===0);
 ck("no accepted proof or original operation",R.reviewer_new_scalar_diagnostics===0&&R.accepted_proof_reruns===0&&R.original_endpoint_requests===0&&Object.values(R.operation_counts).every(x=>x===0));
 ck("not a P196 resolution",R.original196_status==="UNDECIDED"&&R.mathematical_outcome.occurrence_claim===false&&R.mathematical_outcome.global_obstruction_claim===false);
 return {schema:"p196-r134-nine-even-third-report-contract-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
