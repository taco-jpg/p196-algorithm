function checkClockReviewReport(R,I,H){
 const checks=[],ck=(name,ok)=>checks.push({name,passed:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ns="P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations",names=["actual196_outer_six_impossible_at_five_six_seven","actual196_three_ten_fourteen_clock_complete_continuations"],endpoints=names.map(n=>ns+"."+n),types=[I.types.finite,I.types.full];
 ck("standard source API schema",R.schema==="p196-independent-source-api-review-v1");
 ck("source pass native pending",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.native_acceptance===false);
 ck("current source reviewed",R.reviewed_commit===I.current_pair.sha&&R.source_origin_commit===I.current_pair.sha&&R.audit_origin_commit===I.current_pair.sha);
 ck("actual author final",R.author_documentary_final===I.author_documents.final_metadata.sha);
 ck("exact module and endpoints",R.module===ns&&eq(R.endpoints,endpoints));
 ck("complete two audited types",R.explicit_imported_types===2&&R.full_type_count===2);
 ck("source pins",R.source.bytes===I.source.pin.bytes&&R.source.sha256===I.source.pin.sha256&&R.source.git_blob===I.source.pin.git_blob&&R.source.commit===I.current_pair.sha);
 ck("audit pins",R.audit.bytes===I.audit.pin.bytes&&R.audit.sha256===I.audit.pin.sha256&&R.audit.git_blob===I.audit.pin.git_blob&&R.audit.commit===I.current_pair.sha);
 for(let i=0;i<2;i++){const e=endpoints[i],t=types[i];ck("argument count "+e,R.explicit_argument_counts[e]===I.types.callers[i].length);ck("argument order "+e,eq(R.argument_order[e],I.types.callers[i]));ck("raw source type "+e,R.raw_public_types[e]===t);ck("raw audit type "+e,R.raw_expanded_types[e]===t);ck("trimmed source type "+e,R.full_public_types[e]===t.trim());ck("trimmed audit type "+e,R.full_expanded_types[e]===t.trim());ck("raw type pin "+e,eq(R.raw_type_pins[e],H(t)));ck("trimmed type pin "+e,eq(R.trimmed_type_pins[e],H(t.trim())));}
 ck("all full types literal",R.full_expanded_audit_matches_public_type_byte_for_byte===true&&R.raw_public_and_audit_byte_identical===true);
 ck("strict context",R.strict_options.autoImplicit===false&&R.strict_options["Elab.async"]===false&&R.strict_options["linter.unusedVariables"]===true);
 ck("positive fresh checks no blocker",R.checks_passed>0&&R.checks_failed===0&&eq(R.blockers,[])&&eq(R.candidate_corrections,[]));
 ck("actual complementary baseline review",I.baseline_review&&R.dependency_review.commit===I.baseline_review.metadata.sha&&R.dependency_review.pin.git_blob===I.baseline_review.pin.git_blob);
 ck("independent reviewer distinct",R.reviewer==="R134 /root/verification_access"&&R.source_author==="R126 /root/earlier_witness_source"&&R.independence.current_source_authorship===false);
 ck("two exact direct imports",eq(R.direct_imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ThreeTenFourteenAcceptedContinuations"]));
 for(const key of ["lean","native","accepted_proof_replay","scalar_census","original_terminal_requests","original_parser_replay","original_archive_requests","original_binary_requests","ref_changes"])ck("zero "+key,R.operations[key]===0);
 ck("no elaboration claim",R.parsing_or_elaboration_claim===false&&R.original196_status==="UNDECIDED");
 return{schema:"p196-independent-source-api-report-contract-checks-v1",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks};
}
