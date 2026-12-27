function checkReport(R,I,C,H,P){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pub=P.declarations(I.source.content).find(x=>!x.private),aud=P.auditExamples(I.audit.content)[0],fp=I.full_endpoint;
 ck("standard genuine source/API schema",R.schema==="p196-independent-source-api-review-v1");
 ck("current source PASS/native pending",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("actual paired origins",R.reviewed_commit===I.source.commit&&I.source.commit===I.audit.commit);
 ck("actual author docs/final",R.reviewed_author_documents===I.publication.docs_metadata.sha&&R.reviewed_author_final===I.publication.final_metadata.sha);
 ck("exact module/full1 endpoint",R.module===I.module&&eq(R.endpoints,[fp])&&R.explicit_imported_types===1);
 for(const role of ["source","audit"]){const f=I[role],pin=H(f.content);
  ck(role+" immutable origin",R[role].commit===f.commit&&R[role].path===f.path);
  ck(role+" bytes/SHA256",R[role].bytes===pin.bytes&&R[role].sha256===pin.sha256);
  ck(role+" both Git aliases",R[role].git_blob===pin.git_blob&&R[role].git_blob_sha1===pin.git_blob);
 }
 ck("complete raw source map",eq(R.raw_public_types,{[fp]:pub.raw_type}));
 ck("complete raw audit map",eq(R.raw_expanded_types,{[fp]:aud.raw_type}));
 ck("complete trimmed source map",eq(R.full_public_types,{[fp]:pub.raw_type.trim()}));
 ck("complete trimmed audit map",eq(R.full_expanded_types,{[fp]:aud.raw_type.trim()}));
 ck("literal exact type flags",R.full_expanded_audit_matches_public_type_byte_for_byte===true&&R.raw_public_and_audit_byte_identical===true);
 ck("all13 ordered callers",eq(R.argument_order,{[fp]:P.explicitArguments(pub.raw_type)})&&eq(R.explicit_argument_counts,{[fp]:13}));
 ck("Foundation-only direct import",eq(R.direct_imports,["P196.Foundations.LychrelDigitSums"]));
 ck("complete paired reads",R.source_read_completely===true&&R.audit_read_completely===true);
 ck("209 current independent checks exact",eq(R.checks,C.checks)&&R.checks_passed===209&&R.checks_failed===0&&C.checks_passed===209&&C.checks_failed===0);
 ck("no blockers or source edits",R.blockers.length===0&&R.source_corrections_requested.length===0);
 ck("no native or parse claim",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_native_axioms===null);
 ck("expected axioms are unobserved inventory",eq(R.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 ck("current author/reviewer distinct",R.source_author==="Root95"&&R.independence.authored_current_source===false&&R.independence.supplied_current_source_or_scalar_proof===false);
 ck("shared preliminary and record-lookup disclosure",R.independence.received_root_preliminary_classification===true&&R.independence.accepted_four_receipt_lookup_supplied===true&&R.independence.independent_discovery_claim===false);
 ck("upstream participation disclosed",R.independence.authored_upstream_eighteen_five_four===true&&R.independence.reviewed_upstream_nine_even===true);
 ck("twelve literal accepted declarations",R.literal_accepted_declarations.length===12&&R.literal_accepted_declarations.every(x=>x.complete_current_and_donor_declarations_identical===true));
 for(const [suffix,src,receipt]of [["FourElevenThirteenAffineIncomingProfile",I.actual_four_donor,I.actual_four_acceptance],["FiveNineNineIncomingProfile",I.actual_five_donor,I.actual_five_acceptance]]){
  const d=R.accepted_donors.find(x=>x.module.endsWith("."+suffix)),N=JSON.parse(receipt.content);
  ck(suffix+" exact saved record",eq(d.record,N.accepted.find(x=>x.module===d.module)));
  ck(suffix+" complete source/acceptance pins",d.source.sha256===H(src.content).sha256&&d.source.git_blob===H(src.content).git_blob&&d.acceptance.sha256===H(receipt.content).sha256&&d.acceptance.git_blob===H(receipt.content).git_blob);
 }
 ck("author62 checks attribution only",R.author_checks_attributed.checks_passed===62&&R.author_checks_attributed.executed_by_this_reviewer===false);
 ck("two new scalar proofs separately identified",eq(R.source_new_scalar_proofs,["ng_four_even_third","growing_four_even_third"]));
 ck("saved new diagnostics not reexecuted",R.author_scalar_diagnostics_attributed.nongrowing.assignments===304&&R.author_scalar_diagnostics_attributed.nongrowing.antecedents===4&&R.author_scalar_diagnostics_attributed.growing.assignments===1216&&R.author_scalar_diagnostics_attributed.growing.antecedents===13&&R.author_scalar_diagnostics_attributed.author_execution_count===1&&R.author_scalar_diagnostics_attributed.executed_by_this_reviewer===false);
 ck("twenty-two findings exact",eq(R.findings,I.findings)&&R.findings.length===22);
 ck("actual SAME predecessor scope",R.mathematical_outcome.same_predecessor_fields===8&&R.mathematical_outcome.same_time==="k-1"&&R.mathematical_outcome.positive_predecessor_clock_assumed===false);
 ck("current and parent minimum width5",R.mathematical_outcome.minimum_current_width===5&&R.mathematical_outcome.minimum_parent_width===5);
 ck("all candidate text versions bound",R.input_custody.complete_candidate_file_versions===14);
 ck("actual pair/docs/final changes exact",eq(R.input_custody.actual_pair_delta,I.publication.pair_delta.files)&&eq(R.input_custody.actual_docs_delta,I.publication.docs_delta.files)&&eq(R.input_custody.actual_final_delta,I.publication.final_delta.files));
 ck("no reviewer/source correction",R.reviewer_correction_history.length===0);
 ck("no native/original/proof/diagnostic actions",R.reviewer_new_scalar_diagnostics===0&&R.accepted_proof_reruns===0&&R.original_endpoint_requests===0&&Object.values(R.operation_counts).every(x=>x===0));
 ck("no orbit or later-consumer claim",R.original196_status==="UNDECIDED"&&R.mathematical_outcome.occurrence_claim===false&&R.mathematical_outcome.global_obstruction_claim===false&&R.mathematical_outcome.later_consumer_authored===false);
 return {schema:"p196-r134-four-eleven-even-third-report-contract-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
