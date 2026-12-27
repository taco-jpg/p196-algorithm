function verifyReport(R,E,I) {
 const C=[],a=(name,pass)=>C.push({name,pass:!!pass}),s=R.source,u=R.audit,e=E.endpoint;
 a("native source review schema",R.schema==="p196-independent-source-api-review-v1");
 a("native source status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 a("paired actual origin",R.reviewed_commit===I.metadata.pair.sha&&s.commit===u.commit);
 a("complete source role pin",s.bytes===21194&&s.git_blob==="afa5ace84e6a829a91ca471a4ebb52896ddaec96");
 a("complete audit role pin",u.bytes===3294&&u.git_blob==="c9a0f35fccad4cdd516d02a8d963ef3516508ece");
 a("exact full1 endpoint",R.endpoints.length===1&&R.explicit_imported_types===1);
 a("full raw imported header equality",R.raw_public_types[e]===R.raw_expanded_types[e]);
 a("full trimmed imported header equality",R.full_public_types[e]===R.full_expanded_types[e]);
 a("explicit thirteen callers",R.explicit_argument_counts[e]===13&&R.argument_order.length===13);
 a("source170-plus independent checks",R.checks_passed===172&&R.checks_failed===0);
 a("no source blockers",R.blockers.length===0&&R.source_corrections_requested.length===0);
 a("native pending separate",R.native_acceptance===false&&R.lean_parse_verified===false);
 a("correct actual author final",R.author_receipt_custody.commit==="de8e170d9c158833d375c558acb47a12795ab7e8");
 a("all23 complete current files",R.source_document_files_completely_read===23);
 a("all20 mathematical findings",R.manual_findings_count===20);
 a("source authorship and shared outline disclosed",R.source_author==="R134"&&R.independence.root_supplied_preliminary_mathematical_branches);
 a("author178 counts separate",R.author_checks_attributed.checks_passed===178);
 a("reviewer schema correction preserved",R.reviewer_corrections.length===1);
 a("no diagnostic/proof/native/ref execution",R.new_scalar_diagnostics_reexecuted===0&&R.accepted_proof_replays===0&&R.native_actions===0&&R.ref_mutations===0);
 a("P196 undecided",R.original196_status==="UNDECIDED");
 return C;
}
