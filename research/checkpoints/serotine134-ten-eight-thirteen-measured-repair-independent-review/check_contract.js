function checkReport(R,C,I,H){
 const checks=[],c=(n,p)=>checks.push({name:n,passed:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),e=C.endpoint,pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 c("schema",R.schema==="p196-independent-source-api-review-v1");
 c("source API pending",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.native_acceptance===false&&R.native_status==="PENDING");
 c("actual reviewed source",R.reviewed_commit===I.metadata.pair.sha&&R.source_snapshot===I.metadata.pair.sha&&R.source_origin_commit===I.metadata.pair.sha);
 c("actual author final parent",R.author_documentary_final===I.metadata.author_final.sha&&R.publication.planned_sole_parent===I.metadata.author_final.sha);
 for(const [role,key]of [["source","current_source"],["audit","original_audit"]]){
  c(role+" complete pin",eq(pin(R[role]),I.records[key].pin)&&R[role].git_blob_sha1===R[role].git_blob);
  c(role+" exact authority",R[role].commit===I.records[key].origin.commit&&R[role].path===I.records[key].origin.path);
 }
 c("audit original authority unchanged",R.audit_origin_commit===I.original_audit_authority.commit&&R.audit_origin_commit==="731cb0a0dd1300fc43bbc033bc4c8fc47aa51ada");
 c("audit copy not new authority",R.documentary_audit_copy.authoritative===false&&R.documentary_audit_copy.commit===I.metadata.pair.sha);
 c("full1 endpoint",R.endpoints.length===1&&R.endpoints[0]===e&&R.full_type_count===1&&R.explicit_imported_types===1);
 c("module exact",e.startsWith(R.module+"."));
 c("full7 callers",R.explicit_argument_counts[e]===7&&eq(R.argument_order[e],["k","W","d","hcanon","h0","h1","h2"]));
 c("raw type exact",R.raw_public_types[e]===C.raw_type&&R.raw_expanded_types[e]===C.raw_type);
 c("trimmed type exact",R.full_public_types[e]===C.trimmed_type&&R.full_expanded_types[e]===C.trimmed_type);
 c("raw UTF8 pin",eq(R.raw_type_pins[e],H(C.raw_type))&&R.raw_type_pins[e].bytes===1617);
 c("trimmed UTF8 pin",eq(R.trimmed_type_pins[e],H(C.trimmed_type))&&R.trimmed_type_pins[e].bytes===1611);
 c("whole audit flags",R.raw_public_and_audit_byte_identical&&R.full_expanded_audit_matches_public_type_byte_for_byte);
 c("literal imports",eq(R.imports,R.direct_imports)&&R.imports.length===5);
 c("print commands",eq(R.source_axiom_commands,[e])&&eq(R.audit_axiom_commands,[e]));
 c("full reads no elaboration",R.source_read_completely&&R.audit_read_completely&&R.lean_parse_verified===false);
 c("current111 no failure",R.checks_passed===111&&R.checks_failed===0&&C.checks_passed===111&&C.checks_failed===0&&eq(R.checks,C.checks));
 c("twelve findings",R.findings_count===12&&R.findings.length===12&&R.findings.every(x=>x.result==="PASS"));
 c("no further correction",R.blockers.length===0&&R.source_corrections_requested.length===0&&R.candidate_corrections.length===0);
 c("exact two frame delta",eq(R.exact_delta.frames,I.frames)&&R.exact_delta.total_bytes_added===17&&R.exact_delta.whole_unchanged_declarations===21);
 c("private proof and public type retained",R.exact_delta.private_proof_body_unchanged&&R.exact_delta.public_type_changed===false&&R.exact_delta.audit_changed===false);
 c("historical original authorship disclosed",R.historical_source_author==="R134 /root/verification_access"&&R.independence.historical_source_authorship&&R.independence.current_repair_authorship===false);
 c("Root authored current repair",R.source_author==="Root95 /root"&&R.reviewer==="R134 /root/verification_access");
 c("prior independent mathematics inherited",R.inherited_mathematical_review.reviewer==="Incoming /root/incoming_repair_gate"&&R.inherited_mathematical_review.current_review_credit===0&&R.inherited_mathematical_review.rerun===false);
 c("prior delta inherited",R.inherited_delta_review.current_review_credit===0&&R.inherited_delta_review.rerun===false);
 c("author10 plus10 separate",R.author_checks.semantic_checks===10&&R.author_checks.structural_reproducer_checks===10&&R.author_checks.current_review_credit===0&&R.author_checks.lean_invocation===false);
 c("native failure exact identity",R.measured_failure.identity.run_id===52137135594&&R.measured_failure.partition.failed[0]===R.module);
 c("original diagnostic source qualified",R.measured_failure.root_reported_parser.source==="Root95 handoff"&&R.measured_failure.diagnostic_log_body_read===false);
 c("no forbidden operation",Object.values(R.operations).every(x=>x===0));
 c("no observed current native axiom",R.observed_native_axioms===null);
 c("no occurrence closure claim",R.original196_status==="No closure or actual-occurrence claim.");
 c("no reviewer source edit",R.publication.source_or_audit_modified_by_reviewer===false&&R.independence.current_source_edits===false);
 return {schema:"p196-r134-measured10813-contract-v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks};
}
