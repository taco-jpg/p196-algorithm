function checkReportContract(R,C,A,I,M,H){
 const checks=[],c=(name,ok)=>checks.push({name,passed:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 c("current schema",R.schema==="p196-independent-source-api-review-v1");
 c("source-only status",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.native_acceptance===false&&R.native_status==="PENDING");
 c("distinct current reviewer",R.reviewer==="R134 /root/verification_access"&&R.source_author==="R126 /root/earlier_witness_source");
 c("actual reviewed source",R.reviewed_commit===M.source.sha&&R.source_snapshot===M.source.sha&&R.source_origin_commit===M.source.sha);
 c("actual audit authority",R.audit_origin_commit===M.source.sha&&R.audit.commit===M.source.sha);
 c("actual author final parent",R.author_documentary_final===M.final.sha&&R.publication.planned_sole_parent===M.final.sha);
 c("complete source pin",eq(pin(R.source),I.files.candidate_source.pin)&&R.source.git_blob_sha1===R.source.git_blob);
 c("complete audit pin",eq(pin(R.audit),I.files.candidate_audit.pin)&&R.audit.git_blob_sha1===R.audit.git_blob);
 c("literal source path",R.source.path===A.source.path&&R.source.commit===A.source.commit);
 c("literal audit path",R.audit.path===A.audit.path&&R.audit.commit===A.audit.commit);
 c("exact module",R.module===A.module);
 c("exact endpoint vector",eq(R.endpoints,A.endpoints.map(x=>x.name)));
 c("complete2 imported types",R.full_type_count===2&&R.explicit_imported_types===2);
 for(const e of A.endpoints){
  c("exact full public type "+e.name,R.full_public_types[e.name]===e.raw_public_type.trim()&&R.full_public_types[e.name]===C.full_trimmed_types[e.name]);
  c("exact raw public type "+e.name,R.raw_public_types[e.name]===e.raw_public_type&&R.raw_public_types[e.name]===C.full_raw_types[e.name]);
  c("full literal expanded audit "+e.name,R.full_expanded_types[e.name]===e.raw_expanded_audit_type.trim()&&R.raw_expanded_types[e.name]===e.raw_expanded_audit_type);
  c("complete caller vector "+e.name,R.explicit_argument_counts[e.name]===e.explicit_arguments&&eq(R.argument_order[e.name],e.callers));
  c("raw UTF8 pin "+e.name,eq(R.raw_type_pins[e.name],H(e.raw_public_type)));
  c("trimmed UTF8 pin "+e.name,eq(R.trimmed_type_pins[e.name],H(e.raw_public_type.trim())));
 }
 c("literal type equality flag",R.full_expanded_audit_matches_public_type_byte_for_byte===true&&R.raw_public_and_audit_byte_identical===true);
 c("direct imports",eq(R.direct_imports,A.direct_imports)&&eq(R.imports,A.direct_imports));
 c("strict options",eq(R.strict_options,{autoImplicit:false,"Elab.async":false,"linter.unusedVariables":true}));
 c("current158 checks",R.checks_passed===158&&C.checks_passed===158&&R.checks_failed===0&&C.checks_failed===0&&eq(R.checks,C.checks));
 c("fifteen complete findings",R.findings_count===15&&R.findings.length===15&&R.findings.every(x=>x.result==="PASS"&&x.detail.length>100));
 c("no blocker or candidate correction",R.blockers.length===0&&R.candidate_corrections.length===0&&R.publication.source_or_audit_modified===false);
 c("accepted source and head remain distinct",R.inherited_accepted_dependencies.sixteen_nine.source_origin==="b2a263211b7d0a933f9f6413f717ea5d516fd5b1"&&R.inherited_accepted_dependencies.sixteen_nine.native_head==="69d3144b6272c143248d405166be63b25fd41235"&&R.inherited_accepted_dependencies.sixteen_nine.historical_source_packet==="7e2391dca963a2da877daf0e29f9574d28cb979c");
 c("saved accepted633 is inherited",R.inherited_accepted_dependencies.sixteen_nine.saved_native_total.passed===633&&R.inherited_accepted_dependencies.sixteen_nine.object_body_read===false);
 c("pending private template not imported",R.inherited_accepted_dependencies.private_template.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.inherited_accepted_dependencies.private_template.direct_import===false&&R.inherited_accepted_dependencies.private_template.accepted_claim===false);
 c("authorship qualification",R.independence.current_source_authorship===false&&R.independence.current_source_edits===false&&R.independence.prior_work.includes("f84e993")&&R.independence.prior_work.includes("e600ecc"));
 c("author108 kept separate",R.author_checks.passed===108&&R.author_checks.failed===0&&R.author_checks.current_review_credit===0&&R.author_checks.node_or_lean_invocation===false);
 c("reviewer-only historical correction",R.reviewer_correction.initial_checks.passed===157&&R.reviewer_correction.initial_checks.failed===1&&R.reviewer_correction.candidate_changes===0);
 c("complete41 plus10 custody",R.custody.current_author_files===41&&R.custody.fresh_external_full_text_reads===10&&R.custody.input_parts===16&&eq(R.custody.exact_additions,[2,38,1]));
 c("no original native proof or census action",Object.values(R.operations).every(x=>x===0)&&R.custody.opaque_object_body_reads===0);
 c("no elaboration or closure claim",R.parsing_or_elaboration_claim===false&&R.original196_status==="No closure or occurrence result claimed.");
 c("explicit limitations",R.limitations.length===4&&R.limitations[0].includes("not compiler"));
 return {schema:"p196-r134-sixteen-small-clock-report-contract-v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks};
}
