function checkReport(R,I,C,H,P){
 const K=[],ck=(name,pass)=>K.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pub=P.declarations(I.source.content).filter(x=>!x.private),aud=P.auditExamples(I.audit.content),api=JSON.parse(I.api.content),mr=JSON.parse(I.current_main_review.content);
 ck("genuine source/API schema",R.schema==="p196-independent-source-api-review-v1");
 ck("PASS/native pending status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("actual paired origin",R.reviewed_commit===I.source.commit&&R.reviewed_commit===I.audit.commit);
 ck("exact author docs/final",R.reviewed_author_documents===I.publication.docs_metadata.sha&&R.reviewed_author_final===I.publication.final_metadata.sha);
 ck("module and two full endpoints",R.module===api.module&&eq(R.endpoints,api.public_endpoints)&&R.explicit_imported_types===2);
 for(const role of["source","audit"]){const f=I[role],p=H(f.content);ck(role+" immutable locator",R[role].commit===f.commit&&R[role].path===f.path);ck(role+" complete bytes/hash",R[role].bytes===p.bytes&&R[role].sha256===p.sha256);ck(role+" both Git aliases",R[role].git_blob===p.git_blob&&R[role].git_blob_sha1===p.git_blob);}
 for(let i=0;i<2;i++){const e=api.public_endpoints[i];ck("full raw source map "+i,R.raw_public_types[e]===pub[i].raw_type);ck("full raw audit map "+i,R.raw_expanded_types[e]===aud[i].raw_type);ck("full trimmed source/audit maps "+i,R.full_public_types[e]===pub[i].raw_type.trim()&&R.full_expanded_types[e]===aud[i].raw_type.trim());ck("all exact ordered callers "+i,eq(R.argument_order[e],P.explicitArguments(pub[i].raw_type))&&R.explicit_argument_counts[e]===[9,13][i]);}
 ck("literal type equality flags",R.full_expanded_audit_matches_public_type_byte_for_byte===true&&R.raw_public_and_audit_byte_identical===true);
 ck("exact direct imports",eq(R.direct_imports,api.direct_imports));
 ck("complete source/audit reads",R.source_read_completely===true&&R.audit_read_completely===true);
 ck("239 current independent checks exact",eq(R.checks,C.checks)&&R.checks_passed===239&&C.checks_passed===239&&R.checks_failed===0&&C.checks_failed===0);
 ck("zero source blocker or correction",R.blockers.length===0&&R.source_corrections_requested.length===0);
 ck("no native or Lean parsing claim",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_native_axioms===null);
 ck("expected standard axioms only",eq(R.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 ck("current reviewer not source author",R.independence.authored_current_source===false&&R.source_author==="R126 / earlier_witness_source");
 ck("prior helper locator and Root outline disclosed",R.independence.prior_helper_locator_assistance===true&&R.independence.root_preliminary_outline_disclosed===true&&R.independence.independent_discovery_claim===false);
 ck("ten accepted whole declarations",R.literal_accepted_declarations.length===10&&R.literal_accepted_declarations.every(x=>x.actual_whole_text_identical&&x.documented_whole_text_identical));
 ck("two actual accepted donor bindings",R.accepted_donors.length===2&&R.accepted_donors.every((d,i)=>d.source.sha256===H(I.dependencies["donor_"+i].content).sha256&&d.actual_accepted_record.source_sha256===d.source.sha256&&d.proof_execution===0&&d.binary_reads===0));
 ck("exact main provider source/full type",R.current_public_provider.source.sha256===H(I.dependencies.provider_source.content).sha256&&R.current_public_provider.full_raw_type===P.declarations(I.dependencies.provider_source.content).find(x=>!x.private).raw_type);
 ck("actual main genuine report binding",R.current_public_provider.genuine_source_report.sha256===H(I.current_main_review.content).sha256&&R.current_public_provider.genuine_status===mr.status&&R.current_public_provider.genuine_checks===137&&R.current_public_provider.genuine_contract_checks===20);
 ck("main native and portable custody remain pending",R.current_public_provider.native_acceptance===false&&R.current_public_provider.portable_object_ready===false);
 ck("precise positive-time width5 obstruction",R.mathematical_outcome.standalone.clock==="0<k"&&R.mathematical_outcome.standalone.width==="W=5"&&eq(R.mathematical_outcome.standalone.prefix,[2,18,18]));
 ck("precise stronger-clock width consumer",R.mathematical_outcome.consumer.clock==="2<=k"&&R.mathematical_outcome.consumer.conclusion==="6<=W"&&R.mathematical_outcome.consumer.public_provider_unchanged===true);
 ck("twenty separate manual findings",eq(R.findings,I.findings)&&R.findings.length===20);
 ck("zero new scalar proof/census",R.source_new_scalar_proofs===0&&R.reviewer_new_scalar_diagnostics===0&&R.author_checks_attributed.new_scalar_diagnostics===0);
 ck("author99 attributed not executed",R.author_checks_attributed.checks_passed===99&&R.author_checks_attributed.executed_by_this_reviewer===false);
 ck("reviewer-only boundary correction preserved",R.reviewer_correction_history.length===1&&R.reviewer_correction_history[0].initial_checks_failed===1&&R.reviewer_correction_history[0].forward_inverse_exact===true&&R.reviewer_correction_history[0].candidate_source_changed===false);
 ck("actual documentary join not false old receipt claim",R.input_custody.documentary_join_added_paths===24&&R.input_custody.main_receipt_failed_sole_parent_plan_preserved===true&&R.input_custody.historical_occupancy_chunk_bodies_read===0);
 ck("source read recovery explicit",R.access_recovery.audit_initial_contents_404===true&&R.access_recovery.audit_known_utf8_blob_recovered===true&&R.access_recovery.actual_complete_git_path_chain_authenticated===true);
 ck("zero restricted operations",R.original_endpoint_requests===0&&R.accepted_proof_reruns===0&&Object.values(R.operation_counts).every(x=>x===0));
 ck("P196 remains unresolved",R.original196_status==="UNDECIDED"&&R.mathematical_outcome.global_prefix_exclusion_claim===false&&R.mathematical_outcome.occurrence_claim===false);
 return{schema:"p196-r134-five-thirteen-width-five-report-contract-v1",status:K.every(x=>x.pass)?"PASS":"BLOCKED",checks_passed:K.filter(x=>x.pass).length,checks_failed:K.filter(x=>!x.pass).length,checks:K};
}
