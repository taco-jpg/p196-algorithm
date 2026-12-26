function checkFourSeventeenReport(C,I,R,H){
 const checks=[],add=(id,b)=>checks.push({id,status:b?"PASS":"FAIL"}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),a=R.api;
 add("standard source/API schema",C.schema==="p196-independent-source-api-review-v1");
 add("native pending status",C.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("paired source and audit origins",C.reviewed_commit===I.identity.pair&&C.source.commit===I.identity.pair&&C.audit.commit===I.identity.pair&&C.source_origin_commit===I.identity.pair&&C.audit_origin_commit===I.identity.pair);
 add("one full endpoint",C.module===a.module&&eq(C.endpoints,[a.endpoint])&&C.explicit_imported_types===1);
 for(const role of ["source","audit"]){
  const q=H(I[role]);add(role+" full pin",C[role].bytes===q.bytes&&C[role].sha256===q.sha256&&C[role].git_blob===q.git_blob&&C[role].git_blob_sha1===q.git_blob);
  add(role+" whole read and snapshot",C[role+"_read_completely"]===true&&C[role+"_snapshot"]===I.identity.pair);
  add(role+" exact paired path",C[role].path===I.api[role].path);
 }
 add("actual raw full type maps",C.raw_public_types[a.endpoint]===a.raw_public_type&&C.raw_expanded_types[a.endpoint]===a.raw_audit_type);
 add("actual trimmed full type maps",C.full_public_types[a.endpoint]===a.full_public_type&&C.full_expanded_types[a.endpoint]===a.full_audit_type);
 add("full byte equality flags",C.full_expanded_audit_matches_public_type_byte_for_byte===true&&C.raw_public_and_audit_byte_identical===true);
 add("literal eleven caller frame",C.explicit_argument_counts[a.endpoint]===11&&C.public_argument_counts[a.endpoint]===11&&eq(C.argument_order[a.endpoint],a.argument_names));
 add("raw1321 and trim1315",C.raw_type_pins[a.endpoint].bytes===1321&&C.trimmed_type_pins[a.endpoint].bytes===1315);
 add("both import fields exact",eq(C.direct_imports,a.imports)&&eq(C.imports,a.imports));
 add("qualified axiom command resolution",eq(C.source_axiom_commands,[a.source_axiom_command])&&eq(C.resolved_source_axiom_commands,[a.endpoint])&&eq(C.audit_axiom_commands,[a.endpoint]));
 add("executed static counts",C.checks_passed===R.checks_passed&&C.checks_failed===0&&C.failed_checks.length===0);
 add("fourteen mathematical findings",C.mathematical_findings_count===14&&C.mathematical_findings.length===14&&C.mathematical_findings.every(x=>x.status==="PASS"));
 add("no blocker or requested source change",C.blockers.length===0&&C.requested_source_edits.length===0&&C.reviewer_source_edits===0);
 add("historical donor authorship disclosed",C.reviewer_independence.prior_participation.length===3&&C.reviewer_independence.current_source_or_audit_authored_by_reviewer===false);
 add("thirteen exact donors",C.accepted_private_reuse.exact_private_declarations===13&&C.accepted_private_reuse.declarations.length===13);
 add("both saved acceptance bindings",C.accepted_private_reuse.accepted_bindings.length===2&&C.accepted_private_reuse.actual_complete_external_reads.length===4);
 add("complete documentary snapshot",C.current_publication.docs.sha===I.identity.docs&&C.current_publication.final.sha===I.identity.final&&C.current_publication.document_readbacks.length===19);
 add("old fourth-premise gap retained",C.existing_public_applicability_gap.unjustified_fourth_premise_added===false&&C.exact_same_history.fourth_current_column_assumed===false);
 add("z0 retains width5",C.exact_same_history.z_zero.width_five_retained===true&&C.exact_same_history.z_zero.width==="5 ≤ W and W ≠ 6");
 add("z1 retains both wrap arms",C.exact_same_history.z_one.both_wrap_arms_retained&&C.exact_same_history.z_one.width_six==="W=6 → a=1");
 add("one SAME history selection",C.exact_same_history.new_actual_predecessor_selections===1&&C.exact_same_history.whole_column_join);
 add("author failures truthfully attributed",C.author_failed_checks_preserved.original_passed===120&&C.author_failed_checks_preserved.original_failed===11&&C.author_failed_checks_preserved.source_changed===false&&C.author_checks_attributed.executed_by_reviewer===false);
 add("no native or parser acceptance",C.native_acceptance===false&&C.lean_parser_execution===false&&C.observed_native_axioms===null);
 add("no proof or scalar replay",C.scalar_census_invocations===0&&C.accepted_proof_reexecutions===0&&C.new_scalar_diagnostics_reexecuted===0);
 add("no delegated runtime or ref operations",["original_endpoint_actions","binary_reads","archive_validator_actions","production_intake_actions","native_actions","ref_mutations"].every(k=>C[k]===0));
 return {schema:"p196-current-source-review-contract-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,failed_checks:checks.filter(x=>x.status==="FAIL")};
}
