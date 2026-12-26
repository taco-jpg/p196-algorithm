function checkTwoEightReport(C,I,R,H){
 const checks=[],add=(id,b)=>checks.push({id,status:b?"PASS":"FAIL"}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),a=R.api;
 add("standard native-compatible source schema",C.schema==="p196-independent-source-api-review-v1");
 add("source/API pass native pending",C.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("exact paired origins",C.reviewed_commit===I.identity.pair&&C.source.commit===I.identity.pair&&C.audit.commit===I.identity.pair&&C.source_origin_commit===I.identity.pair&&C.audit_origin_commit===I.identity.pair);
 add("one complete endpoint",C.module===a.module&&eq(C.endpoints,[a.endpoint])&&C.explicit_imported_types===1);
 for(const role of ["source","audit"]){
  const q=H(I[role]);add(role+" complete hash aliases",C[role].bytes===q.bytes&&C[role].sha256===q.sha256&&C[role].git_blob===q.git_blob&&C[role].git_blob_sha1===q.git_blob);
  add(role+" whole read and snapshot",C[role+"_read_completely"]===true&&C[role+"_snapshot"]===I.identity.pair);
  add(role+" exact current path",C[role].path===I.api[role].path);
 }
 add("literal full raw maps",C.raw_public_types[a.endpoint]===a.raw_public_type&&C.raw_expanded_types[a.endpoint]===a.raw_audit_type);
 add("literal full trimmed maps",C.full_public_types[a.endpoint]===a.full_public_type&&C.full_expanded_types[a.endpoint]===a.full_audit_type);
 add("both byte equality flags",C.full_expanded_audit_matches_public_type_byte_for_byte===true&&C.raw_public_and_audit_byte_identical===true);
 add("all nine ordered callers",C.explicit_argument_counts[a.endpoint]===9&&C.public_argument_counts[a.endpoint]===9&&eq(C.argument_order[a.endpoint],a.argument_names));
 add("raw1409 trim1403 pins",C.raw_type_pins[a.endpoint].bytes===1409&&C.trimmed_type_pins[a.endpoint].bytes===1403&&C.raw_type_pins[a.endpoint].sha256===H(a.raw_public_type).sha256&&C.trimmed_type_pins[a.endpoint].sha256===H(a.full_public_type).sha256);
 add("both exact import fields",eq(C.direct_imports,a.imports)&&eq(C.imports,a.imports));
 add("simple axiom command resolved",eq(C.source_axiom_commands,[a.source_axiom_command])&&eq(C.resolved_source_axiom_commands,[a.endpoint])&&eq(C.audit_axiom_commands,[a.endpoint]));
 add("current executed check counts",C.checks_passed===R.checks_passed&&C.checks_failed===0&&C.failed_checks.length===0);
 add("sixteen actual mathematical findings",C.mathematical_findings_count===16&&C.mathematical_findings.every(x=>x.status==="PASS"));
 add("no blockers or edits",C.blockers.length===0&&C.requested_source_edits.length===0&&C.reviewer_source_edits===0);
 add("reservation and donor participation disclosed",C.reviewer_independence.prior_participation.length===3&&C.reviewer_independence.current_source_or_audit_authored_by_reviewer===false);
 add("twelve exact private donors",C.accepted_private_reuse.exact_private_declarations===12&&C.accepted_private_reuse.declarations.length===12);
 add("two accepted sources one saved result",C.accepted_private_reuse.accepted_sources.length===2&&C.accepted_private_reuse.saved_acceptance.records.length===2&&C.accepted_private_reuse.actual_complete_external_reads.length===6);
 add("actual source documentary snapshots",C.current_publication.docs.sha===I.identity.docs&&C.current_publication.final.sha===I.identity.final&&C.current_publication.document_readbacks.length===21);
 add("common actual time and widths",C.exact_same_history.predecessor_time==="k-1"&&C.exact_same_history.derived_common_width==="6 ≤ W"&&C.exact_same_history.common_predecessor_width==="5 ≤ L");
 add("one SAME selection and complete join",C.exact_same_history.actual_predecessor_selections===1&&C.exact_same_history.whole_column_join&&C.exact_same_history.canonical&&C.exact_same_history.admissible);
 add("nongrowing whole profile retained",C.exact_same_history.nongrowing.prefix==="[1,4,7]"&&C.exact_same_history.nongrowing.width==="L=W"&&C.exact_same_history.nongrowing.low==="[0,0,0,0]"&&C.exact_same_history.nongrowing.reflected==="[0,0,0,0]");
 add("growing whole profile retained",C.exact_same_history.growing.prefix==="[11,6+9*b,8+9*c]"&&C.exact_same_history.growing.low==="[0,1,b,c]"&&C.exact_same_history.growing.reflected==="[1,b,c,h]"&&C.exact_same_history.growing.all_correlated_arms_retained===true);
 add("both conditional width overlaps",C.exact_same_history.growing.width_five==="L=5 → c=0 ∧ h=b"&&C.exact_same_history.growing.width_six==="L=6 → h=c");
 add("no fourth current premise",C.exact_same_history.fourth_current_column_assumed===false&&C.exact_same_history.extra_current_carry_guards===false);
 add("author failures preserved",C.author_corrections_preserved.metadata_initial_passed===131&&C.author_corrections_preserved.metadata_initial_failed===2&&C.author_corrections_preserved.source_changed===false&&C.author_checks_attributed.executed_by_reviewer===false);
 add("reviewer failed comparison preserved",C.reviewer_check_corrections.initial_passed===233&&C.reviewer_check_corrections.initial_failed===1&&C.reviewer_check_corrections.inverse_exact===true&&C.reviewer_check_corrections.source_changed===false);
 add("reviewer correction exact inverse",I.reviewer_checker_correction.initial_checker.replace(I.reviewer_checker_correction.before,I.reviewer_checker_correction.after).replace(I.reviewer_checker_correction.after,I.reviewer_checker_correction.before)===I.reviewer_checker_correction.initial_checker);
 add("new152 8 diagnostic only recorded",C.author_new_scalar_diagnostic.recorded_assignments===152&&C.author_new_scalar_diagnostic.recorded_antecedents===8&&C.author_new_scalar_diagnostic.recorded_failures===0&&C.author_new_scalar_diagnostic.executed_by_reviewer===false);
 add("no parser or native acceptance",C.lean_parser_execution===false&&C.native_acceptance===false&&C.observed_native_axioms===null);
 add("no scalar or accepted proof replay",C.scalar_census_invocations===0&&C.new_scalar_diagnostics_reexecuted===0&&C.accepted_proof_reexecutions===0);
 add("no delegated runtime or ref operations",["original_endpoint_actions","binary_reads","archive_validator_actions","production_intake_actions","native_actions","ref_mutations"].every(k=>C[k]===0));
 return{schema:"p196-current-source-review-contract-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,failed_checks:checks.filter(x=>x.status==="FAIL")};
}
