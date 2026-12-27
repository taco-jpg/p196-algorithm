function checkElevenAuditScopeReport(R,I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ep=I.endpoint;
 add("schema exact",R.schema==="p196-independent-source-api-review-v1");
 add("current source approval status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("current paired revision",R.reviewed_commit===I.pair);
 add("current source origin",R.source.commit===I.pair&&R.source_commit===I.pair);
 add("current audit origin",R.audit.commit===I.pair&&R.audit_commit===I.pair);
 for(const role of ["source","audit"]){
  const p=H(I[role].content),r=R[role];
  add(role+" full path",r.path===I[role].path);
  add(role+" full byte length",r.bytes===p.bytes);
  add(role+" SHA256",r.sha256===p.sha256);
  add(role+" Git aliases",r.git_blob===p.git_blob&&r.git_blob_sha1===p.git_blob);
 }
 add("current author docs",R.reviewed_author_documents===I.docs);
 add("current author final",R.reviewed_author_final===I.author_final);
 add("module and sole endpoint",R.module===I.module&&eq(R.endpoints,[ep]));
 add("full1 and imported full1",R.full_type_count===1&&R.explicit_imported_types===1);
 add("raw maps actual",eq(R.raw_public_types,I.api.raw_public_types)&&eq(R.raw_expanded_types,I.api.raw_expanded_types));
 add("trimmed full maps actual",eq(R.full_public_types,I.api.full_public_types)&&eq(R.full_expanded_types,I.api.full_expanded_types));
 add("caller maps actual",eq(R.argument_order,I.api.argument_order)&&eq(R.explicit_argument_counts,I.api.explicit_argument_counts));
 add("literal audit equality",R.raw_public_and_audit_byte_identical&&R.full_expanded_audit_matches_public_type_byte_for_byte);
 add("complete candidate reading",R.source_read_completely&&R.audit_read_completely);
 add("audit importer scope reviewed",R.audit_importer_scope_checked&&eq(R.audit_required_namespaces,["DecimalDigits","FoldedDecimal","Lychrel196"]));
 add("source import only Foundation",eq(R.direct_imports,["P196.Foundations.LychrelDigitSums"]));
 add("current actual checks counted",R.checks_passed===R.checks.length&&R.checks.every(x=>x.pass===true));
 add("zero current blockers",R.checks_failed===0&&R.blockers.length===0&&R.source_corrections_requested.length===0);
 add("native and parsing remain pending",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_native_axioms===null);
 add("standard allowed axioms expectation only",eq(R.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 add("reviewer independent of repair author",R.reviewer!==R.source_author&&R.independence.reviewer_authored_candidate===false);
 add("prior reviewer omission disclosed",R.independence.prior_review_same_reviewer===true&&R.independence.prior_review_omission.includes("missed"));
 add("exact103-byte audit-only repair",R.audit_repair.inserted_bytes===103&&R.audit_repair.exact_full_forward_inverse&&R.audit_repair.sole_changed_source_path===I.audit.path);
 add("all source declarations preserved",R.audit_repair.source_whole_bytes_unchanged&&R.audit_repair.all_source_declarations_unchanged===9&&R.audit_repair.private_declarations_unchanged===8);
 add("public proof and full type preserved",R.audit_repair.public_proof_unchanged&&R.audit_repair.public_raw_type_unchanged);
 add("audit proof and axioms preserved",R.audit_repair.audit_example_body_unchanged&&R.audit_repair.axiom_request_unchanged);
 add("old scope approval superseded",R.historical_qualification.old_audit_scope_approval==="SUPERSEDED_BY_CURRENT_AUDIT_REVISION");
 add("historical proof checks not rerun",R.historical_qualification.historical_source_checks===192&&R.historical_qualification.historical_report_checks===48&&R.historical_qualification.rerun_count===0);
 add("old failure is static only",R.historical_qualification.measured_native_failure===false&&R.historical_qualification.old_native_acceptance===false&&R.historical_qualification.old_lean_parse_verified===false);
 add("old fixed five remains blocked",R.historical_qualification.old_fixed_five_status==="UNACTIVATED_BLOCKED");
 add("ten substantive findings",R.findings.length===10);
 add("author targeted checks attributed",R.author_checks_attributed.current_targeted_static===118&&R.author_checks_attributed.executed_by_this_reviewer===false);
 add("review input pin exact",eq(R.input_custody.review_input_pin,H(JSON.stringify(I,null,2)+"\n")));
 add("serialized reproduction exact",R.input_custody.returned_serialized_reproduction===true);
 add("complete current author packet read",R.input_custody.current_author_complete_files===26);
 add("reviewer schema correction retained",R.reviewer_correction_history.initial_failed===1&&R.reviewer_correction_history.candidate_changed===false);
 add("all protected operations zero",Object.values(R.operation_counts).every(v=>v===0));
 add("P196 remains undecided",R.original196_status==="UNDECIDED");
 const failed=checks.filter(x=>!x.pass);return {schema:"p196-independent-audit-repair-report-contract-v1",status:failed.length?"FAIL":"PASS",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed};
}
