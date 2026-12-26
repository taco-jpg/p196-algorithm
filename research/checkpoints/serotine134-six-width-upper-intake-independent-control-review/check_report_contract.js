function checkControlReport(report,input,result) {
 const checks=[],C=(id,p)=>checks.push({id,passed:!!p}),K=JSON.parse(input.records["CONTROL_REVIEW_CONTRACT.json"].content);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 C("required-schema",report.schema===K.required_report_schema);
 C("required-status",report.status===K.required_report_status);
 C("exact-reviewed-core",report.reviewed_commit===K.required_reviewed_commit&&report.reviewed_commit===input.core&&report.source_snapshot===input.core);
 C("exact-documentary-final",report.documentary_binding===input.binding&&report.final_snapshot===input.final);
 C("eight-role-count",report.role_count===8&&Object.keys(report.bindings).length===8&&eq(Object.keys(report.bindings).sort(),Object.keys(K.required_bindings).sort()));
 for(const [name,p]of Object.entries(K.required_bindings)){
  const r=report.bindings[name],actual=input.records["current/"+name];
  C("role-contract:"+name,eq(r,p));
  C("role-actual-origin:"+name,r.commit===actual.commit&&r.path===actual.path);
  C("role-actual-pin:"+name,["bytes","sha256","git_blob"].every(k=>r[k]===actual.pin[k])&&r.git_blob_sha1===r.git_blob);
 }
 C("fixed-scope",eq(report.scope,K.scope)&&report.scope.accepted_modules===6&&report.scope.accepted_endpoints===10&&report.scope.accepted_receipts===18&&report.scope.selected_members===104);
 C("fixed-original-carrier",eq(report.original,K.original)&&eq(report.carrier,K.carrier));
 C("current-static-result",report.checks_passed===result.checks_passed&&report.checks_failed===0&&result.checks_failed===0);
 C("no-blocker-or-candidate-edit",report.blockers.length===0&&report.source_changes_requested.length===0);
 C("five-whole-inverses",report.component_substitutions.length===5&&report.component_substitutions.every(x=>x.whole_forward&&x.whole_inverse)&&eq(report.component_substitutions.map(x=>x.frames),[6,9,18,26,9]));
 C("eight-regions-qualified",report.verification_regions.length===8&&report.verification_regions.every(x=>x.exact_after_named_adaptation)&&report.verification_regions.filter(x=>x.raw_byte_identical).length===4);
 C("exact-seven-field-exception",report.selected_limit_policy.exception_field_count===7&&report.selected_limit_policy.exact_single_exception.bytes===4081912&&report.selected_limit_policy.exact_single_exception.path===K.selected_member_rule.exception_path);
 C("unchanged-generic-limits",report.selected_limit_policy.generic_selected_uncompressed_bytes===2097152&&report.selected_limit_policy.selected_compressed_bytes===2097152);
 C("all-ten-full-type-maps",report.complete_type_inventory.endpoints===10&&Object.keys(report.complete_type_inventory.full_public_types).length===10&&eq(report.complete_type_inventory.full_public_types,result.full_public_types)&&eq(report.complete_type_inventory.full_expanded_types,result.full_expanded_types));
 C("unknown-prior-not-success",report.baseline.production_status==="UNKNOWN_AFTER_RUNTIME_REPLACEMENT_NO_RETRY"&&report.baseline.production_outcome_known===false&&report.baseline.prior_case_reinvoked_by_this_review===false);
 C("checkpoint-provenance-qualified",report.baseline.recovery_provenance_qualification.checkpoint_is_pre_invocation===true&&report.baseline.recovery_provenance_qualification.post_reset_immutable_locator===null);
 C("source-control-only",report.source_control_only===true&&report.current_intake_completed===false&&report.current_intake_report===null&&report.restoration_ready===false);
 C("independent-current-author",report.control_author==="R126 /root/earlier_witness_source"&&report.reviewer_agent==="/root/verification_access"&&report.independent_of_control_author===true);
 C("publication-participation-disclosed",report.participation_disclosure.includes("unchanged c599 tree")&&report.participation_disclosure.includes("did not author or edit"));
 C("accepted-target-authorship-disclosed",report.participation_disclosure.includes("FourteenFourThree")&&report.participation_disclosure.includes("Root source review"));
 C("nineteen-findings-one-qualification",report.findings_count===19&&report.findings.length===19&&report.findings.filter(x=>x.status==="QUALIFIED").length===1);
 C("three-frame-thirteen-leaf-binding",report.publication_binding.complete_raw_frames===3&&report.publication_binding.null_to_core_leaves===13&&report.publication_binding.core_to_binding_documentary_paths===5&&report.publication_binding.receipt_only_final===true);
 C("no-production-original-binary-native-ref",Object.values(report.operations).every(v=>v===0));
 return {schema:"p196-independent-intake-report-contract-checks-v1",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks};
}

