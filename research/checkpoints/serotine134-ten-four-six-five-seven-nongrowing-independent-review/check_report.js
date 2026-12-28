function checkReport(R,I,B,H,C,F){
  const rows=[],check=(id,ok)=>rows.push({id,passed:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const A=JSON.parse(B.api);
  check("schema",R.schema==="p196-independent-source-api-review-v1");
  check("status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
  check("module",R.module===I.subject);
  check("reviewer-distinct",R.reviewer_identity==="/root/verification_access"&&R.source_author==="Root95 /root");
  check("reviewed-current-source",R.reviewed_commit===I.source_core);
  check("current-author-final",R.author_packet_final===I.author_final);
  check("current-source-tree",R.source_core_tree===I.source_tree);
  for(const role of ["source","audit"]){
    const ref=I.references[role],p=H(B[role]);
    check(role+"/origin-string",typeof R[role+"_origin"]==="string"&&/^[0-9a-f]{40}$/.test(R[role+"_origin"]));
    check(role+"/all-commit-aliases",R[role+"_origin"]===I.source_core&&R[role+"_origin_commit"]===I.source_core&&R[role].commit===I.source_core);
    check(role+"/all-path-aliases",R[role+"_origin_path"]===ref.path&&R[role].path===ref.path);
    for(const k of ["bytes","sha256","git_blob"])check(role+"/"+k,R[role][k]===p[k]);
  }
  check("representation",R.source_review_representation==="standard-endpoint-maps-trimmed");
  check("numeric-imported-two",R.explicit_imported_types===2&&typeof R.explicit_imported_types==="number");
  check("full-two",R.full_type_count===2&&R.full_endpoint_count===2);
  check("endpoint-order",eq(R.endpoints,A.endpoints));
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("full-map/"+k,eq(R[k],A[k]));
  for(const ep of A.endpoints){
    check("raw-public-pin/"+ep,eq(R.raw_public_type_pins[ep],H(A.raw_public_types[ep])));
    check("raw-audit-pin/"+ep,eq(R.raw_expanded_type_pins[ep],H(A.raw_expanded_types[ep])));
  }
  check("current-independent-results",R.checks_passed===C.checks_passed&&R.checks_failed===0&&C.checks_failed===0);
  check("finding-count",R.findings_count===16&&R.findings.length===16&&new Set(R.findings.map(f=>f.id)).size===16);
  check("no-source-blockers",R.blockers.length===0&&R.source_changed===false&&R.reviewer_source_correction_requested===false);
  check("whole-source-audit-proof-scope",R.whole_source_and_audit_read&&R.private_theorem_bodies_read&&R.complete_public_proofs_read);
  check("literal-donor20",R.literal_helper_bindings.length===20&&R.literal_helper_bindings.every(x=>x.whole_declaration_literal&&x.prior_math_credit_reused_only));
  check("prior-authorship-disclosure",R.reviewer_qualification.prior_work.some(x=>x.role==="author"&&x.module==="TenFourSixFifteenReturnFrontier"));
  check("two-pending-imports",R.dependencies.source_only.length===2&&R.dependencies.source_only.every(x=>x.native_acceptance===false));
  check("three-residual-obligations",R.residual_obligations.length===3);
  check("whole-input-count",R.whole_ordinary_reference_count===Object.keys(I.references).length);
  check("whole-input-bytes",R.whole_ordinary_reference_bytes===Object.values(I.references).reduce((n,x)=>n+x.bytes,0));
  check("author75-separate",R.author_checks_attributed.passed===75&&R.author_checks_attributed.reexecuted_here===false);
  check("initial-checker-failure-disclosed",R.reviewer_only_corrections.first_result.failed===2&&R.reviewer_only_corrections.current_result.failed===0&&R.reviewer_only_corrections.candidate_changed===false);
  check("native-not-claimed",R.native_acceptance===false&&R.lean_parse_verified===false&&R.kernel_verified===false&&R.observed_axioms===null&&R.axiom_output_observed===false);
  for(const k of ["lean_compiler_executions","native_processes","accepted_proof_replays","author_checker_executions","retained_scalar_census_executions","new_graph_census","original_requests","original_log_reads","original_parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"])check("operation/"+k,R[k]===0);
  check("mathematical-review-file",eq(R.mathematical_review_pin,H(F["MATHEMATICAL_REVIEW.md"])));
  check("qualification-file",eq(R.reviewer_qualification_pin,H(F["REVIEWER_QUALIFICATION.json"])));
  return{schema:"p196-r134-standard-source-report-contract-checks-v1",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows};
}
