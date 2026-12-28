function checkReport(R,I,B,C,H,F){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,p)=>rows.push({id,passed:!!p}),A=JSON.parse(B.api),adapter=I.module.endsWith(".NineFourteenOneThreeObstruction");
 const n=adapter?6:3,rawBytes=adapter?[202,217,218,218,218,286]:[1023,2918,222],trimBytes=rawBytes.map(x=>x-6),callers=adapter?[8,9,9,9,9,13]:[9,9,9];
 check("report/schema",R.schema==="p196-independent-source-api-review-v1");
 check("report/status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 check("report/reviewer-distinct",R.reviewer_identity==="/root/verification_access"&&R.source_author==="Root95"&&R.reviewer!==R.source_author);
 for(const k of ["reviewed_commit","source_origin","source_origin_commit"])check("report/source-string/"+k,typeof R[k]==="string"&&/^[0-9a-f]{40}$/.test(R[k])&&R[k]===I.source_commit);
 for(const k of ["audit_origin","audit_origin_commit"])check("report/audit-string/"+k,typeof R[k]==="string"&&/^[0-9a-f]{40}$/.test(R[k])&&R[k]===I.audit_commit);
 for(const k of ["source","audit"]){
  const p=H(B[k]);check("report/"+k+"-authority",R[k].commit===I.references[k].commit&&R[k].path===I.references[k].path&&R[k+"_origin_path"]===I.references[k].path);
  for(const f of ["bytes","sha256","git_blob"])check("report/"+k+"-"+f,R[k][f]===p[f]);
 }
 check("report/current-tree",R.source_core_tree===JSON.parse(I.actual_metadata[adapter?"core-meta":"source-meta"].body).tree.sha);
 check("report/actual-author-final",typeof I.author_final==="string"&&/^[0-9a-f]{40}$/.test(I.author_final)&&R.author_packet_final===I.author_final);
 check("report/module",R.module===I.module);
 check("report/numeric-full-counts",R.full_type_count===n&&R.full_endpoint_count===n&&typeof R.explicit_imported_types==="number"&&R.explicit_imported_types===n);
 check("report/representation",R.source_review_representation==="standard-endpoint-maps-trimmed");
 check("report/endpoints",eq(R.endpoints,A.endpoints));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("report/full-map/"+k,eq(R[k],A[k]));
 for(const ep of A.endpoints){
  check("report/raw-public-pin/"+ep,eq(R.raw_public_type_pins[ep],H(A.raw_public_types[ep])));
  check("report/raw-audit-pin/"+ep,eq(R.raw_expanded_type_pins[ep],H(A.raw_expanded_types[ep])));
 }
 check("report/raw-bytes",eq(R.complete_raw_type_bytes,rawBytes));
 check("report/trimmed-bytes",eq(R.complete_trimmed_type_bytes,trimBytes));
 check("report/callers",eq(A.endpoints.map(ep=>R.explicit_argument_counts[ep]),callers));
 check("report/audit-literal",R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 check("report/current-checks",R.checks_passed===C.checks_passed&&R.checks_failed===0&&C.checks_failed===0);
 check("report/findings",R.findings_count===(adapter?8:20)&&R.findings.length===R.findings_count&&R.blockers.length===0);
 check("report/whole-source-audit-read",R.whole_source_and_audit_read&&R.private_theorem_bodies_read&&R.complete_public_proofs_read);
 check("report/declarations",R.declaration_count===(adapter?39:42)&&R.public_declaration_count===n&&R.private_declaration_count===(adapter?33:39));
 check("report/role-disclosed",R.reviewer_qualification.current_new_source_author===false&&R.reviewer_qualification.prior_participation.some(x=>x.role.includes("Earlier source author")));
 check("report/only-accepted-import",eq(R.dependencies.direct_imports,["P196.Foundations.LychrelDigitSums"])&&R.dependencies.pending_module_imports.length===0&&R.dependencies.donor_module_is_not_imported===true);
 check("report/reference-count",R.whole_ordinary_reference_count===Object.keys(I.references).length&&R.whole_ordinary_reference_bytes===Object.values(I.references).reduce((s,r)=>s+r.bytes,0));
 check("report/math-pin",eq(R.mathematical_review_pin,H(F["MATHEMATICAL_REVIEW.md"])));
 check("report/qualification-pin",eq(R.reviewer_qualification_pin,H(F["REVIEWER_QUALIFICATION.json"])));
 check("report/no-reviewer-source-edit",R.source_changed===false&&R.reviewer_source_author===false);
 check("report/native-pending",R.native_acceptance===false&&R.lean_parse_verified===false&&R.kernel_verified===false&&R.observed_axioms===null&&R.axiom_output_observed===false);
 check("report/current-source-prints",eq(R.source_axiom_commands,A.endpoints.map(ep=>"#print axioms "+ep)));
 check("report/original-audit-prints",eq(R.audit_axiom_commands,R.source_axiom_commands));
 check("report/author-attribution",R.author_checks_attributed.reexecuted===false&&R.author_checker_executions===0);
 check("report/old-suite-attribution",R.inherited_substantive_review.reexecuted===false&&R.inherited_substantive_review.source_checks===513&&R.inherited_substantive_review.report_checks===74&&R.inherited_substantive_review.findings.length===18);
 if(adapter){
  check("report/adapter-scope",R.review_scope==="CURRENT_PRINT_ADAPTER_WITH_INHERITED_WHOLE_SUBSTANTIVE_REVIEW");
  check("report/adapter-complete-inverse",R.current_adapter.literal_suffix_bytes===710&&R.current_adapter.complete_forward&&R.current_adapter.complete_inverse&&R.current_adapter.proof_bytes_unchanged);
 }else{
  check("report/whole-new-scope",R.review_scope==="WHOLE_CURRENT_SOURCE_API_WITH_EXPLICIT_LITERAL_DONOR_INHERITANCE");
  check("report/resolved-source-findings",R.resolved_candidate_findings.length===2&&R.resolved_candidate_findings.every(x=>x.resolved===true));
  check("report/reviewer-checker-correction",R.reviewer_only_corrections.length===1&&R.reviewer_only_corrections[0].candidate_source_changed===false);
  check("report/checker-correction-pin",eq(R.reviewer_only_corrections[0].record_pin,H(F["CHECKER_CORRECTIONS.json"])));
  check("report/residual-two-bits",R.residual_obligations.some(x=>x.includes("[10,3,11,9]"))&&R.residual_obligations.some(x=>x.includes("[10,12,11,9]")));
 }
 for(const k of ["lean_compiler_executions","native_processes","accepted_proof_replays","author_checker_executions","retained_scalar_census_executions","new_graph_census","original_requests","original_log_reads","original_parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"])check("report/zero-"+k,R[k]===0);
 return{schema:"p196-current-nine-fourteen-standard-report-contract-v1",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows};
}
