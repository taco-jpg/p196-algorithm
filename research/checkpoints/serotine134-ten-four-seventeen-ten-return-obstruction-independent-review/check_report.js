
function checkTenFourReturnReport(I,B,R,C,H,Q,checker){
 const checks=[],ok=(id,v)=>checks.push({id,pass:!!v}),canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),A=JSON.parse(B.api);
 ok("standard-source-genuine",R.schema==="p196-independent-source-api-review-v1"&&R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ok("distinct-current-author-reviewer",R.reviewer==="R134 /root/verification_access"&&R.source_author==="Root95 /root");
 ok("reviewed-source-core",R.reviewed_commit===I.reviewed_commit&&R.source_origin_commit===I.source_origin.commit&&R.source_origin_path===I.source_origin.path);
 ok("original-audit-core",R.audit_origin_commit===I.audit_origin.commit&&R.audit_origin_path===I.audit_origin.path);
 ok("whole-source-origin",eq(R.source,I.source_origin));ok("whole-audit-origin",eq(R.audit,I.audit_origin));
 ok("author-final",R.author_packet_final===I.author_final);
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ok("complete-map:"+k,eq(R[k],A[k]));
 ok("numeric-three-full-endpoints",R.full_type_count===3&&R.full_endpoint_count===3&&R.explicit_imported_types===3&&eq(R.endpoints,Object.keys(A.raw_public_types)));
 ok("full-current-representation",R.source_review_representation==="standard-endpoint-maps-trimmed"&&R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ok("raw-type-pins",eq(R.raw_public_type_pins,Object.fromEntries(Object.entries(A.raw_public_types).map(([k,v])=>[k,H(v)])))&&eq(R.raw_expanded_type_pins,Object.fromEntries(Object.entries(A.raw_expanded_types).map(([k,v])=>[k,H(v)]))));
 ok("raw-and-trim-lengths",eq(R.complete_raw_type_bytes,[198,212,220])&&eq(R.complete_trimmed_type_bytes,[192,206,214]));
 ok("explicit-source-audit-diagnostics",eq(R.source_axiom_commands,R.endpoints)&&eq(R.audit_axiom_commands,R.endpoints)&&eq(R.source_axiom_resolved_endpoints,R.endpoints)&&R.source_axiom_namespace===I.module);
 ok("current-independent-count",R.checks_passed===C.checks_passed&&R.checks_failed===0&&C.checks_passed===150&&C.checks_failed===0);
 ok("whole-declaration-scope",R.declaration_count===27&&R.private_declaration_count===24&&R.public_declaration_count===3&&R.whole_source_and_audit_read&&R.private_theorem_bodies_read&&R.complete_public_proof_read);
 ok("complete-mathematical-findings",R.findings.length===16&&R.findings_count===16&&R.blockers.length===0);
 ok("all17-helper-bindings",eq(R.literal_helper_bindings,I.helper_bindings)&&I.helper_bindings.length===17);
 ok("exact-carry-bound-namespace",R.consumed_supplier_interfaces.retained_interfaces.includes("DecimalDigits.carry_bounded")&&!R.consumed_supplier_interfaces.retained_interfaces.includes("FoldedDecimal.carry_bounded"));
 ok("exact-direct-imports",eq(R.dependencies.direct_imports,I.direct_imports)&&I.direct_imports.length===2&&R.dependencies.pending_direct_imports.length===0);
 ok("current-donor-source-reviews",eq(R.reused_genuine_reviews,I.donor_reviews)&&eq(R.dependencies.literal_donor_sources,I.donor_sources)&&R.dependencies.donor_native_acceptance===false);
 ok("dependency-genuine-scope-complete",R.immediate_dependency_genuine_scopes_complete===true);
 ok("native-not-promoted",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_axioms===null&&R.original196_status==="UNDECIDED");
 ok("no-disallowed-operations",Object.entries(I.operations).every(([k,v])=>v===0&&R[k]===0));
 ok("source-unmodified",R.source_changed===false&&R.reviewer_source_correction_requested===false&&Q.source_changed===false);
 ok("author-evidence-separate",R.author_checks_attributed.source_api_passed===74&&R.author_checks_attributed.literal_origin_passed===21&&R.author_checks_attributed.bounded_scalar_observations===9&&R.author_checks_attributed.executed_by_reviewer===false);
 const fix=Q.reviewer_checker_correction;
 ok("reviewer-correction-exact-inverse",fix.candidate_changed===false&&fix.initial.checks_passed===149&&fix.initial.checks_failed===1&&checker.split(fix.after).length===2&&eq(H(checker),fix.after_checker)&&eq(H(checker.replace(fix.after,fix.before)),fix.before_checker));
 ok("complete-reference-coverage",R.whole_ordinary_reference_count===Object.keys(I.references).length&&R.whole_ordinary_reference_bytes===Object.values(I.references).reduce((n,r)=>n+r.bytes,0));
 ok("actual-custody-coverage",R.complete_git_metadata_records===Object.keys(I.custody).length&&R.actual_source_and_audit_leaves_verified===true);
 return{schema:"p196-independent-source-api-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
