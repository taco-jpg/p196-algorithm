function checkTenFourEightOneReport(I,B,R,C,H,Q){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),A=JSON.parse(B.api);
 ok("standard schema and exact source-only status",R.schema==="p196-independent-source-api-review-v1"&&R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ok("distinct current reviewer",R.reviewer==="R134 /root/verification_access"&&R.source_author==="Serotine425 /root/v1_minimal_review");
 ok("source core and original path",R.reviewed_commit===I.reviewed_commit&&R.source_origin_commit===I.source_origin.commit&&R.source_origin_path===I.source_origin.path);
 ok("original audit core and path",R.audit_origin_commit===I.audit_origin.commit&&R.audit_origin_path===I.audit_origin.path);
 ok("complete source origin",eq(R.source,I.source_origin));ok("complete audit origin",eq(R.audit,I.audit_origin));
 ok("actual author final",R.author_packet_final===I.author_final);
 for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ok("complete map "+k,eq(R[k],A[k]));
 ok("numeric two complete types",R.full_type_count===2&&R.full_endpoint_count===2&&R.explicit_imported_types===2&&eq(R.endpoints,Object.keys(A.raw_public_types)));
 ok("standard trimmed maps",R.source_review_representation==="standard-endpoint-maps-trimmed"&&R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ok("raw and trimmed lengths",eq(R.complete_raw_type_bytes,[1226,3389])&&eq(R.complete_trimmed_type_bytes,[1220,3383]));
 ok("all raw pin maps",eq(R.raw_public_type_pins,Object.fromEntries(Object.entries(A.raw_public_types).map(([k,v])=>[k,H(v)])))&&eq(R.raw_expanded_type_pins,Object.fromEntries(Object.entries(A.raw_expanded_types).map(([k,v])=>[k,H(v)]))));
 ok("all diagnostic commands",eq(R.source_axiom_commands,R.endpoints)&&eq(R.audit_axiom_commands,R.endpoints)&&eq(R.source_axiom_resolved_endpoints,R.endpoints)&&R.source_axiom_namespace===I.module);
 ok("current192 independent checks",C.checks_passed===192&&C.checks_failed===0&&R.checks_passed===192&&R.checks_failed===0);
 ok("whole32 declarations",R.declaration_count===32&&R.private_declaration_count===30&&R.public_declaration_count===2&&R.whole_source_and_audit_read&&R.private_theorem_bodies_read&&R.complete_public_proof_read);
 ok("18 substantive findings",R.findings_count===18&&R.findings.length===18&&R.blockers.length===0);
 ok("17 whole literal helpers",eq(R.literal_helper_bindings,I.helper_bindings)&&I.helper_bindings.length===17);
 ok("only two accepted imports",eq(R.dependencies.direct_imports,I.direct_imports)&&I.direct_imports.length===2&&R.dependencies.pending_direct_imports.length===0&&R.dependencies.native_pending_direct_imports.length===0);
 ok("no unreviewed direct supplier",R.immediate_dependency_genuine_scopes_complete&&R.dependencies.copied_helpers_are_not_imports&&R.dependencies.donor_native_acceptance===false);
 for(const t of["Task26","Task25","Task29"]){const p=I.references["donor_review:"+t],g=R.reused_genuine_reviews[t];ok("exact reused genuine "+t,g.commit===p.commit&&g.path===p.path&&g.git_blob===p.git_blob&&g.checks_passed===JSON.parse(B["donor_review:"+t]).checks_passed&&g.executed_by_reviewer===false);}
 ok("no native promotion",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_axioms===null&&R.original196_status==="UNDECIDED");
 ok("no forbidden actions",Object.entries(I.operations).every(([k,v])=>v===0&&R[k]===0));
 ok("source unchanged",R.source_changed===false&&R.reviewer_source_correction_requested===false&&Q.source_changed===false);
 ok("author100 separate",R.author_checks_attributed.checks_passed===100&&R.author_checks_attributed.checks_failed===0&&R.author_checks_attributed.executed_by_reviewer===false);
 ok("two-scalar consultation separate",eq(R.limited_prior_scalar_consultation,I.qualification.scalar_consultation_separate)&&R.limited_prior_scalar_consultation.source_api_genuine===false);
 ok("runtime reset qualification exact",eq(R.reset_qualification,I.qualification.reset)&&Q.reset_qualification.prior_checker_body_lost===true&&Q.reset_qualification.prior_counts_not_current_credit===true);
 ok("current qualification pin",Q.current_checker.checks_passed===192&&Q.current_checker.checks_failed===0&&R.reviewer_qualification_pin.sha256===H(JSON.stringify(Q,null,2)+"\n").sha256);
 ok("25 complete ordinary refs",R.whole_ordinary_reference_count===25&&R.whole_ordinary_reference_count===Object.keys(I.references).length&&R.whole_ordinary_reference_bytes===Object.values(I.references).reduce((n,r)=>n+r.bytes,0));
 ok("8 actual metadata records",R.complete_git_metadata_records===8&&R.complete_git_metadata_records===Object.keys(I.custody).length&&R.actual_source_and_audit_leaves_verified);
 return{schema:"p196-independent-source-api-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}