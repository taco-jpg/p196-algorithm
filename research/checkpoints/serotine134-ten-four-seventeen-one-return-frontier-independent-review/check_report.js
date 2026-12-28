function checkTenFourSeventeenOneReport(I,B,R,C,H,Q){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),A=JSON.parse(B.api);
 ok("standard schema and exact source-only status",R.schema==="p196-independent-source-api-review-v1"&&R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ok("distinct current source author and reviewer",R.reviewer==="R134 /root/verification_access"&&R.source_author==="Root95 /root");
 ok("source core and original path",R.reviewed_commit===I.reviewed_commit&&R.source_origin_commit===I.source_origin.commit&&R.source_origin_path===I.source_origin.path);
 ok("original audit core and path",R.audit_origin_commit===I.audit_origin.commit&&R.audit_origin_path===I.audit_origin.path);
 ok("complete original source authority",eq(R.source,I.source_origin));
 ok("complete original audit authority",eq(R.audit,I.audit_origin));
 ok("actual author final",R.author_packet_final===I.author_final);
 for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ok("complete map "+k,eq(R[k],A[k]));
 ok("numeric two complete endpoints",R.full_type_count===2&&R.full_endpoint_count===2&&R.explicit_imported_types===2&&eq(R.endpoints,Object.keys(A.raw_public_types)));
 ok("standard trimmed representation",R.source_review_representation==="standard-endpoint-maps-trimmed"&&R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ok("raw and trimmed lengths",eq(R.complete_raw_type_bytes,[1144,3319])&&eq(R.complete_trimmed_type_bytes,[1138,3313]));
 ok("all raw source type pins",eq(R.raw_public_type_pins,Object.fromEntries(Object.entries(A.raw_public_types).map(([k,v])=>[k,H(v)]))));
 ok("all raw imported type pins",eq(R.raw_expanded_type_pins,Object.fromEntries(Object.entries(A.raw_expanded_types).map(([k,v])=>[k,H(v)]))));
 ok("all source and imported print commands",eq(R.source_axiom_commands,R.endpoints)&&eq(R.audit_axiom_commands,R.endpoints)&&eq(R.source_axiom_resolved_endpoints,R.endpoints)&&R.source_axiom_namespace===I.module);
 ok("current independent checker242",C.checks_passed===242&&C.checks_failed===0&&R.checks_passed===242&&R.checks_failed===0);
 ok("whole32 declarations",R.declaration_count===32&&R.private_declaration_count===30&&R.public_declaration_count===2&&R.whole_source_and_audit_read&&R.private_theorem_bodies_read&&R.complete_public_proof_read);
 ok("18 substantive source/math findings",R.findings_count===18&&R.findings.length===18&&R.blockers.length===0);
 ok("all21 complete literal donors",eq(R.literal_helper_bindings,I.helper_bindings)&&I.helper_bindings.length===21);
 ok("all9 new private declarations",eq(R.new_private_declarations,I.new_private_declarations)&&I.new_private_declarations.length===9);
 ok("all four actual history rows",eq(R.history_rows,I.history_rows)&&R.history_rows.length===4&&R.history_rows[3].columns[1]==="4+9*a");
 ok("only two accepted direct imports",eq(R.dependencies.direct_imports,I.direct_imports)&&I.direct_imports.length===2&&R.dependencies.pending_direct_imports.length===0&&R.dependencies.native_pending_direct_imports.length===0);
 ok("copied donors are not new imports",R.immediate_dependency_genuine_scopes_complete&&R.dependencies.copied_helpers_are_not_imports&&R.dependencies.donor_native_acceptance===false);
 for(const t of["Task36","Task37"]){const p=I.references["donor_review:"+t],g=R.reused_genuine_reviews[t];ok("exact reused whole genuine "+t,g.commit===p.commit&&g.path===p.path&&g.git_blob===p.git_blob&&g.sha256===p.sha256&&g.checks_passed===JSON.parse(B["donor_review:"+t]).checks_passed&&g.executed_by_reviewer===false&&g.native_acceptance===false);}
 ok("historical Task37 status override explicit",eq(R.historical_donor_status_override,I.qualification.donor_Task37_status_override)&&eq(Q.historical_status_override,I.qualification.donor_Task37_status_override));
 ok("no native or axiom promotion",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_axioms===null&&R.original196_status==="UNDECIDED");
 ok("no forbidden actions",Object.entries(I.operations).every(([k,v])=>v===0&&R[k]===0)&&eq(Q.operations,I.operations));
 ok("source and audit unchanged",R.source_changed===false&&R.reviewer_source_correction_requested===false&&Q.source_changed===false);
 ok("author74 scalar5 point12 separate",R.author_checks_attributed.source_checks===74&&R.author_checks_attributed.scalar_checks===5&&R.author_checks_attributed.point_checks===12&&R.author_checks_attributed.executed_by_reviewer===false);
 ok("no prior incomplete review credit",R.review_progress_checkpoint===I.qualification.progress_checkpoint&&R.review_progress_genuine_claim===false&&Q.prior_progress_is_not_genuine_review===true);
 ok("current reviewer qualification exact",Q.current_checker.checks_passed===242&&Q.current_checker.checks_failed===0&&R.reviewer_qualification_pin.sha256===H(JSON.stringify(Q,null,2)+"\n").sha256);
 ok("18 complete ordinary refs",R.whole_ordinary_reference_count===18&&R.whole_ordinary_reference_count===Object.keys(I.references).length&&R.whole_ordinary_reference_bytes===607550&&R.whole_ordinary_reference_bytes===Object.values(I.references).reduce((n,r)=>n+r.bytes,0));
 ok("6 actual complete metadata records",R.complete_git_metadata_records===6&&R.complete_git_metadata_records===Object.keys(I.custody).length&&R.actual_source_and_audit_leaves_verified);
 ok("no occurrence or a-zero selection",Object.values(Q.global_claims).every(v=>v===false));
 return{schema:"p196-independent-source-api-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
