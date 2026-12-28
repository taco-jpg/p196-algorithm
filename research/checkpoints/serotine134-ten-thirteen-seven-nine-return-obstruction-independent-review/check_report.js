function checkTenThirteenSevenNineReport(I,B,R,C,H,Q){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),A=JSON.parse(B.api);
 ok("standard source API schema and exact status",R.schema==="p196-independent-source-api-review-v1"&&R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ok("distinct current reviewer",R.reviewer==="R134 /root/verification_access"&&R.source_author==="Root95 /root");
 ok("actual current source core",R.reviewed_commit===I.reviewed_commit&&R.source_origin_commit===I.source_origin.commit&&R.source_origin_path===I.source_origin.path);
 ok("original audit authority",R.audit_origin_commit===I.audit_origin.commit&&R.audit_origin_path===I.audit_origin.path);
 ok("complete source authority",eq(R.source,I.source_origin));
 ok("complete audit authority",eq(R.audit,I.audit_origin));
 ok("actual author final",R.author_packet_final===I.author_final);
 for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ok("complete map "+k,eq(R[k],A[k]));
 ok("numeric two full endpoints",R.full_type_count===2&&R.full_endpoint_count===2&&R.explicit_imported_types===2&&eq(R.endpoints,A.endpoints));
 ok("standard source review representation",R.source_review_representation==="standard-endpoint-maps-trimmed"&&R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ok("exact raw and trimmed type lengths",eq(R.complete_raw_type_bytes,[223,3329])&&eq(R.complete_trimmed_type_bytes,[217,3323]));
 ok("complete raw public pin map",eq(R.raw_public_type_pins,Object.fromEntries(Object.entries(A.raw_public_types).map(([k,v])=>[k,H(v)]))));
 ok("complete raw imported pin map",eq(R.raw_expanded_type_pins,Object.fromEntries(Object.entries(A.raw_expanded_types).map(([k,v])=>[k,H(v)]))));
 ok("both complete diagnostic lists",eq(R.source_axiom_commands,R.endpoints)&&eq(R.audit_axiom_commands,R.endpoints)&&eq(R.source_axiom_resolved_endpoints,R.endpoints)&&R.source_axiom_namespace===I.module);
 ok("current independent source checks",C.status==="PASS"&&C.checks_failed===0&&C.checks_passed>200&&R.checks_passed===C.checks_passed&&R.checks_failed===0);
 ok("whole source and all26 declarations",R.whole_source_and_audit_read&&R.private_theorem_bodies_read&&R.complete_public_proof_read&&R.declaration_count===26&&R.private_declaration_count===24&&R.public_declaration_count===2);
 ok("sixteen substantive findings",R.findings_count===16&&R.findings.length===16&&R.blockers.length===0);
 ok("all17 literal helper origins",eq(R.literal_helper_bindings,I.helper_bindings)&&I.helper_bindings.length===17);
 ok("all7 new private declarations",eq(R.new_private_declarations,I.new_private_declarations)&&I.new_private_declarations.length===7);
 ok("three actual NG rows retained",eq(R.obstruction_rows,I.obstruction_rows)&&I.obstruction_rows.length===3);
 ok("entire parent type and inverse bound",eq(R.parent_type_frame,I.parent_type_frame)&&H(R.parent_type_frame.before).bytes===3319&&H(R.parent_type_frame.after).bytes===3329);
 ok("four direct imports exact",eq(R.dependencies.direct_imports,I.direct_imports)&&I.direct_imports.length===4);
 ok("two native-pending direct suppliers explicit",eq(R.dependencies.native_pending_direct_imports,I.direct_imports.slice(2))&&R.dependencies.unreviewed_direct_imports.length===0&&R.immediate_dependency_genuine_scopes_complete===true);
 for(const t of["Task30","Task39"]){const p=I.references["review:"+t],g=R.reused_genuine_reviews[t];ok("current exact genuine "+t,g.commit===p.commit&&g.path===p.path&&g.git_blob===p.git_blob&&g.sha256===p.sha256&&g.executed_by_reviewer===false&&g.native_acceptance===false);}
 ok("Task30 repair is not old report promotion",R.dependencies.Task30_current_source.commit==="8c71b5b9163fae7428ad1f5730aec0255dab859c"&&R.dependencies.Task30_original_audit.commit==="f29f68e27175b4a3fd823970faae2830ba448ec4"&&eq(R.task30_exact_source_delta,I.task30_exact_source_delta));
 ok("historical pending status qualification",R.historical_supplier_statuses_preserved===true&&Q.historical_supplier_statuses_preserved===true);
 ok("no native acceptance or invented axioms",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_axioms===null&&R.original196_status==="UNDECIDED");
 ok("no forbidden operations",Object.entries(I.operations).every(([k,v])=>v===0&&R[k]===0)&&eq(Q.operations,I.operations));
 ok("source and original audit unchanged",R.source_changed===false&&R.reviewer_source_correction_requested===false&&Q.source_changed===false);
 ok("author91 scalar4 values304 profiles12 separate",R.author_checks_attributed.source_checks===91&&R.author_checks_attributed.scalar_checks===4&&R.author_checks_attributed.scalar_valuations===304&&R.author_checks_attributed.profile_checks===12&&R.author_checks_attributed.executed_by_reviewer===false);
 ok("reviewer qualification pinned",Q.current_checker.checks_passed===C.checks_passed&&Q.current_checker.checks_failed===0&&R.reviewer_qualification_pin.sha256===H(JSON.stringify(Q,null,2)+"\n").sha256);
 ok("all complete ordinary references",R.whole_ordinary_reference_count===Object.keys(I.references).length&&R.whole_ordinary_reference_bytes===Object.values(I.references).reduce((n,r)=>n+r.bytes,0));
 ok("all complete actual Git metadata",R.complete_git_metadata_records===Object.keys(I.custody).length&&R.actual_source_and_audit_leaves_verified===true);
 ok("no earlier pending checks counted current",Q.prepublication_dependency_checks.current_credit===false&&Q.prepublication_dependency_checks.checks_passed===218&&Q.prepublication_dependency_checks.unresolved_binding_checks===2);
 return{schema:"p196-independent-source-api-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}