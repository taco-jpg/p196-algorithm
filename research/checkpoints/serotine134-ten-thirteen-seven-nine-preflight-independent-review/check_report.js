function checkTask41RepairReport(I,B,R,C,H,Q){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),can=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(can).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+can(x[k])).join(",")+"}",eq=(a,b)=>can(a)===can(b),A=JSON.parse(B.api),G=JSON.parse(B.old_review);
 ok("standard schema/status",R.schema==="p196-independent-source-api-review-v1"&&R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ok("independent reviewer",R.reviewer==="R134 /root/verification_access"&&R.source_author==="Root95 /root");
 ok("current source origin",R.reviewed_commit===I.reviewed_commit&&R.source_origin_commit===I.reviewed_commit&&R.source_origin_path===I.source_origin.path&&eq(R.source,I.source_origin));
 ok("original audit origin",R.audit_origin_commit===I.audit_origin.commit&&R.audit_origin_path===I.audit_origin.path&&eq(R.audit,I.audit_origin));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ok("complete map/"+k,eq(R[k],A[k])&&eq(R[k],G[k]));
 ok("two numeric full APIs",R.full_type_count===2&&R.full_endpoint_count===2&&R.explicit_imported_types===2&&eq(R.endpoints,A.endpoints));
 ok("literal raw type lengths",eq(R.complete_raw_type_bytes,[223,3329])&&eq(R.complete_trimmed_type_bytes,[217,3323]));
 ok("all source raw pins",eq(R.raw_public_type_pins,Object.fromEntries(Object.entries(A.raw_public_types).map(([k,v])=>[k,H(v)]))));
 ok("all audit raw pins",eq(R.raw_expanded_type_pins,Object.fromEntries(Object.entries(A.raw_expanded_types).map(([k,v])=>[k,H(v)]))));
 ok("diagnostic commands exact",eq(R.source_axiom_commands,A.endpoints)&&eq(R.audit_axiom_commands,A.endpoints)&&eq(R.source_axiom_resolved_endpoints,A.endpoints));
 ok("current88 independent checks",R.checks_passed===88&&C.checks_passed===88&&R.checks_failed===0&&C.checks_failed===0);
 ok("eight current findings",R.findings_count===8&&R.findings.length===8&&R.blockers.length===0);
 ok("exact delta attribution",R.current_delta.frames===4&&R.current_delta.byte_growth===194&&R.current_delta.literal_headers===26&&R.current_delta.literal_whole_declarations===22);
 ok("whole module retained",R.whole_source_and_audit_read&&R.private_theorem_bodies_read&&R.complete_public_proof_read&&R.declaration_count===26&&R.public_declaration_count===2);
 ok("full parent payload preserved",eq(R.parent_type_frame,G.parent_type_frame));
 ok("historical232/40 separate",R.inherited_mathematical_review.checks_passed===232&&R.inherited_mathematical_review.report_contract_checks===40&&R.inherited_mathematical_review.executed_by_reviewer===false&&R.inherited_mathematical_review.applies_to_original_source_only===true);
 ok("old findings retained",eq(R.inherited_mathematical_findings,G.findings));
 ok("unchanged dependency review authority",eq(R.dependencies,G.dependencies)&&eq(R.reused_genuine_reviews,G.reused_genuine_reviews));
 ok("author64 and scalar304 separate",R.author_checks_attributed.checks_passed===64&&R.author_checks_attributed.executed_by_reviewer===false&&R.historical_scalar_evidence.values===304&&R.historical_scalar_evidence.executed_by_reviewer===false);
 ok("all15 ordinary inputs",R.whole_ordinary_reference_count===15&&Object.keys(I.references).length===15);
 ok("actual metadata",R.complete_git_metadata_records===2&&R.actual_source_and_audit_leaves_verified);
 ok("qualification pin",eq(R.reviewer_qualification_pin,H(JSON.stringify(Q,null,2)+"\n")));
 ok("no native credit",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_axioms===null&&R.original196_status==="UNDECIDED");
 ok("no forbidden operations",Object.entries(I.operations).every(([k,v])=>v===0&&R[k]===0));
 return{schema:"p196-independent-source-api-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
