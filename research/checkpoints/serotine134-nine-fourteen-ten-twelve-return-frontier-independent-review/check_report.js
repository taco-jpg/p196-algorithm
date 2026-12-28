function checkReport(I,R,H,F){
 const checks=[],ck=(id,p)=>checks.push({id,passed:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),A=JSON.parse(I.bodies.api),E=I.author_evidence,AR=JSON.parse(E.bodies["author-report"]),ARc=JSON.parse(E.bodies["author-receipt"]),AM=JSON.parse(E.bodies["author-meta"]),FM=JSON.parse(E.bodies["author-final-meta"]),Q=JSON.parse(F["REVIEWER_QUALIFICATION.json"]);
 ck("standard-schema",R.schema==="p196-independent-source-api-review-v1");
 ck("source-api-status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("reviewer-author-independence",R.reviewer.includes("/root/verification_access")&&R.source_author==="Root95 /root"&&Q.current_independence===true&&Q.current_source_authored_or_modified_by_reviewer===false);
 for(const k of["reviewed_commit","source_origin_commit","source_origin"])ck("source-string-alias/"+k,typeof R[k]==="string"&&R[k]===I.source_commit);
 for(const k of["audit_origin_commit","audit_origin"])ck("audit-string-alias/"+k,typeof R[k]==="string"&&R[k]===I.audit_commit);
 for(const name of["source","audit"]){const ref=I.references[name];ck(name+"/origin-object",R[name].commit===ref.commit&&R[name].origin_commit===ref.commit);ck(name+"/paths",R[name].path===ref.path&&R[name+"_path"]===ref.path&&R[name+"_origin_path"]===ref.path);ck(name+"/pin",["bytes","sha256","git_blob"].every(k=>R[name][k]===ref[k]));ck(name+"/digest-alias",R[name+"_sha256"]===ref.sha256&&R[name+"_git_blob"]===ref.git_blob);}
 const meta=JSON.parse(I.bodies["core-meta"]);ck("source-actual-tree",R.source_core_tree===meta.tree.sha&&meta.sha===I.source_commit);ck("source-multiple-parent-record",eq(R.source_core_parents,meta.parents.map(x=>x.sha)));
 ck("author-final-alias",R.author_final===I.author_final&&R.author_packet_final===I.author_final&&R.author_commit===I.author_commit);
 ck("author-actual-parents",AM.sha===I.author_commit&&eq(AM.parents.map(x=>x.sha),[I.source_commit,"a8315b7544c6ccbaa590a76633019c012323db5c"]));
 ck("final-sole-author-parent",FM.sha===I.author_final&&FM.parents.length===1&&FM.parents[0].sha===I.author_commit);
 for(const[k,r]of Object.entries(E.references)){const p=H(E.bodies[k]);for(const z of["bytes","sha256","git_blob"])ck("author-ref/"+k+"/"+z,p[z]===r[z]);}
 ck("author-source-copy-literal",E.bodies["author-final-source"]===I.bodies.source);
 ck("author-audit-copy-literal",E.bodies["author-final-audit"]===I.bodies.audit);
 ck("author-current-count-attributed",AR.source_commit===I.source_commit&&AR.checks_passed===93&&AR.checks_failed===0&&R.author_checks_attributed.current===93&&R.author_checker_executions===0);
 ck("author-returned-receipt",ARc.source_core===I.source_commit&&ARc.author_commit===I.author_commit&&ARc.whole_returned_mjs_evaluated===true&&ARc.returned_checks_passed===93&&ARc.returned_checks_failed===0);
 ck("author-current-source-pin",eq(AR.source_pin,H(I.bodies.source))&&eq(AR.audit_pin,H(I.bodies.audit)));
 ck("endpoints-and-module",R.module===A.module&&eq(R.endpoints,A.endpoints)&&R.endpoints.length===2);
 for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","audit_callers"])ck("complete-current-map/"+k,eq(R[k],A[k])&&eq(Object.keys(R[k]),R.endpoints));
 ck("numeric-full-types",R.explicit_imported_types===2&&typeof R.explicit_imported_types==="number"&&R.full_type_count===2&&R.full_endpoint_count===2);
 for(let i=0;i<2;i++){const n=R.endpoints[i];ck("type-raw-size/"+i,H(R.raw_public_types[n]).bytes===[3921,226][i]&&R.raw_public_types[n]===R.raw_expanded_types[n]);ck("type-trim/"+i,R.raw_public_types[n].trim()===R.full_public_types[n]&&R.raw_expanded_types[n].trim()===R.full_expanded_types[n]);ck("explicit-callers/"+i,R.explicit_argument_counts[n]===9&&R.argument_order[n].length===9);}

 ck("current-counts",R.checks_passed===271&&R.checks_failed===0);
 ck("findings-and-blockers",R.findings_count===18&&R.findings.length===18&&R.findings.every(x=>x.status==="PASS")&&R.blockers.length===0);
 ck("whole-declaration-scope",R.declaration_count===39&&R.private_declaration_count===37&&R.public_declaration_count===2&&R.partial_source.retained_private_declarations===37&&R.partial_source.complete_bodies_literal===true);
 ck("whole-inspection",R.whole_source_and_audit_read===true&&R.private_theorem_bodies_read===true&&R.complete_public_proof_read===true);
 ck("source-preserved",R.source_changed===false&&R.reviewer_source_correction_requested===false);
 ck("complete-prints",eq(R.source_axiom_commands,R.endpoints.map(x=>"#print axioms "+x))&&eq(R.audit_axiom_commands,R.source_axiom_commands));
 ck("foundation-only-admission",eq(R.dependencies.direct_imports,["P196.Foundations.LychrelDigitSums"])&&R.dependencies.unaccepted_direct_source_dependencies.length===0&&R.dependencies.complementary_a1v0_source_is_not_a_dependency===true);
 ck("residual-cover-preserved",eq(R.residual_cover,JSON.parse(I.bodies.mathematics).branches));
 const refs=[...Object.values(I.references),...Object.values(E.references)];
 ck("complete-reference-count-bytes",R.whole_ordinary_reference_count===23&&R.whole_ordinary_reference_count===refs.length&&R.whole_ordinary_reference_bytes===refs.reduce((s,x)=>s+x.bytes,0));
 ck("reference-boundary",R.complete_source_or_documentary_text_count===14&&R.complete_actual_git_metadata_count===9);
 ck("mathematical-findings-pin",eq(H(F["MATHEMATICAL_REVIEW.md"]),R.mathematical_review_pin));
 ck("qualification-pin",eq(H(F["REVIEWER_QUALIFICATION.json"]),R.reviewer_qualification_pin));
 ck("prior-participation-disclosed",Q.prior_participation.includes("complementary")&&Q.complementary_source_is_not_a_dependency===true);
 ck("no-native-promotion",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_axioms===null&&R.original196_status==="UNDECIDED");
 for(const k of["lean_compiler_executions","native_processes","accepted_proof_replays","author_checker_executions","retained_scalar_census_executions","original_requests","original_log_reads","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"])ck("zero-execution/"+k,R[k]===0);
 ck("no-new-graph-census",R.new_graph_census===false&&Q.old_suite_or_census_replayed===false);
 return{schema:"p196-nine-fourteen-ten-twelve-report-contract-checks-v1",reviewed_commit:I.source_commit,checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks};
}
