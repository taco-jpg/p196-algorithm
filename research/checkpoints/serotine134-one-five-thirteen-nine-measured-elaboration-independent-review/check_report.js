function checkReport(I,R,H,F){
 const rows=[],check=(id,p)=>rows.push({id,passed:!!p}),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const API=JSON.parse(I.bodies.api),A=I.author_evidence,AR=JSON.parse(A.bodies["author-report"]),receipt=JSON.parse(A.bodies["author-receipt"]),Q=JSON.parse(F["REVIEWER_QUALIFICATION.json"]),S=I.references.source,U=I.references.audit;
 check("standard-schema",R.schema==="p196-independent-source-api-review-v1");
 check("current-source-api-status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 check("reviewer-author-distinct",R.reviewer.includes("/root/verification_access")&&R.source_author.includes("/root")&&Q.current_source_authored_or_modified_by_reviewer===false&&Q.current_independence===true);
 for(const k of ["reviewed_commit","source_origin_commit","source_origin"])check("source-origin/"+k,typeof R[k]==="string"&&R[k]===I.source_commit);
 for(const k of ["audit_origin_commit","audit_origin"])check("audit-origin/"+k,typeof R[k]==="string"&&R[k]===I.audit_commit);
 for(const [label,ref]of [["source",S],["audit",U]]){
  check(label+"-object-origin",R[label].commit===ref.commit&&R[label].origin_commit===ref.commit);
  check(label+"-path-aliases",R[label].path===ref.path&&R[label+"_path"]===ref.path&&R[label+"_origin_path"]===ref.path);
  check(label+"-complete-pin",["bytes","sha256","git_blob"].every(k=>R[label][k]===ref[k]));
  check(label+"-flat-digest-aliases",R[label+"_sha256"]===ref.sha256&&R[label+"_git_blob"]===ref.git_blob);
 }
 check("actual-core-tree",R.source_core_tree===I.source_tree&&I.actual_core.tree.sha===I.source_tree);
 check("actual-core-parent",I.actual_core.parents.length===1&&R.source_core_parent===I.actual_core.parents[0].sha&&R.source_core_parent===I.formal_result_commit);
 check("author-final-aliases",R.author_packet_final===I.author_final&&R.author_final===I.author_final);
 check("author-actual-lineage",A.actual_author.sha===I.author_commit&&A.actual_author.parents.length===1&&A.actual_author.parents[0].sha===I.source_commit);
 check("final-actual-lineage",A.actual_final.sha===I.author_final&&A.actual_final.parents.length===1&&A.actual_final.parents[0].sha===I.author_commit);
 check("author-seven-additions",A.author_delta.length===7&&A.author_delta.every(x=>x.status==="added"&&x.path.startsWith(I.source_prefix+"/author/")));
 check("final-receipt-only",A.final_delta.length===1&&A.final_delta[0].status==="added"&&A.final_delta[0].path===I.source_prefix+"/author/PUBLICATION_READBACK.json");
 for(const [k,ref]of Object.entries(A.references)){const p=H(A.bodies[k]);check("author-evidence/"+k,["bytes","sha256","git_blob"].every(z=>p[z]===ref[z])&&ref.commit===I.author_final&&ref.path.startsWith(I.source_prefix+"/author/"));}
 check("author-receipt-source",receipt.source_core===I.source_commit&&receipt.author_commit===I.author_commit);
 check("author-evidence-separate",AR.checks_passed===171&&AR.checks_failed===0&&AR.reviewed_commit===I.source_commit&&R.author_checks_attributed.current===171&&R.author_checks_attributed.pre_reset_observation===139&&R.author_checker_executions===0);
 check("module-and-endpoints",R.module===API.module&&eq(R.endpoints,API.endpoints)&&R.endpoints.length===8);
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("complete-api-map/"+k,eq(R[k],API[k])&&eq(Object.keys(R[k]).sort(),R.endpoints.slice().sort()));
 const rawExpected=[198,212,181,197,222,223,1073,3981],argsExpected=[7,8,7,8,9,9,9,9];
 for(let i=0;i<R.endpoints.length;i++){const n=R.endpoints[i];check("endpoint/"+i+"/raw-and-expanded",R.raw_public_types[n]===R.raw_expanded_types[n]&&H(R.raw_public_types[n]).bytes===rawExpected[i]);check("endpoint/"+i+"/trim-and-callers",R.full_public_types[n]===R.raw_public_types[n].trim()&&R.full_expanded_types[n]===R.raw_expanded_types[n].trim()&&R.explicit_argument_counts[n]===argsExpected[i]&&R.argument_order[n].length===argsExpected[i]);}
 check("numeric-imported-types",typeof R.explicit_imported_types==="number"&&R.explicit_imported_types===8&&R.full_type_count===8&&R.full_endpoint_count===8);
 check("current-check-count",R.checks_passed===366&&R.checks_failed===0&&R.checks_kind.length>0);
 check("findings-and-no-blocker",R.findings_count===12&&R.findings.length===12&&R.findings.every(x=>x.status==="PASS")&&R.blockers.length===0);
 check("declaration-scope",R.declaration_count===50&&R.private_declaration_count===42&&R.public_declaration_count===8&&R.repair.other_whole_declarations_literal===45);
 check("exact-repair-scope",R.repair.exact_delta_bytes===598&&R.repair.frame_count===4&&R.repair.site_count===5&&R.repair.changed_declarations.length===5&&R.repair.all_headers_literal===true&&R.repair.all_full_public_types_literal===true&&R.repair.complete_forward_and_inverse===true);
 check("full-review-read-scope",R.whole_source_and_audit_read===true&&R.private_theorem_bodies_read===true&&R.complete_public_proof_read===true);
 check("source-not-modified",R.source_changed===false&&R.reviewer_source_correction_requested===false);
 for(const k of ["lean_compiler_executions","native_processes","accepted_proof_replays","author_checker_executions","retained_scalar_census_executions","new_graph_census","original_requests","original_log_reads","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"])check("execution-boundary/"+k,k==="new_graph_census"?R[k]===false:R[k]===0);
 check("native-not-promoted",R.native_acceptance===false&&R.lean_parse_verified===false&&Q.native_compiler_invoked===false&&Q.old_suite_or_census_replayed===false);
 check("complete-print-command-counts",R.source_axiom_commands.length===8&&R.audit_axiom_commands.length===8);
 check("old-reviews-attributed",R.inherited_reviews.length===2&&R.inherited_reviews[0].checks_passed===367&&R.inherited_reviews[1].checks_passed===196&&R.inherited_reviews[0].commit===I.references.prior_whole_review.commit&&R.inherited_reviews[1].commit===I.references.prior_review.commit);
 check("accepted-dependency-scope",R.dependencies.formal_result_commit===I.formal_result_commit&&R.dependencies.accepted_endpoint_count===6&&R.dependencies.current_Task42_native_acceptance===false&&R.dependencies.portable_custody_pending===true);
 const refs=[...Object.values(I.references),...Object.values(A.references)];
 check("ordinary-input-count-and-bytes",R.whole_ordinary_reference_count===refs.length&&R.whole_ordinary_reference_bytes===refs.reduce((s,x)=>s+x.bytes,0));
 check("mathematical-findings-file",eq(H(F["MATHEMATICAL_REVIEW.md"]),R.mathematical_review_pin));
 check("qualification-file",eq(H(F["REVIEWER_QUALIFICATION.json"]),R.reviewer_qualification_pin));
 return{schema:"p196-task42-current-report-contract-checks-v1",reviewed_commit:I.source_commit,checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows};
}
