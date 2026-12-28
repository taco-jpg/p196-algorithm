function checkPackage(I,F,R,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ok=(name,v)=>checks.push({name,pass:!!v});
 const A=JSON.parse(F["API_BINDINGS.json"]),B=JSON.parse(F["ACTUAL_SOURCE_BINDING.json"]),P=JSON.parse(F["AUTHOR_REPORT.json"]),D=JSON.parse(F["DEDUPLICATION.json"]),C=JSON.parse(F["CHECKER_CORRECTIONS.json"]);
 ok("bound-api-returned-exact",eq(A,I.bound_api));
 ok("actual-source-binding-core",B.source_commit===I.source_commit&&B.actual_core_commit.sha===I.source_commit&&B.source_tree===I.source_tree);
 ok("actual-source-binding-all-leaves",eq(B.actual_core_leaves,I.actual_core_leaves)&&B.whole_source_readbacks.length===7&&B.whole_source_readbacks.every(x=>x.whole_exact));
 ok("actual-source-binding-documentary-delta",B.source_api_binding_delta.all_prior_types_callers_paths_pins_literal===true&&eq(B.source_api_binding_delta.after_pin,H(F["API_BINDINGS.json"])));
 ok("author-report-current-identity",P.source_commit===I.source_commit&&P.source_origin_commit===I.source_commit&&P.audit_origin_commit===I.source_commit&&P.source_tree===I.source_tree);
 ok("author-check-counts",P.fresh_source_checks.passed===R.checks_passed&&P.fresh_source_checks.failed===R.checks_failed&&R.checks_failed===0);
 ok("author-checker-exact-pin",eq(P.fresh_source_checks.checker_pin,H(F["check_source.js"])));
 ok("author-complete-input-pin",eq(P.fresh_source_checks.complete_inputs_pin,H(F["INPUTS.json"])));
 ok("author-four-api-counts",P.explicit_imported_types===4&&eq(P.endpoints,A.endpoints)&&eq(P.explicit_argument_counts,A.explicit_argument_counts));
 ok("author-fifteen-findings",P.findings.length===15&&new Set(P.findings.map(x=>x.id)).size===15);
 ok("native-genuine-status-honest",P.status==="AUTHOR_SOURCE_API_PASS_NATIVE_PENDING"&&P.role==="source_author"&&P.genuine_review_pending===true&&P.native_acceptance===false&&B.native_acceptance===false);
 ok("all-operation-boundaries-zero",Object.values(P.operations).every(x=>x===0));
 ok("dedup-owned-lane-and-historical-qualification",D.owned_comment_id===8135955517&&D.owner_anchors.length===3&&D.qualification.includes("Issue481")&&D.qualification.includes("default branch"));
 ok("three-empty-named-code-searches",["code-one-five-fourteen","code-one-five-nine-ten","code-two-eleven-nine-one"].every(k=>D.complete_saved_results[k].structuredContent.results.length===0));
 ok("two-empty-named-issue-searches",["issue-one-five-fourteen","issue-one-five-nine-ten"].every(k=>D.complete_saved_results[k].structuredContent.issues.length===0));
 ok("historical-terminal-hit-preserved",D.complete_saved_results["issue-terminal"].structuredContent.issues.some(x=>x.issue_number===481));
 ok("observer-correction-disclosed",C.initial_result.passed===199&&C.initial_result.failed===7&&C.source_changed===false&&C.audit_changed===false&&C.initial_failures.length===7);
 return {schema:"p196-two-eleven-nine-one-author-package-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}