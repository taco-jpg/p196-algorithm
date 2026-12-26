function checkCurrentSixReport(R,U,V,H){
const checks=[],C=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),K=JSON.parse(U.binding_files["CONTROL_REVIEW_CONTRACT.json"]),scope=JSON.parse(U.core_files["scope.json"]);
C("standard native control review schema and status",R.schema===K.required_schema&&R.status===K.required_status);
C("reviewed commit and source snapshot exact",R.reviewed_commit===U.identity.core&&R.source_snapshot===U.identity.core);
C("actual documentary binding and final pointers",R.final_binding_commit===U.identity.binding&&R.final_documentary_commit===U.identity.final);
C("fixed six complete seven endpoints and eighteen stages",R.new_module_count===6&&R.new_endpoint_count===7&&R.new_native_stages===18&&R.old_module_count===6);
C("exact independent target descriptor",R.target_descriptor_sha256===K.target_descriptor_sha256);
C("all source reports preserved and sources unedited",R.source_api_reviews_preserved===true&&R.source_audit_changed===false);
C("actual 435 independent check outcomes",R.checks_passed===435&&R.checks_failed===0&&R.checks.length===435&&eq(R.checks,V.checks)&&R.checks.every(x=>x.status==="PASS"));
C("all eighteen findings present",R.findings_count===18&&R.findings.length===18);
C("no blockers or requested source correction",R.blockers.length===0&&R.source_corrections_requested.length===0);
C("no native acceptance or activation claim",R.native_acceptance===false&&R.current_activation_approved===false);
for(const[role,x]of Object.entries(K.roles))C("exact required native role "+role,eq(R[role],x)&&["bytes","sha256","git_blob"].every(k=>H(U.core_files[x.path.slice(U.identity.gate.length+1)])[k]===x[k]));
C("six exact selected descriptors",eq(R.selected_sources,scope.targets));
C("six exact current source review pins",eq(R.selected_genuine_source_reports,scope.targets.map(x=>x.original_source_review)));
C("seven complete full public/audit types",Object.keys(R.full_public_types).length===7&&eq(R.full_public_types,R.full_expanded_types));
C("seven exact literal raw public/audit types",Object.keys(R.raw_public_types).length===7&&eq(R.raw_public_types,R.raw_expanded_types));
C("complete caller partition",eq(Object.values(R.explicit_argument_counts),[9,9,9,9,13,11,9]));
C("OneFour raw interval qualification explicit",R.raw_report_interval_qualifications.length===1&&R.raw_report_interval_qualifications[0].endpoint.includes("one_four_seven"));
C("whole executable inverses and routine boundaries",R.independent_reconstruction.controller_substitutions===19&&R.independent_reconstruction.workflow_substitutions===3&&R.independent_reconstruction.whole_callables===32&&R.independent_reconstruction.unchanged_whole_callables===27&&R.independent_reconstruction.unchanged_nested_closures===2);
C("accepted exclusions and import graft counts",R.accepted_modules_excluded===42&&R.original_git_grafts===111);
C("actual final parent amendment truthful",R.publication_ancestry.original_final_sole_parent_plan_fulfilled===false&&eq(R.publication_ancestry.actual_final_parents,[U.identity.core,U.identity.binding]));
C("complete current file readback partition",R.readbacks.core_complete_texts===96&&R.readbacks.documentary_and_receipt_versions===7&&R.readbacks.all_103_paths_hash_bound===true);
C("historical control and source-peer authorship disclosed",R.independence_disclosure.historical_baseline_control_author===true&&R.independence_disclosure.current_control_author===false&&R.independence_disclosure.selected_source_review_author.length===3);
C("no production original native or ref action",Object.values(R.operations).every(x=>x===0));
C("author reproduction separated from independent review",R.author_static_reproduction.distinct_from_current_independent_checks===true&&R.author_static_reproduction.checks_passed===280);
return{schema:"p196-r126-current-six-report-contract-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,failed_checks:checks.filter(x=>x.status==="FAIL")};
}