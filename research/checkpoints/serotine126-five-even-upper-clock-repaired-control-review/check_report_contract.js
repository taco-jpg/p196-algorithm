function checkRecoveredReport(R,Q,V,H){
const checks=[],C=(id,b)=>checks.push({id,status:b?"PASS":"FAIL"}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),K=JSON.parse(Q.other_files["binding/CONTROL_REVIEW_CONTRACT.json"].text),S=JSON.parse(Q.core_files["scope.json"]),G="research/checkpoints/serotine95-affine-nine-consumers-native-gate/";
C("native-required schema and status",R.schema===K.required_schema&&R.status===K.required_status);
C("exact reviewed/source core",R.reviewed_commit==="806577e44244a0d8109f6cbb6f941a6d847b2b9b"&&R.source_snapshot===R.reviewed_commit);
C("actual binding and final",R.final_binding_commit==="18a6ac5b61fdea3e9c5dff424237300cb2671d04"&&R.final_documentary_commit==="ba159773377bd6e888336bdfdd342469c3af0e9d");
C("fixed5/full5/15/old6",R.new_module_count===5&&R.new_endpoint_count===5&&R.new_native_stages===15&&R.old_module_count===6);
C("exact descriptor",R.target_descriptor_sha256===K.target_descriptor_sha256);
C("current selected bytes and genuine reviews preserved",R.source_api_reviews_preserved===true&&R.source_audit_changed===false&&eq(R.selected_sources,S.targets)&&eq(R.selected_genuine_source_reports,S.targets.map(x=>x.original_source_review)));
C("actual439 reconstructed checks0",R.checks_passed===439&&R.checks_failed===0&&eq(R.checks,V.checks)&&R.checks.length===439&&R.checks.every(x=>x.status==="PASS"));
C("current259core180final sections",eq(R.sections,{current_core_including_source_api:259,complete_bytes_origins_final_metadata:180}));
C("16 substantive findings",R.findings_count===16&&R.findings.length===16);
C("no candidate correction or native claim",R.blockers.length===0&&R.source_corrections_requested.length===0&&R.native_acceptance===false&&R.current_activation_approved===false);
for(const[k,p]of Object.entries(K.roles))C("exact required role "+k,eq(R[k],p)&&["bytes","sha256","git_blob"].every(z=>H(Q.core_files[p.path.slice(G.length)])[z]===p[z]));
C("five raw/full type maps exact",Object.keys(R.raw_public_types).length===5&&eq(R.raw_public_types,R.raw_expanded_types)&&eq(R.full_public_types,R.full_expanded_types));
C("caller13/13/9/5/9",eq(Object.values(R.explicit_argument_counts),[13,13,9,5,9]));
C("old6/111/55 preserved",R.old_module_count===6&&R.original_git_grafts===111&&R.accepted_modules_excluded===55);
C("complete114 current versions",R.readbacks.current_core===107&&R.readbacks.binding===6&&R.readbacks.final_receipt===1&&R.readbacks.total_complete_current_versions===114);
C("authorship and genuine source peers disclosed",R.independence_disclosure.historical_baseline_control_author===true&&R.independence_disclosure.current_control_author===false&&R.independence_disclosure.selected_source_authorship.length===2&&R.independence_disclosure.genuine_source_approvals_preserved===true);
C("historical lost results are not added",R.runtime_recovery.historical_report_never_published===true&&R.runtime_recovery.counts_added_together===false&&R.runtime_recovery.current439_reconstructed_checks_replace_unpublished_evidence===true);
C("author303 and Root500 are separate",R.author_static_reproduction.checks_passed===303&&R.author_static_reproduction.distinct_from_current_independent_checks===true&&R.current_root_control.checks_substituted===false);
C("no forbidden production operations",Object.values(R.operations).every(x=>x===0));
return{schema:"p196-r126-recovered-five-native-report-contract-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,failed_checks:checks.filter(x=>x.status==="FAIL")};
}