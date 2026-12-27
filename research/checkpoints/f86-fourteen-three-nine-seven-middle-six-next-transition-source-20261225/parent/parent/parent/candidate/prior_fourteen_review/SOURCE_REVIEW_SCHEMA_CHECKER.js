function validateRootFourteenReview(M,T,R,files,H){
const checks=[],eq=(name,a,b)=>checks.push({name,passed:H.canon(a)===H.canon(b)});
eq("schema_status",[M.schema,M.status],[1,"PASS_UNCOMPILED"]);
eq("candidate",M.candidate,{commit:"31fe343186785a6c3eea9e1e48a870f563d1a8d5",tree:"33cd61d0da89748b7992952da42eecaa9ab75685",root:"research/checkpoints/f86-fourteen-three-nine-seven-twentieth-fourteen-exclusion-source-20261225",packet_tree:"be547d6a98c255b92564d924c2b4cafda4e59777"});
for(const k of ["source","audit","module","endpoint","public_telescope","complete_source_type","complete_literal_audit_type"])eq(k,M[k],T[k]);
eq("original_counts",[M.original_binders,M.original_premises,M.conclusion_implications,M.original_conclusion_implications,M.additional_public_premises],[17,14,5,5,0]);
eq("extra_premises",M.new_public_premises,[]);eq("whole_prior",M.whole_prior_conclusion_preserved,true);
eq("scope",M.scope,{accepted_inputs:59,pending_inputs:3,new_modules:1,endpoints:1,total_nodes:63,project_edges:100,standard_edges:5});
eq("independent585",[R.check_count,R.failed_count,M.static_verification.check_count],[585,0,585]);
eq("author2521",[M.static_verification.author_records_reproduced,M.static_verification.whole_author_report_equal],[2521,true]);
for(const k of ["checker","report","input_recipe","evidence","author_report","author_reproduction"]){const b=M.static_verification[k];eq("binding:"+k,H.fingerprint(files[b.file]),{bytes:b.bytes,sha256:b.sha256,git_blob_sha1:b.git_blob_sha1,mode:b.mode});}
eq("coverage",[M.body_coverage.current_files,M.body_coverage.current_authored,M.body_coverage.whole_text_paths,M.body_coverage.fresh_complete_body_reads,M.body_coverage.exact_complete_body_reuses],[312,45,82,36,46]);
eq("copies_APIs",[M.private_copy_and_API_review.exact_private_copies,M.private_copy_and_API_review.explicit_transfer_qualification_adaptations,M.private_copy_and_API_review.complete_declarations,M.private_copy_and_API_review.current_API_headers],[32,2,41,19]);
eq("independence",[M.independence.reviewer,M.independence.current_source_author,M.independence.current_source_authored_by_reviewer],["Root64","Uniform",false]);
eq("native_null",[M.native_acceptance,M.new_object,M.control_approval,M.compiled],[null,null,null,false]);
eq("execution_zero",[M.execution.Lean,M.execution.kernel_replay,M.execution.original_endpoint_requests],[0,0,0]);
eq("accepted_transfer_reuse",[M.mathematical_review.generic_supplier_rederived,M.mathematical_review.matched_transfer_reuse,M.mathematical_review.new_private_helpers_read_completely],[false,true,6]);
eq("no_source_changes",[M.candidate_correction_requested,M.current_findings],[false,[]]);
eq("case_failure_preserved",M.current_native_dependency_resolution.Case_actual_failed_original,"cc11e035c0a1c4d20760e5dfadf71dbc8a6f722d");
eq("global_undecided",M.global_result,"P196_UNDECIDED");
const failed=checks.filter(x=>!x.passed);return{schema:1,status:failed.length?"FAIL":"PASS_CURRENT_SOURCE_REVIEW_SCHEMA",check_count:checks.length,failed_count:failed.length,checks,failed};
}
