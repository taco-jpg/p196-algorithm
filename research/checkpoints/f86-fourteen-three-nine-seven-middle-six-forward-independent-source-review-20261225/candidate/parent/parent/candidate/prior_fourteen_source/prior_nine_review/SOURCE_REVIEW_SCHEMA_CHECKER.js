function validateRootNineReview(M,T,R,files,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,passed:H.canon(a)===H.canon(b)});
 eq("schema_status",[M.schema,M.status],[1,"PASS_UNCOMPILED"]);eq("candidate",M.candidate.commit,"8116aece4109f227756450cec7b0d808813494a1");
 for(const k of["source","audit","module","endpoint","public_telescope","complete_source_type","complete_literal_audit_type"])eq(k,M[k],T[k]);
 eq("original_counts",[M.original_binders,M.original_premises,M.conclusion_implications,M.additional_public_premises],[17,14,5,0]);eq("extra_premises",M.new_public_premises,[]);eq("whole_prior",M.whole_prior_conclusion_preserved,true);
 eq("scope",M.scope,{accepted_inputs:58,pending_inputs:3,new_modules:1,endpoints:1,total_nodes:62,project_edges:99,standard_edges:5});
 eq("independent479",[R.check_count,R.failed_count,M.static_verification.check_count],[479,0,479]);eq("author1266",[M.static_verification.author_records_reproduced,M.static_verification.whole_author_report_equal],[1266,true]);
 for(const k of["checker","report","input_recipe","evidence","author_report","author_reproduction"]){const b=M.static_verification[k];eq("binding:"+k,H.fingerprint(files[b.file]),{bytes:b.bytes,sha256:b.sha256,git_blob_sha1:b.git_blob_sha1,mode:b.mode});}
 eq("coverage",[M.body_coverage.current_files,M.body_coverage.whole_text_paths,M.body_coverage.fresh_complete_body_reads,M.body_coverage.exact_complete_body_reuses],[248,70,39,31]);
 eq("copies_APIs",[M.private_copy_and_API_review.exact_private_copies,M.private_copy_and_API_review.current_API_headers],[29,18]);
 eq("independence",[M.independence.reviewer,M.independence.current_source_author,M.independence.current_source_authored_by_reviewer],["Root64","Uniform",false]);
 eq("native_null",[M.native_acceptance,M.new_object,M.control_approval,M.compiled],[null,null,null,false]);
 eq("execution_zero",[M.execution.Lean,M.execution.kernel_replay,M.execution.original_endpoint_requests],[0,0,0]);eq("generic_reuse",[M.mathematical_review.generic_supplier_rederived,M.mathematical_review.generic_index],[false,21]);
 eq("no_source_changes",[M.candidate_correction_requested,M.current_findings],[false,[]]);eq("global_undecided",M.global_result,"P196_UNDECIDED");
 const failed=checks.filter(x=>!x.passed);return{schema:1,status:failed.length?"FAIL":"PASS_CURRENT_SOURCE_REVIEW_SCHEMA",check_count:checks.length,failed_count:failed.length,checks,failed};
}
