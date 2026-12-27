"use strict";
function verifyQ17ProfileReviewSchema(main,report,contract){
 const checks=[],a=(id,pass)=>checks.push({id,pass:pass===true});
 a("schema1",main.schema===1);
 a("status_source_only",main.status==="PASS_UNCOMPILED"&&main.compiled===false&&main.native_acceptance===null&&main.new_object===null&&main.control_approval===null);
 a("candidate_commit",main.candidate.commit==="7e34a365d96038bbf8cc1e872f0b019872a005cb"&&main.candidate_commit===main.candidate.commit);
 a("candidate_root",main.candidate.root==="research/checkpoints/f86-fourteen-three-nine-q17-eight-twentieth-profile-source-20261225");
 a("candidate_tree_packet",main.candidate.tree==="b6a535098287a78e16ea44bb045a947af3242d7f"&&main.candidate.packet_tree==="f47dcd1b26b125feda4c5d68f7c9b195ae53045a");
 a("source_identity",main.source.bytes===26273&&main.source.sha256===contract.source.sha256&&main.source.git_blob_sha1===contract.source.git_blob_sha1);
 a("audit_identity",main.audit.bytes===18863&&main.audit.sha256===contract.audit.sha256&&main.audit.git_blob_sha1===contract.audit.git_blob_sha1);
 a("module_endpoint",main.module===contract.module&&main.endpoint===contract.endpoint);
 a("scope_single",main.exact_source_scope.new_modules===1&&main.exact_source_scope.endpoints===1);
 a("scope_closure",main.scope.accepted_inputs===59&&main.scope.pending_dependencies===3&&main.scope.total_nodes===63&&main.scope.project_edges===100&&main.scope.standard_edges===5);
 a("original17_14_5",main.original_binders===17&&main.original_premises===14&&main.conclusion_implications===5&&main.original_conclusion_implications===5&&main.additional_public_premises.length===0);
 a("whole_source_type",main.complete_source_type===contract.complete_source_type&&main.full_type===contract.complete_source_type);
 a("whole_literal_type",main.complete_literal_audit_type===contract.complete_literal_audit_type&&main.full_literal_type===contract.complete_literal_audit_type);
 a("whole_telescope_with_LF",main.public_telescope===contract.public_telescope&&main.public_telescope.startsWith("\n"));
 a("independent_current_report",main.static_verification.check_count===report.check_count&&report.check_count===824&&report.failed.length===0&&main.static_verification.failed===0);
 a("author_current1868",main.static_verification.current_author_checks===1868&&main.static_verification.current_author_report_exact===true);
 a("old_suites_not_rerun",main.static_verification.historical_author_or_review_suites_rerun===false&&main.static_verification.publication_suite_rerun===false);
 a("whole_coverage_qualified",main.coverage.whole_text_paths===68&&main.coverage.fresh_saved_git_path_reads===66&&main.coverage.exact_previous_whole_body_reuses===2&&main.coverage.actual_current_leaves===518&&!main.coverage.all_518_fresh_whole_reads_claimed);
 a("source_roles",main.reviewer_roles.source_author==="/root/uniform_gluing"&&main.reviewer_roles.current_reviewer==="/root/audit_existing"&&main.reviewer_roles.current_source_edits_by_reviewer===0);
 a("execution_zero",["Lean","project_helpers","controllers","models","native","original_endpoints","ref_updates"].every(k=>main.execution[k]===0));
 a("pending_unchanged",main.dependency_qualification.pending_source_commits.length===3&&main.dependency_qualification.pending_native_acceptance===null&&main.dependency_qualification.later_Case_native_acceptance===null);
 a("P196_undecided",main.P196==="UNDECIDED");
 const failed=checks.filter(x=>!x.pass);return {schema:1,status:failed.length?"FAIL_REVIEW_SCHEMA":"PASS_REVIEW_SCHEMA",check_count:checks.length,failed,checks};
}
