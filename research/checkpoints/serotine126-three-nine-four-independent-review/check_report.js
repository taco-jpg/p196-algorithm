function checkSourceReviewReport(report,Q,R,H){
 const checks=[],C=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"}),f=R.endpoint,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 C("schema",report.schema==="p196-independent-source-api-review-v1");
 C("source status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 C("actual reviewed pair",report.reviewed_commit===Q.identity.pair);
 C("actual current author documents",report.reviewed_author_documents===Q.identity.current_documents);
 C("actual current author final",report.reviewed_author_final===Q.identity.current_final);
 C("exact module",report.module===R.module);
 C("sole endpoint",eq(report.endpoints,[f]));
 C("one full imported type",report.explicit_imported_types===1);
 for(const[k,t]of [["source",Q.source],["audit",Q.audit]]){
  C(k+" complete byte digest",report[k].bytes===H(t).bytes&&report[k].sha256===H(t).sha256);
  C(k+" both Git aliases",report[k].git_blob===H(t).git_blob&&report[k].git_blob_sha1===H(t).git_blob);
  C(k+" actual pair and full path",report[k].commit===Q.identity.pair&&report[k].path===Q.identity.author_prefix+"/"+Q.identity[k].path);
 }
 C("complete trimmed public map",eq(report.full_public_types,{[f]:R.full_public_type}));
 C("complete trimmed audit map",eq(report.full_expanded_types,{[f]:R.full_expanded_type}));
 C("complete raw public map",eq(report.raw_public_types,{[f]:R.raw_public_type}));
 C("complete raw audit map",eq(report.raw_expanded_types,{[f]:R.raw_audit_type}));
 C("literal trimmed equality flag",report.full_expanded_audit_matches_public_type_byte_for_byte===true&&R.full_public_type===R.full_expanded_type);
 C("literal raw equality flag",report.raw_public_and_audit_byte_identical===true&&R.raw_public_type===R.raw_audit_type);
 C("complete caller map",eq(report.argument_order,{[f]:R.argument_order})&&eq(report.explicit_argument_counts,{[f]:9}));
 C("both actual import lists",eq(report.direct_imports,R.source_imports)&&eq(report.imports,R.source_imports));
 C("both complete reads",report.source_read_completely===true&&report.audit_read_completely===true);
 C("independent executed result",R.status==="PASS"&&report.checks_passed===R.checks_passed&&report.checks_failed===0&&R.checks_failed===0);
 C("no source blockers or edits",report.blockers.length===0&&report.source_corrections_requested.length===0);
 C("sixteen substantive findings",report.findings.length===16&&report.mathematical_findings_count===16);
 C("prior donor and template authorship",eq(report.independence_disclosure,Q.independence));
 C("resolved actual runner correction",report.documentary_correction.status==="RESOLVED"&&report.documentary_correction.changed_bytes===2&&report.documentary_correction.source_or_audit_change===false);
 C("reviewer-only corrections retained",eq(report.reviewer_corrections,Q.reviewer_corrections));
 C("author checks separately attributed",report.author_checks_attributed.checks_passed===208&&report.author_checks_attributed.checks_failed===0&&report.author_checks_attributed.independent_review_credit===false);
 C("native pending and no parse claim",report.native_acceptance===false&&report.lean_parse_verified===false&&report.observed_native_axioms===null);
 C("all restricted actions zero",["reviewer_new_scalar_diagnostics","accepted_proof_reruns","original_endpoint_requests","binary_reads","native_actions","intake_invocations","ref_mutations"].every(k=>report[k]===0));
 C("original196 undecided",report.original196_status==="UNDECIDED");
 C("full scope and width five retained",report.raw_public_types[f].includes("5 ≤ W ∧ W ≠ 6")&&!report.raw_public_types[f].includes("7 ≤ W"));
 C("current complete read custody",report.complete_read_custody.candidate_author_file_versions===30&&report.complete_read_custody.fresh_full_external_origin_files===8);
 const failed=checks.filter(x=>x.status==="FAIL");return{schema:"p196-independent-source-review-contract-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failed_checks:failed};
}
