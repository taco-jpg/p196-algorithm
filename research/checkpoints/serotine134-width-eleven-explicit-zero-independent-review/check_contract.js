function checkW11ZeroReport(R,I){
 const checks=[],ck=(name,p)=>checks.push({name,passed:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("standard sourceAPI status",R.schema==="p196-independent-source-api-review-v1"&&R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&!R.native_acceptance);
 ck("actual current reviewed source",R.reviewed_commit===I.source.commit&&R.source_origin_commit===I.source.commit&&eq(R.source,I.source));
 ck("original audit origin",R.audit_origin_commit===I.original_audit.commit&&eq(R.audit,I.original_audit));
 ck("full two-endpoint inventory",R.full_type_count===2&&R.full_endpoint_count===2&&R.explicit_imported_types===2&&eq(R.endpoints,I.prior_review.endpoints));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("complete literal "+k,eq(R[k],I.prior_review[k])&&eq(R[k],I.author_api[k])&&Object.keys(R[k]).length===2);
 ck("exact caller counts and full lists",eq(R.argument_order,I.prior_review.argument_order)&&eq(R.explicit_argument_counts,I.prior_review.explicit_argument_counts));
 ck("current28 and zero blockers",R.checks_passed===28&&R.checks_failed===0&&R.blockers.length===0);
 ck("eight findings and current authorship",R.findings.length===8&&R.authorship_disclosure.includes("Root authored")&&R.authorship_disclosure.includes("R134 authored"));
 ck("whole source audit public proof read",R.whole_source_read&&R.whole_audit_read&&R.all_current_public_bodies_read&&R.full_expanded_audit_matches_public_type_byte_for_byte);
 ck("separate prior43 and author26",R.prior_genuine.checks_passed===43&&!R.prior_genuine.native_acceptance&&R.author_checks.reported_passed===26&&!R.author_checks.reexecuted);
 ck("actual source-bound author final",R.source_author_final===I.author_final_meta.sha&&I.author_final_meta.parents.length===1&&I.author_final_meta.parents[0].sha===I.author_docs_meta.sha&&I.author_docs_meta.parents.length===1&&I.author_docs_meta.parents[0].sha===R.reviewed_commit);
 ck("actual author API authority",I.author_api.source_origin_commit===R.source_origin_commit&&I.author_api.audit_origin_commit===R.audit_origin_commit&&I.author_api.source_pin.git_blob===R.source.git_blob&&I.author_api.audit_pin.git_blob===R.audit.git_blob);
 ck("actual source and audit leaves",I.source_binding.leaf.sha===R.source.git_blob&&I.audit_binding.leaf.sha===R.audit.git_blob&&I.source_meta.sha===R.reviewed_commit);
 ck("no original proof native or finite replay",Object.values(R.operations).every(x=>x===0));
 return{schema:"p196-width-eleven-zero-branch-report-contract-v1",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks};
}
