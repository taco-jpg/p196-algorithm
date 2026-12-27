function checkReviewContract(report,I,H){
 const checks=[];const check=(name,pass)=>checks.push({name,pass:!!pass});
 const old=JSON.parse(I.records.prior_review.body),r=JSON.parse(I.records.measured_repair.body);
 check("schema",report.schema==="p196-independent-source-api-review-v1");
 check("current-pass",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.checks_passed===72&&report.checks_failed===0);
 check("distinct-reviewer",report.reviewer==="R134 /root/verification_access"&&report.independence.current_repair_authorship===false);
 check("current-source-commit",report.reviewed_commit===I.records.new_source.origin.commit&&report.source_origin_commit===report.reviewed_commit&&report.source.commit===report.reviewed_commit);
 check("current-source-pin",report.source.bytes===I.records.new_source.pin.bytes&&report.source.sha256===I.records.new_source.pin.sha256&&report.source.git_blob===I.records.new_source.pin.git_blob);
 check("literal-audit-authority",report.audit.commit===I.prior_target.audit.commit&&report.audit.path===I.prior_target.audit.path&&report.audit.git_blob===I.prior_target.audit.git_blob);
 check("documentary-copy-distinct",report.documentary_audit_copy.commit===report.source.commit&&report.documentary_audit_copy.sha256===report.audit.sha256);
 check("two-selected-endpoints",report.endpoints.length===2&&JSON.stringify(report.endpoints)===JSON.stringify(old.endpoints));
 check("two-full-imports",report.full_type_count===2&&report.explicit_imported_types===2);
 check("complete-raw-type-map",report.endpoints.every(k=>report.raw_public_types[k]===old.raw_public_types[k]&&H(report.raw_public_types[k]).sha256===report.raw_type_pins[k].sha256));
 check("complete-trimmed-type-map",report.endpoints.every(k=>report.full_public_types[k]===old.full_public_types[k]&&report.full_public_types[k]===report.raw_public_types[k].trim()));
 check("literal-audit-type-claim",report.raw_public_and_audit_byte_identical===true&&report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 check("full-caller-vectors",report.explicit_argument_counts[report.endpoints[0]]===8&&report.explicit_argument_counts[report.endpoints[1]]===9&&report.endpoints.every(k=>report.argument_order[k].length===report.explicit_argument_counts[k]));
 check("six-byte-only-frame",report.exact_repair.bytes_removed===6&&report.exact_repair.before===r.frame.before&&report.exact_repair.after===r.frame.after&&report.exact_repair.inverse_exact);
 check("prior-math-qualified",report.prior_review.checks_passed===58&&report.prior_review.current_checks_reexecuted===0&&report.prior_review.status==="SOURCE_API_PASS_NATIVE_PENDING");
 check("measured-identity",report.measured_failure.run_id===52155028193&&report.measured_failure.job_id===161274610555&&report.measured_failure.failed_stage==="05-compile");
 check("new-source-native-pending",report.native_acceptance===false&&report.native_status==="PENDING"&&report.parsing_or_elaboration_claim===false);
 check("current-four-remain-separate",report.current_dependency_status.length===4&&report.current_dependency_status.every(x=>x.module!==report.module&&x.replayed_here===false));
 check("zero-process-boundary",Object.values(report.actions).every(x=>x===0)&&report.blockers.length===0&&report.candidate_corrections.length===0);
 check("honest-self-binding",report.publication.report_commit===null&&report.original196_status==="UNDECIDED");
 return {schema:"p196-source-api-current-contract-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
