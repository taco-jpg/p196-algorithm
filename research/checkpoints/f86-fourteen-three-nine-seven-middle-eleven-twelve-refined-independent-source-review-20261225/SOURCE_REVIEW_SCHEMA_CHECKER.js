function verifyRefinedSourceReviewSchema(report,source,audit,H){
 const records=[];const add=(id,pass)=>records.push({id,pass:!!pass});
 const sf=H.fingerprint(source),af=H.fingerprint(audit);
 add("schema",report.schema===1);add("status",report.status==="PASS_UNCOMPILED");
 add("candidate.exact_shape",H.canon(Object.keys(report.candidate).sort())===H.canon(["commit","packet_tree","root","tree"].sort()));
 add("candidate.sha",/^[0-9a-f]{40}$/.test(report.candidate.commit)&&/^[0-9a-f]{40}$/.test(report.candidate.tree)&&/^[0-9a-f]{40}$/.test(report.candidate.packet_tree));
 add("source.identity",report.source.bytes===sf.bytes&&report.source.sha256===sf.sha256&&report.source.git_blob_sha1===sf.git_blob_sha1);
 add("audit.identity",report.audit.bytes===af.bytes&&report.audit.sha256===af.sha256&&report.audit.git_blob_sha1===af.git_blob_sha1);
 add("scope",H.canon(report.exact_source_scope)===H.canon({new_modules:1,endpoints:1}));
 add("binders",report.original_binders===17);add("premises",report.original_premises===14);add("implications",report.conclusion_implications===5&&report.original_conclusion_implications===5);
 add("no_additional_premises",report.additional_public_premises===0&&Array.isArray(report.new_public_premises)&&report.new_public_premises.length===0);
 add("full_source_alias",report.full_type===report.complete_source_type&&report.complete_source_type.startsWith("\n"));
 add("full_literal_alias",report.full_literal_type===report.complete_literal_audit_type&&report.complete_literal_audit_type.startsWith("\n"));
 add("type_in_source",source.includes(report.complete_source_type+" := by\n"));
 add("type_in_audit",audit.includes("example"+report.complete_literal_audit_type+" := by\n"));
 add("whole_parent_retained",report.whole_prior_conclusion_preserved===true);
 add("source_author_disclosed",report.independence.source_author==="Root64 / bowen"&&report.independence.current_source_authorship===false);
 add("reviewer_disclosed",report.independence.reviewer==="uniform_gluing"&&report.independence.prior_middle_source_authorship===true);
 add("no_reviewer_mutation",report.source_edits_by_current_reviewer===false);
 add("no_unresolved_defect",Array.isArray(report.current_findings.concrete_unresolved_source_defects)&&report.current_findings.concrete_unresolved_source_defects.length===0);
 add("current_data_pass",report.static_verification.check_count>=1106&&report.static_verification.failed===0);
 add("native_not_claimed",report.compiled===false&&report.native_acceptance===false&&report.new_object===null);
 add("no_executed_native",Object.values(report.execution).every(x=>x===0));
 add("global_result",report.global_result==="UNDECIDED");
 return{schema:1,status:records.every(x=>x.pass)?"PASS_SOURCE_REVIEW_SCHEMA":"FAIL_SOURCE_REVIEW_SCHEMA",check_count:records.length,failed:records.filter(x=>!x.pass),records};
}
