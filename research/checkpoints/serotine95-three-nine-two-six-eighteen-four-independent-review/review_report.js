function checkResidualReport(R,V,M){
const checks=[],c=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),A=R.author.api;
c("genuine source schema",M.schema==="p196-independent-source-api-review-v1");
c("native-pending passing source status",M.status==="SOURCE_API_PASS_NATIVE_PENDING"&&M.native_acceptance===false&&M.lean_parse_verified===false);
c("actual repaired source pair",M.reviewed_commit===R.repair.sha&&M.source.commit===R.repair.sha&&M.audit.commit===R.repair.sha);
c("actual source and audit paths",M.source.path===R.actual_source_binding.path&&M.audit.path===R.actual_audit_binding.path);
c("complete corrected source identity",M.source.bytes===18052&&M.source.git_blob_sha1==="602ac28a122bb38ec940c091b042bfabce6d7d20");
c("complete corrected audit identity",M.audit.bytes===3042&&M.audit.git_blob_sha1==="53971d1711d6d15c0f247b6d235c1ae5aeff022e");
c("exact2 endpoint set",eq(M.endpoints,A.endpoints)&&M.explicit_imported_types===2);
for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","explicit_argument_counts","argument_order"])c("complete "+field,eq(M[field],A[field]));
c("both9 caller counts",Object.values(M.explicit_argument_counts).length===2&&Object.values(M.explicit_argument_counts).every(x=>x===9));
c("all126 current independent checks",M.checks_passed===126&&M.checks_failed===0&&V.checks_passed===126&&V.checks_failed===0&&eq(M.checks,V.checks));
c("no outstanding blockers",M.blockers.length===0);
c("sixteen complete mathematical findings",M.manual_findings_count===16&&M.manual_findings.length===16&&M.manual_findings.every(x=>x.topic&&x.finding));
c("source and audit corrections distinguished",M.source_corrections_requested===0&&M.audit_corrections_requested===1&&M.audit_corrections_resolved===1);
c("exact audit correction unchanged source",M.audit_scope_correction.source_unchanged===true&&M.audit_scope_correction.added_preamble_bytes===103&&M.audit_scope_correction.both_full_types_and_callers_unchanged===true);
c("no claimed observed native failure",M.audit_scope_correction.native_failure_observed===false);
c("author167 checks separately attributed",M.author_checks_attributed.passed===167&&M.author_checks_attributed.failed===0&&M.author_checks_attributed.independent_reproduction===true);
c("current complete evidence read counts",M.source_document_files_completely_read===30&&M.supplemental_complete_authoritative_blob_reads===5);
c("contribution disclosure retained",eq(M.independence,R.independence)&&M.reviewer==="Root95"&&M.source_author==="R126");
c("reviewer projection correction preserved",M.reviewer_corrections.length===1&&M.reviewer_corrections[0].initial_failed===1&&M.reviewer_corrections[0].source_changed===false);
c("no proof census original or native action",M.accepted_proof_replays===0&&M.new_scalar_censuses===0&&M.original_endpoint_requests===0&&M.native_actions===0&&M.ref_mutations===0);
c("current five selection unchanged",M.current_five_scope_changed===false);
c("P196 remains undecided",M.original196_status==="UNDECIDED");
return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,blockers:checks.filter(x=>!x.pass).map(x=>x.name)};
}