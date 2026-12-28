"use strict";
module.exports=function checkReport(R,I,S,H){
 const rows=[],ck=(id,p)=>rows.push({id,pass:!!p}),F=id=>I.references.find(r=>r.id===id).text,API=JSON.parse(F("api")),N=I.config.endpoint,C=I.config,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("standard-schema",R.schema==="p196-independent-source-api-review-v1");
 ck("source-only-pass",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.native_acceptance===false);
 ck("current-source-snapshot",R.reviewed_commit===C.source_core&&S.source_commit===C.source_core);
 ck("exact-module-endpoint",R.module===C.module&&eq(R.endpoints,[N]));
 ck("no-blockers",eq(R.blockers,[])&&R.checks_failed===0&&S.checks_failed===0);
 ck("actual-current-check-count",R.checks_passed===308&&R.checks_passed===S.checks_passed&&S.rows.length===308&&S.rows.every(x=>x.pass));
 ck("non-author-reviewer",R.reviewer_agent==="/root/native117_retry"&&R.source_author_agent==="/root"&&R.independence.current_source_authorship===false);
 for(const role of ["source","audit"]){for(const alias of role==="source"?["source_origin","source_origin_commit","source_snapshot"]:["audit_origin","audit_origin_commit","audit_snapshot"])ck("strict-string-"+alias,typeof R[alias]==="string"&&R[alias]===C.source_core);
  ck(role+"-entry-commit",R[role].commit===C.source_core);ck(role+"-full-path",R[role].path===API[role].path);
  const p=H(F(role));for(const k of ["bytes","sha256","git_blob"])ck(role+"-pin-"+k,R[role][k]===p[k]&&R[role][k]===API[role][k]);
 }
 ck("full-source-audit-type-equality",R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ck("standard-endpoint-map-representation",R.type_representation==="standard-endpoint-maps-trimmed");
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){ck(k+"-exact-endpoint-set",R[k]&&!Array.isArray(R[k])&&eq(Object.keys(R[k]),[N]));ck(k+"-complete-content",R[k][N]===(k.startsWith("raw_")?S.full_raw_type:S.full_trimmed_type));}
 for(const k of ["explicit_imported_types","full_type_count","full_endpoint_count"])ck(k+"-numeric-one",typeof R[k]==="number"&&Number.isInteger(R[k])&&R[k]===1);
 ck("exact-eight-callers",eq(R.argument_order[N],S.argument_order)&&R.explicit_argument_counts[N]===8);
 ck("raw-type-pin",eq(R.raw_type_pins[N],H(S.full_raw_type)));
 ck("trimmed-type-pin",eq(R.full_type_pins[N],H(S.full_trimmed_type)));
 ck("whole-source-audit-inspected",R.whole_current_source_read===true&&R.whole_original_audit_read===true&&R.whole_profile_bodies_compared===true);
 ck("source-audit-unchanged",R.source_modified===false&&R.audit_modified===false&&eq(R.candidate_source_corrections,[]));
 ck("14-substantive-findings",R.findings_count===14&&R.findings.length===14&&R.findings.every(x=>x.detail.length>100));
 ck("current-binding-and-final",R.author_binding===C.binding&&R.author_final===C.author_final);
 ck("no-Lean-or-kernel-claim",R.lean_compiler_invoked===false&&R.lean_parse_verified===false&&R.kernel_verified===false&&R.observed_axioms===null);
 ck("original196-undecided",R.original196_status==="UNDECIDED"&&R.p196_resolved===false);
 ck("existing-batch-unmodified",R.fixed_current_batch_changed===false);
 ck("prior-role-disclosure",R.independence.general_six_source_author==="/root/v1_minimal_review"&&R.independence.prior_general_six_role.includes("consultation")&&R.independence.prior_b749_role.includes("compatibility"));
 ck("prior-credit-not-replayed",R.evidence.author_checks_replayed===0&&R.evidence.scalar_diagnostics_replayed===0&&R.independence.old_mathematical_credit_claimed===false);
 ck("corrected-observer-counts-retained",R.observer_corrections.some(x=>x.id==="profile-frame-scope"&&x.initial_checks_passed===301&&x.initial_checks_failed===7&&x.candidate_change===false));
 ck("whole-reference-counts",R.evidence.ordinary_reference_count===I.references.length&&R.evidence.ordinary_reference_bytes===I.references.reduce((n,r)=>n+r.bytes,0));
 for(const[k,v]of Object.entries(R.action_counts))ck("no-action-"+k,v===0);
 ck("strict-adapter-consumed",F("strict_source_adapter").includes('STANDARD = "p196-independent-source-api-review-v1"')&&F("strict_source_adapter").includes('type(reviewed["explicit_imported_types"]) is int'));
 ck("no-host-MJS-overclaim",R.reproduction.host_mjs_execution_claimed===false);
 return{schema:"p196-native117-general-eight-report-contract-checks-v1",source_commit:C.source_core,checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,rows};
};
