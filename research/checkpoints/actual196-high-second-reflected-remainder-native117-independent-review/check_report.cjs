"use strict";
module.exports=function checkReport(R,I,S,H){
 const rows=[],ck=(id,p)=>rows.push({id,pass:!!p}),C=I.config,F=id=>I.references.find(r=>r.id===id).text,API=JSON.parse(F("api")),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),E=S.endpoints;
 ck("standard-schema",R.schema==="p196-independent-source-api-review-v1");ck("source-only-status",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.native_acceptance===false);
 ck("actual-current-source",R.reviewed_commit===C.source_core&&S.source_commit===C.source_core);ck("exact-module-endpoints",R.module===C.module&&eq(R.endpoints,E));
 ck("fresh-check-count",R.checks_passed===236&&S.checks_passed===236&&S.rows.length===236&&S.rows.every(x=>x.pass));ck("zero-failures-blockers",R.checks_failed===0&&S.checks_failed===0&&eq(R.blockers,[]));
 ck("distinct-current-review",R.reviewer_agent==="/root/native117_retry"&&R.source_author_agent==="/root"&&R.independence.current_repair_authorship===false);
 for(const role of ["source","audit"]){const expected=role==="source"?C.source_core:C.audit_core;for(const alias of [role+"_origin",role+"_origin_commit",role+"_snapshot"])ck("strict-"+alias,typeof R[alias]==="string"&&R[alias]===expected);
 ck(role+"-entry-commit",R[role].commit===expected);ck(role+"-actual-path",R[role].path===API[role].path);const p=H(F(role==="source"?"source":"original_audit"));for(const k of ["bytes","sha256","git_blob"])ck(role+"-pin-"+k,R[role][k]===p[k]&&R[role][k]===API[role][k]);}
 ck("original-audit-copy-qualified",R.audit_copy.commit===C.source_core&&R.audit.commit===C.audit_core&&R.audit_copy.git_blob===R.audit.git_blob);
 ck("complete-expanded-type-equality",R.full_expanded_audit_matches_public_type_byte_for_byte===true);ck("standard-map-representation",R.type_representation==="standard-endpoint-maps-trimmed");
 for(const f of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"]){ck(f+"-exact-keys",R[f]&&!Array.isArray(R[f])&&eq(Object.keys(R[f]).sort(),E.slice().sort()));for(const n of E)ck(f+"-"+n,R[f][n]===S[f][n]);}
 for(const k of ["explicit_imported_types","full_type_count","full_endpoint_count"])ck(k+"-numeric5",typeof R[k]==="number"&&Number.isInteger(R[k])&&R[k]===5);
 for(const n of E){ck("callers-"+n,eq(R.argument_order[n],S.argument_order[n])&&R.explicit_argument_counts[n]===S.explicit_argument_counts[n]);ck("raw-pin-"+n,eq(R.raw_type_pins[n],H(S.raw_public_types[n])));ck("full-pin-"+n,eq(R.full_type_pins[n],H(S.full_public_types[n])));}
 ck("whole-current-source-audit",R.whole_current_source_read===true&&R.whole_original_audit_read===true&&R.whole_current_source_compared===true);
 ck("no-reviewer-source-mutation",R.source_modified===false&&R.audit_modified===false&&eq(R.candidate_source_corrections,[]));
 ck("one249-byte-private-frame",R.scope.source_frame_count===1&&R.scope.source_byte_delta===249&&R.scope.unchanged_headers===40&&R.scope.unchanged_other_declarations===39&&R.scope.unchanged_public_proofs===5);
 ck("nine-substantive-findings",R.findings.length===9&&R.findings_count===9&&R.findings.every(x=>x.detail.length>100));
 ck("prior-authorship-disclosed",R.independence.prior_b749_compatibility_authorship===true&&R.independence.current_repair_author==="/root");
 ck("no-old-suite-replay",R.review_basis.prior_source_suite_reexecuted===false&&R.diagnostic_attribution.reviewer_reruns===0&&R.independence.old_suite_replays===0);
 ck("no-native-or-kernel-claim",R.lean_compiler_invoked===false&&R.lean_parse_verified===false&&R.kernel_verified===false&&R.observed_axioms===null);
 ck("original196-undecided",R.original196_status==="UNDECIDED"&&R.p196_resolved===false);
 ck("complete-reference-counts",R.evidence.ordinary_reference_count===I.references.length&&R.evidence.ordinary_reference_bytes===I.references.reduce((n,r)=>n+r.bytes,0));
 ck("actual-current-author-binding",R.author_binding===C.binding&&R.author_final===C.author_final&&R.publication_parent===C.author_final);
 ck("clean-reviewer-observers",R.evidence.current_observer_failures===0&&R.observer_corrections.length===0);
 ck("author-correction-separate",R.author_observer_corrections_attributed.length===1&&R.evidence.author_checks_attributed===165&&R.evidence.author_checks_replayed===0);
 for(const[k,v]of Object.entries(R.action_counts))ck("no-action-"+k,v===0);
 ck("host-mjs-qualified",R.reproduction.host_mjs_execution_claimed===false);
 return{schema:"p196-native117-measured-high-second-report-contract-checks-v1",source_commit:C.source_core,checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,rows};
};
