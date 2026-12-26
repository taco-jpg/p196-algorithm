function checkReviewContract(I,R,Q,U){
"use strict";
const rows=[],C=(id,ok)=>rows.push({id,status:ok?"PASS":"FAIL"}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=s=>{const p=U.pin(s);return{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1};};
C("standard-schema",Q.schema==="p196-independent-source-api-review-v1");
C("standard-status",Q.status==="SOURCE_API_PASS_NATIVE_PENDING");
C("current-paired-origin",Q.reviewed_commit===I.identity.pair&&Q.source_snapshot===I.identity.pair&&Q.audit_snapshot===I.identity.pair);
C("module-and-endpoints",Q.module===R.extracted_api.module&&eq(Q.endpoints,R.extracted_api.endpoints));
C("full2",Q.explicit_imported_types===2&&Q.endpoints.length===2);
for(const role of ["source","audit"]){const got=Q[role],x=I[role],p=pin(x.content);
 C(role+"-origin",got.commit===x.commit&&got.path===x.path);
 C(role+"-bytes",got.bytes===p.bytes);
 C(role+"-sha256",got.sha256===p.sha256);
 C(role+"-git-aliases",got.git_blob===p.git_blob&&got.git_blob_sha1===p.git_blob);
 C(role+"-complete-read",Q[role+"_read_completely"]===true);
}
for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])
 C(map,eq(Q[map],R.extracted_api[map]));
C("literal-full-flag",Q.full_expanded_audit_matches_public_type_byte_for_byte===true);
C("literal-raw-flag",Q.raw_public_and_audit_byte_identical===true);
C("imports",eq(Q.imports,R.extracted_api.direct_imports)&&eq(Q.direct_imports,Q.imports));
C("two-raw-sizes",eq(Q.endpoints.map(n=>Q.raw_type_pins[n].bytes),[1493,868]));
C("two-trimmed-sizes",eq(Q.endpoints.map(n=>Q.trimmed_type_pins[n].bytes),[1487,862]));
C("nine-callers-each",Q.endpoints.every(n=>Q.explicit_argument_counts[n]===9));
C("source-print-resolution",eq(Q.resolved_source_axiom_commands,Q.endpoints));
C("audit-print-resolution",eq(Q.audit_axiom_commands,Q.endpoints));
C("current-check-result",Q.checks_passed===R.checks_passed&&Q.checks_failed===0&&R.checks_failed===0&&eq(Q.checks,R.checks));
C("zero-blockers",eq(Q.blockers,[])&&eq(Q.source_corrections_requested,[]));
C("fourteen-donors",Q.literal_private_donor_count===14&&Q.literal_private_donors.length===14);
C("eighteen-findings",Q.mathematical_findings_count===18&&Q.mathematical_findings.length===18);
C("candidate-unchanged",Q.reviewer_source_edits===0&&Q.reviewer_failed_checks.candidate_changed===false);
C("actual-failed-checks-preserved",Q.reviewer_failed_checks.initial_passed===254&&Q.reviewer_failed_checks.initial_failed===2&&Q.reviewer_failed_checks.failures.length===2);
C("native-pending",Q.native_acceptance===false&&Q.lean_parse_verified===false&&Q.lean_parser_execution===false&&Q.observed_native_axioms===null);
C("no-native-original-binary-ref",["native_actions","original_endpoint_actions","binary_reads","archive_validator_actions","production_intakes","ref_mutations"].every(k=>Q[k]===0));
C("no-proof-or-census-replay",Q.accepted_proof_reexecutions===0&&Q.scalar_census_invocations===0&&Q.no_scalar_census===true);
C("author-diagnostic-attributed-only",Q.author_scalar_diagnostic_attributed.executed_in_this_review===false);
C("authorship-disclosed",Q.source_author.includes("R134")&&Q.reviewer.includes("R126")&&Q.independence_disclosure.prior_participation.includes("R126"));
C("immutable-author-ancestry",I.author_ancestry.final.sha===I.identity.final&&I.author_ancestry.final.parents[0].sha===I.identity.docs&&I.author_ancestry.docs.parents[0].sha===I.identity.pair);
C("native-report-contract-text",Q.native_report_contract_reference.execution===false&&Q.native_report_contract_reference.sha256===pin(I.native_report_contract_source.content).sha256);
return{schema:"p196-independent-source-report-contract-checks-v1",status:rows.every(x=>x.status==="PASS")?"PASS":"FAIL",checks_passed:rows.filter(x=>x.status==="PASS").length,checks_failed:rows.filter(x=>x.status!=="PASS").length,checks:rows};
}
