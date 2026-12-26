function checkCurrentRepairReport(I,R,S,D,U){
"use strict";const c=[],C=(id,b)=>c.push({id,status:b?"PASS":"FAIL"}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=s=>U.pin(s);
C("standard schema",R.schema==="p196-independent-source-api-review-v1");
C("static native-pending status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
C("actual paired origin",R.reviewed_commit===I.identity.pair&&R.source_commit===I.identity.pair&&R.audit_commit===I.identity.pair);
C("full1 module and endpoint",R.module===S.api.module&&eq(R.endpoints,S.api.endpoints)&&R.explicit_imported_types===1);
C("fresh review counts",R.checks_passed===S.checks_passed+D.checks_passed&&R.checks_failed===0);
C("no blockers or requested edits",R.blockers.length===0&&R.source_corrections_requested.length===0);
for(const role of ["source","audit"]){const actual=I.source_inputs[role],q=p(actual.content);
 C(role+" complete pin",R[role].bytes===q.bytes&&R[role].sha256===q.sha256&&R[role].git_blob===q.git_blob_sha1&&R[role].git_blob_sha1===q.git_blob_sha1);
 C(role+" origin and path",R[role].commit===I.identity.pair&&R[role].path===actual.path&&eq(R[role+"_origin"],R[role])&&R[role+"_snapshot"]===I.identity.pair);
 C(role+" complete read",R[role+"_read_completely"]===true);
}
for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])C("exact API "+k,eq(R[k],S.api[k]));
C("literal type equality flags",R.full_expanded_audit_matches_public_type_byte_for_byte===true&&R.raw_public_and_audit_byte_identical===true);
C("raw2368 trim2362 callers13",p(R.raw_public_types[R.endpoints[0]]).bytes===2368&&p(R.full_public_types[R.endpoints[0]]).bytes===2362&&R.argument_order[R.endpoints[0]].length===13);
C("complete import aliases",eq(R.imports,S.api.direct_imports)&&eq(R.direct_imports,S.api.direct_imports));
C("resolved axiom commands",eq(R.resolved_source_axiom_commands,R.endpoints)&&eq(R.audit_axiom_commands,R.endpoints));
C("minus50 exact private delta",R.exact_changes.byte_delta===-50&&R.proof_preservation.deleted_tactic_lines===4&&R.proof_preservation.entire_public_proof_unchanged&&R.proof_preservation.entire_audit_unchanged);
C("actual failure provenance",R.actual_saved_failure.identity.run_id===52015548580&&R.actual_saved_failure.identity.job_id===160827629058&&R.actual_saved_failure.actual_inactive_base==="02c98ee1433b3b14993dd53c6ea7f1fab827209b");
C("truthful failed partition",R.actual_saved_failure.accepted_module_count===0&&R.actual_saved_failure.partition.failed.length===1&&R.actual_saved_failure.partition.unattempted.length===2);
C("sorryAx never accepted",R.actual_saved_failure.error_recovery_axioms[0].accepted===false&&R.actual_saved_failure.error_recovery_axioms[0].contains_unapproved_axioms===true);
C("prior static review disclosed",R.independence_disclosure.includes("prior static reviews")&&R.prior_static_review_qualification.includes("not Lean parse evidence"));
C("actual author packet",R.candidate_documentation.docs_commit===I.identity.docs&&R.candidate_documentation.final_commit===I.identity.final&&R.candidate_documentation.documents.length===19);
C("reviewer failures preserved",R.reviewer_failed_checks.preserved_attempts[0].failed===3&&R.reviewer_failed_checks.preserved_attempts[1].failed===1&&R.reviewer_failed_checks.candidate_changed===false);
C("native and parser pending",R.native_acceptance===false&&R.lean_parser_execution===false&&R.observed_native_axioms===null);
C("no delegated runtime operations",["reviewer_source_edits","scalar_census_invocations","accepted_proof_reexecutions","original_endpoint_actions","binary_reads","archive_validator_actions","native_actions","ref_mutations"].every(k=>R[k]===0));
C("eight findings retained",R.mathematical_findings_count===8&&R.mathematical_findings.length===8&&R.mathematical_findings.every(x=>x.status==="PASS"));
const bad=c.filter(x=>x.status==="FAIL");return{schema:"p196-current-source-review-contract-checks-v1",checks_passed:c.length-bad.length,checks_failed:bad.length,checks:c,failed_checks:bad};
}
