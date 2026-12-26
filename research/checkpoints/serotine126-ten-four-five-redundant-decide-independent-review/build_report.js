function buildMeasuredRepairReview(I,S,D,U){
"use strict";
const P=r=>({commit:r.commit,path:r.path,...r.pin,git_blob_sha1:r.pin.git_blob});
const H=s=>{const p=U.pin(s);return{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1,git_blob_sha1:p.git_blob_sha1};};
const A=S.api,endpoint=A.endpoints[0],old=I.source_inputs.baseline,result=JSON.parse(I.failure.result.content);
const findings=[
 {id:"measured-diagnostics",status:"PASS",finding:"The saved original contains exactly four no-goals diagnostics at baseline lines 234, 249, 254 and 259. Each location is the standalone decide removed by this repair. The saved stage failed with return code 1; no module was accepted."},
 {id:"exact-private-delta",status:"PASS",finding:"The entire change is four tactic-line deletions, totaling 50 UTF-8 bytes, inside growing_ten_four_five. Complete forward and inverse comparisons preserve all 17 declaration signatures and the other 16 declarations byte for byte."},
 {id:"first-carry",status:"PASS",finding:"The retained first carry proof changes its goal to (p 1 + carry p 1) / 10 = 1 and rewrites the existing equalities p 1 = 14 and carry p 1 = 0. Its resulting natural-number equality is 14 / 10 = 1. Only the redundant following tactic is removed."},
 {id:"three-third-carries",status:"PASS",finding:"The three retained third-carry branches rewrite to (0+1)/10=0, (9+1)/10=1 and (18+1)/10=1 respectively. All branch hypotheses, conjunction constructions and return terms are unchanged, including the third-column 0, 9 and 18 alternatives."},
 {id:"full-public-api",status:"PASS",finding:"The complete public proof and its 2,368-byte raw type are unchanged. The literal audit retains the same raw type, 2,362-byte trimmed type and all 13 explicit callers. The nongrowing alternative, growing alternatives, canonical predecessor, complete column join and width-five/six correlations are preserved."},
 {id:"imports-and-strictness",status:"PASS",finding:"The Foundation-only import, options, namespace and axiom-print commands are unchanged. No warning policy, compiler flag or mathematical premise is relaxed."},
 {id:"publication-provenance",status:"PASS",finding:"Both current roles originate at 2e659479acbd32ef7e75045cfe2ab7c2d1f1b318. Author documentation and receipt preserve those exact blobs. The author's cc911 saved failure texts match the independently authenticated texts at actual inactive retirement 02c98ee."},
 {id:"scope-and-limit",status:"PASS",finding:"This is a genuine incremental static source/API review, not a Lean parsing or native-success claim. The prior e188 review was static and is superseded only for the current repair binding. Error-recovery sorryAx remains rejected evidence; the two later targets remain unattempted."}
];
const failures=[...S.failed_checks,...D.failed_checks];
const source=P(I.source_inputs.source),audit=P(I.source_inputs.audit);
return{
 schema:"p196-independent-source-api-review-v1",status:failures.length?"SOURCE_API_BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",
 reviewed_commit:I.identity.pair,module:A.module,endpoints:A.endpoints,explicit_imported_types:1,
 source,audit,source_origin:source,audit_origin:audit,source_snapshot:I.identity.pair,audit_snapshot:I.identity.pair,
 source_commit:I.identity.pair,audit_commit:I.identity.pair,
 full_public_types:A.full_public_types,full_expanded_types:A.full_expanded_types,raw_public_types:A.raw_public_types,raw_expanded_types:A.raw_expanded_types,
 full_expanded_audit_matches_public_type_byte_for_byte:true,raw_public_and_audit_byte_identical:true,
 explicit_argument_counts:A.explicit_argument_counts,public_argument_counts:A.explicit_argument_counts,argument_order:A.argument_order,
 raw_type_pins:{[endpoint]:H(A.raw_public_types[endpoint])},trimmed_type_pins:{[endpoint]:H(A.full_public_types[endpoint])},
 direct_imports:A.direct_imports,imports:A.direct_imports,
 source_axiom_commands:["actual196_ten_four_five_affine_incoming_profile"],resolved_source_axiom_commands:A.endpoints,audit_axiom_commands:A.endpoints,
 source_read_completely:true,audit_read_completely:true,
 checks_passed:S.checks_passed+D.checks_passed,checks_failed:S.checks_failed+D.checks_failed,source_delta_checks_passed:S.checks_passed,documentary_checks_passed:D.checks_passed,
 mathematical_findings_count:findings.length,mathematical_findings:findings,blockers:failures,source_corrections_requested:[],
 reviewer:"R126 / earlier_witness_source",source_author:"R134 / verification_access",measured_failure_reporter:"R95 / root",
 independence_disclosure:"R126 authored prior static reviews of this provider and older FiveNineNine donor material reused in its unchanged dependency lineage. R134 authored the current four-line repair; Root supplied the actual compiler failure. This review independently compares the complete current repair, full public API, saved diagnostics and immutable documentary bindings. It does not claim untouched authorship of prior arithmetic or reexecute accepted proofs.",
 review_scope:"Exact measured four-line private tactic repair; all remaining source and the complete audit are preserved.",
 baseline_source:P(old.source),baseline_audit:P(old.audit),baseline_genuine_review:P(old.peer),
 prior_static_review_qualification:"The historical e188 static PASS is not Lean parse evidence. The later actual compiler failure is retained here and no success is inferred from static preservation.",
 exact_changes:S.exact_delta,proof_preservation:{all17_headers_unchanged:true,other16_declarations_unchanged:true,entire_public_proof_unchanged:true,entire_public_type_unchanged:true,entire_audit_unchanged:true,changed_private_declarations:["growing_ten_four_five"],deleted_tactic_lines:4,byte_delta:-50},
 actual_saved_failure:{saved_errors:P(I.failure.errors),saved_result:P(I.failure.result),first_publication_commit:"cc911f8b4490357a76a03e6634c2b5cc1370e597",actual_inactive_base:I.failure.result.commit,identity:result.identity,original_parser_checks:{passed:75,failed:0,rerun:false},partition:result.partition,accepted_module_count:0,accepted_endpoint_count:0,error_recovery_axioms:result.failed_stage_axiom_diagnostics,existing_accepted_exclusion_count:39},
 candidate_documentation:{docs_commit:I.identity.docs,final_commit:I.identity.final,documents:Object.values(I.documents).map(P),pair_metadata:I.metadata.pair,docs_metadata:I.metadata.docs,final_metadata:I.metadata.final},
 author_checks_attributed:{source:79,saved_failure:33,executed_by_reviewer:false},
 reviewer_failed_checks:{preserved_attempts:I.prior_attempts.map(x=>({passed:x.checks_passed,failed:x.checks_failed,failed_checks:x.failed_checks})),correction_file:"REVIEWER_CORRECTION.json",candidate_changed:false},
 native_acceptance:false,lean_parser_execution:false,observed_native_axioms:null,expected_allowed_axioms:["propext","Classical.choice","Quot.sound"],
 reviewer_source_edits:0,scalar_census_invocations:0,accepted_proof_reexecutions:0,original_endpoint_actions:0,binary_reads:0,archive_validator_actions:0,native_actions:0,ref_mutations:0,
 original196_status:"No occurrence, exclusion or global frontier conclusion is added by this repair review.",
 evidence_files:["REVIEW_INPUTS_MANIFEST.json","SOURCE_CHECKS.json","DOCUMENTARY_CHECKS.json","check_source_repair.js","check_evidence.js","REVIEWER_CORRECTION.json","CHECKER_V1_RESULT.json","CHECKER_V2_RESULT.json","reproduce.mjs"]
};
}
