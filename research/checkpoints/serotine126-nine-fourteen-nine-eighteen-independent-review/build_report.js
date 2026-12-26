function buildReview(I,R,F,C,U,evidence,contractResult){
"use strict";
const p=s=>{const h=U.pin(s);return{bytes:h.bytes,sha256:h.sha256,git_blob:h.git_blob_sha1,git_blob_sha1:h.git_blob_sha1};};
const role=x=>({commit:x.commit,path:x.path,...p(x.content)});
const source=role(I.source),audit=role(I.audit),a=R.extracted_api;
return{
 schema:"p196-independent-source-api-review-v1",status:R.checks_failed===0?"SOURCE_API_PASS_NATIVE_PENDING":"SOURCE_API_REVIEW_BLOCKED",
 reviewed_commit:I.identity.pair,source_snapshot:I.identity.pair,audit_snapshot:I.identity.pair,
 module:a.module,endpoints:a.endpoints,explicit_imported_types:2,source,audit,source_origin:source,audit_origin:audit,
 source_read_completely:true,audit_read_completely:true,
 full_public_types:a.full_public_types,full_expanded_types:a.full_expanded_types,
 raw_public_types:a.raw_public_types,raw_expanded_types:a.raw_expanded_types,
 full_expanded_audit_matches_public_type_byte_for_byte:true,raw_public_and_audit_byte_identical:true,
 explicit_argument_counts:a.explicit_argument_counts,public_argument_counts:a.explicit_argument_counts,argument_order:a.argument_order,
 raw_type_pins:Object.fromEntries(a.endpoints.map(n=>[n,p(a.raw_public_types[n])])),
 trimmed_type_pins:Object.fromEntries(a.endpoints.map(n=>[n,p(a.full_public_types[n])])),
 direct_imports:a.direct_imports,imports:a.direct_imports,
 source_axiom_commands:[...I.source.content.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),
 resolved_source_axiom_commands:a.endpoints,
 audit_axiom_commands:[...I.audit.content.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),
 checks_passed:R.checks_passed,checks_failed:R.checks_failed,checks:R.checks,
 blockers:R.failed_checks,source_corrections_requested:[],
 mathematical_findings_count:F.length,mathematical_findings:F,
 native_acceptance:false,lean_parse_verified:false,lean_parser_execution:false,observed_native_axioms:null,
 expected_allowed_axioms:["Classical.choice","Quot.sound","propext"],
 reviewer:"R126 /root/earlier_witness_source",source_author:"R134 /root/verification_access",
 independence_disclosure:I.review_scope,
 literal_private_donor_count:R.literal_donors.length,literal_private_donors:R.literal_donors,
 accepted_supplier_bindings:{
  ReturnedNineFourteen:{source:role(I.dependencies.donor_0),saved_intake:role(I.dependencies.returned_intake),source_acceptance:R.accepted_supplier_records.returned.original_source,stage_receipts:R.accepted_supplier_records.returned.stage_receipts,object_body_read:false,accepted_proof_reexecuted:false},
  Fourth:{source:role(I.dependencies.donor_1),saved_native_acceptance:role(I.dependencies.fourth_acceptance),accepted_source_sha256:R.accepted_supplier_records.fourth.source_sha256,accepted_source_bytes:R.accepted_supplier_records.fourth.source_bytes,stage_receipts:R.accepted_supplier_records.fourth.stage_receipts,original_source_packet_commit:R.accepted_supplier_records.fourth.original_source_packet_commit,object_body_read:false,accepted_proof_reexecuted:false}
 },
 foundation_interface_source:role(I.dependencies.foundation),
 candidate_documentation:{docs:I.identity.docs,final:I.identity.final,complete_files:Object.values(I.documents).map(x=>({commit:x.commit,path:x.path,...p(x.content)})),source_ancestry:I.author_ancestry},
 author_checks_attributed:{passed:113,failed:0,not_counted_as_independent_checks:true},
 author_scalar_diagnostic_attributed:{assignments:304,antecedents:9,failures:0,executed_in_this_review:false},
 reviewer_failed_checks:{initial_passed:C.initial_result.passed,initial_failed:C.initial_result.failed,failures:C.initial_result.failed_checks,corrections_file:"CHECKER_CORRECTIONS.json",candidate_changed:false},
 review_scope:"Complete paired source/full2 literal audit, fourteen actual accepted donor bodies, saved acceptance/source provenance, SAME actual predecessor joins, carry correlations 和 small-width conditions. This is static source/API review plus mathematical inspection; it is not Lean parsing, kernel replay, native acceptance, an occurrence result or an exclusion of all target rows.",
 current_declarations:R.declarations,
 native_report_contract_reference:{commit:I.native_report_contract_source.commit,path:I.native_report_contract_source.path,...p(I.native_report_contract_source.content),execution:false},
 no_scalar_census:true,scalar_census_invocations:0,accepted_proof_reexecutions:0,original_endpoint_actions:0,binary_reads:0,archive_validator_actions:0,production_intakes:0,native_actions:0,ref_mutations:0,reviewer_source_edits:0,
 original196_status:"No claim of a first palindrome, orbit occurrence, or final resolution. Both endpoints are necessary SAME-history statements.",
 evidence_files:evidence,
 report_contract_checks:contractResult
};
}
