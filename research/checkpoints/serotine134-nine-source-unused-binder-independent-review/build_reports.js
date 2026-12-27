function buildBinderReview(input,result,H) {
 const prior=JSON.parse(input.prior_review.content),c=input.config,endpoint=prior.endpoints[0];
 const pin=r=>{const x=H(r.content);return{commit:r.origin.commit,path:r.origin.path,...x,git_blob_sha1:x.git_blob};};
 const findings=[
 {id:"D01",finding:"The complete current source equals the original with one ASCII underscore inserted before the private binder ha.",evidence:"Exact forward/inverse frame and plus-one-byte checks."},
 {id:"D02",finding:"The premise a ≤ 1 remains in the same position and type; only its private binder name changes.",evidence:"Complete private header equality after the specified rename."},
 {id:"D03",finding:"The complete private proof body, including both omega terms, is byte-identical.",evidence:"Exact comparison from := through the declaration boundary; no proof execution."},
 {id:"D04",finding:"The sole helper call is unchanged and positional, so no named argument changes.",evidence:"Whole call-text equality and named-argument check."},
 {id:"D05",finding:"Every other complete declaration, public type, seven callers, imports, options and axiom-print command is unchanged.",evidence:"Full declaration and public/importer comparisons."},
 {id:"D06",finding:"Audit authority remains the original immutable commit/path/pin. Repair-packet audit copies are documentary only.",evidence:"Literal original audit origin and byte/hash binding."},
 {id:"D07",finding:c.repair_basis==="measured unused binder failure"?"The original source has a measured unused-ha failure. The current revised source remains uncompiled.":"This module was unattempted. Its revision addresses a byte-identical copy of the measured failing declaration; no separate native failure is claimed.",evidence:c.repair_basis},
 {id:"D08",finding:"Prior genuine mathematical evidence is retained and attributed; its checks are not counted as current delta checks.",evidence:"Complete historical report, original source/audit and exact inverse."},
 {id:"D09",finding:"No linter disabling option, sorry/admit, new axiom, import, provider or runtime action is introduced.",evidence:"Exact source delta and current static checks."}
 ];
 return {
 schema:"p196-independent-source-api-review-v1",status:result.failed===0?"SOURCE_API_PASS_NATIVE_PENDING":"SOURCE_API_REVIEW_BLOCKED",
 review_scope:"Independent exact-delta source/API review of Root95's unused private-binder repair; inherited mathematics is not reexecuted.",
 reviewed_commit:input.current_source.origin.commit,reviewed_author_documents:c.author_documents,reviewed_author_final:c.author_final,
 standalone_source_pair_commit:null,module:c.module,endpoints:prior.endpoints,source:pin(input.current_source),audit:pin(input.audit),
 source_commit:input.current_source.origin.commit,audit_commit:input.audit.origin.commit,full_type_count:1,explicit_imported_types:1,
 raw_public_types:prior.raw_public_types,raw_expanded_types:prior.raw_expanded_types,full_public_types:prior.full_public_types,full_expanded_types:prior.full_expanded_types,
 raw_public_and_audit_byte_identical:true,full_expanded_audit_matches_public_type_byte_for_byte:true,
 argument_order:prior.argument_order,explicit_argument_counts:prior.explicit_argument_counts,
 public_type_bytes:{[endpoint]:{raw:H(prior.raw_public_types[endpoint]).bytes,trimmed:H(prior.raw_public_types[endpoint].trim()).bytes}},
 imports:prior.direct_imports,direct_imports:prior.direct_imports,source_read_completely:true,audit_read_completely:true,
 audit_importer_scope_checked:true,audit_required_namespaces:["DecimalDigits","FoldedDecimal","Lychrel196"],source_axiom_commands:[endpoint],audit_axiom_commands:[endpoint],
 reviewer:"R134 /root/verification_access",source_author:"Root95, current private binder revision",historical_source_author:c.historical_source_author,
 independence_disclosure:c.independence_disclosure,checks_passed:result.passed,checks_failed:result.failed,checks:result.checks,
 blockers:result.checks.filter(x=>!x.pass).map(x=>x.name),source_corrections_requested:[],current_findings_count:findings.length,findings,
 inherited_mathematical_review:{origin:input.prior_review.origin,pin:H(input.prior_review.content),historical_reviewer:prior.reviewer,historical_checks_passed:prior.checks_passed,historical_report_contract:prior.report_contract??prior.report_contract_checks,claimed_as_fresh_independent_mathematical_review:false,whole_original_review_in_inputs:true,qualification:"Earlier source/API approval is historical. Source1 now has a measured strict unused-variable failure; the three identical-copy modules were unattempted. Current approval concerns the precise revision and preserved interface, not successful Lean execution."},
 exact_delta:{helper:"growing_s_second",old_binder:"ha",new_binder:"_ha",hypothesis:"a ≤ 1",added_bytes:1,frame_before:c.frame_before,frame_after:c.frame_after,inverse_exact:true,proof_body_unchanged:true,other_whole_declarations_unchanged:c.declaration_count-1,source_declarations:c.declaration_count,scope_index:c.scope_index,repair_basis:c.repair_basis},
 actual_source_custody:{metadata:input.actual_repair_metadata,path_chain:input.actual_source_path_chain,leaf:input.actual_source_leaf},original_audit_authority:input.audit.origin,
 native_failure_binding:c.native_failure_binding,author_checks_attributed:c.author_checks_attributed,
 native_acceptance:false,lean_parse_verified:false,observed_native_axioms:null,expected_allowed_axioms:prior.expected_allowed_axioms,old_mathematics_reexecuted:false,
 operations:{lean_processes:0,native_processes:0,scalar_runs:0,accepted_proof_replays:0,original_endpoint_requests:0,original_logs_read:0,object_payload_reads:0,artifact_payload_requests:0,ref_mutations:0},original196_status:"UNDECIDED"
 };
}
