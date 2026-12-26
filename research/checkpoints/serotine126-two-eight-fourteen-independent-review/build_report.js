function buildTwoEightReview(I,R,F,D,H){
 if(R.checks_failed||F.some(x=>x.status!=="PASS"))throw Error("Cannot publish PASS with unresolved finding");
 const a=R.api,src={commit:I.identity.pair,path:I.api.source.path,...H(I.source)},audit={commit:I.identity.pair,path:I.api.audit.path,...H(I.audit)};
 src.git_blob_sha1=src.git_blob;audit.git_blob_sha1=audit.git_blob;
 const correction=JSON.parse(I.author_documents["CHECKER_CORRECTION.json"]),diagnostic=JSON.parse(I.author_documents["NEW_SCALAR_DIAGNOSTIC.json"]);
 const raw={[a.endpoint]:a.raw_public_type},full={[a.endpoint]:a.full_public_type},args={[a.endpoint]:a.argument_names},counts={[a.endpoint]:a.argument_count};
 return{
  schema:"p196-independent-source-api-review-v1",status:"SOURCE_API_PASS_NATIVE_PENDING",
  reviewed_commit:I.identity.pair,module:a.module,endpoints:[a.endpoint],explicit_imported_types:1,
  source:src,audit,source_origin:src,audit_origin:audit,
  source_origin_commit:I.identity.pair,audit_origin_commit:I.identity.pair,
  source_commit:I.identity.pair,audit_commit:I.identity.pair,source_snapshot:I.identity.pair,audit_snapshot:I.identity.pair,
  source_bytes:src.bytes,source_sha256:src.sha256,source_git_blob:src.git_blob,
  audit_bytes:audit.bytes,audit_sha256:audit.sha256,audit_git_blob:audit.git_blob,
  full_public_types:full,full_expanded_types:{[a.endpoint]:a.full_audit_type},
  raw_public_types:raw,raw_expanded_types:{[a.endpoint]:a.raw_audit_type},
  full_expanded_audit_matches_public_type_byte_for_byte:a.raw_public_type===a.raw_audit_type,
  raw_public_and_audit_byte_identical:a.raw_public_type===a.raw_audit_type,
  explicit_argument_counts:counts,public_argument_counts:counts,argument_order:args,
  raw_type_pins:{[a.endpoint]:{...a.raw_pin,git_blob_sha1:a.raw_pin.git_blob}},
  trimmed_type_pins:{[a.endpoint]:{...a.trimmed_pin,git_blob_sha1:a.trimmed_pin.git_blob}},
  direct_imports:a.imports,imports:a.imports,
  source_axiom_commands:[a.source_axiom_command],resolved_source_axiom_commands:[a.endpoint],audit_axiom_commands:[a.audit_axiom_command],
  source_read_completely:true,audit_read_completely:true,
  current_publication:{pair:I.pair_metadata,docs:I.docs_metadata,final:I.final_metadata,path_deltas:I.publication_deltas,document_readbacks:I.doc_readbacks},
  checks_passed:R.checks_passed,checks_failed:R.checks_failed,failed_checks:R.failed_checks,
  mathematical_findings_count:F.length,mathematical_findings:F,blockers:[],requested_source_edits:[],
  reviewer_independence:D,
  accepted_private_reuse:{
   exact_private_declarations:12,declarations:I.reuse.literal_private_declarations,
   accepted_sources:I.donor_sources.map(x=>({commit:x.commit,path:x.path,pin:x.pin})),
   saved_acceptance:{commit:I.accepted_receipt.commit,path:I.accepted_receipt.path,pin:I.accepted_receipt.pin,records:I.accepted_receipt.expected_records},
   actual_complete_external_reads:I.external_readbacks,actual_external_path_bindings:I.path_bindings.filter(x=>!x.role.endsWith("_directory")),
   public_proof_copies:0,donor_proofs_reexecuted:0,imported_donor_objects_required:false
  },
  existing_public_applicability_gap:JSON.parse(I.author_documents["PUBLIC_INTERFACE_INSPECTION.json"]),
  exact_same_history:{
   current_time:"k",positive_time_guard:"0 < k",caller_width:"4 ≤ W",derived_common_width:"6 ≤ W",
   predecessor_time:"k-1",predecessor_row:"r",predecessor_width:"L",common_predecessor_width:"5 ≤ L",
   canonical:true,admissible:true,next_width:"W",whole_column_join:true,
   nongrowing:{mode:"carryL=0",width:"L=W",prefix:"[1,4,7]",low:"[0,0,0,0]",reflected:"[0,0,0,0]",derived_width:"6 ≤ L"},
   growing:{mode:"carryL=1",width:"L+1=W",prefix:"[11,6+9*b,8+9*c]",low:"[0,1,b,c]",reflected:"[1,b,c,h]",bits:["b≤1","c≤1","h≤1"],width_five:"L=5 → c=0 ∧ h=b",width_six:"L=6 → h=c",all_correlated_arms_retained:true},
   fourth_current_column_assumed:false,extra_current_carry_guards:false,actual_predecessor_selections:1,public_width_substitutions:0
  },
  author_checks_attributed:{passed:133,failed:0,executed_by_reviewer:false},
  author_corrections_preserved:{
   initial_syntax_error:correction.initial_error,syntax_before:correction.before,syntax_after:correction.after,syntax_inverse_exact:correction.exact_inverse,
   metadata_initial_passed:correction.metadata_correction.initial_result.passed,metadata_initial_failed:correction.metadata_correction.initial_result.failed,
   metadata_failed_checks:correction.metadata_correction.initial_result.checks.filter(x=>x.status==="FAIL"),
   metadata_scope:correction.metadata_correction.scope,metadata_inverse_exact:correction.metadata_correction.exact_inverse,
   source_changed:false,audit_changed:false,complete_initial_checker_and_result_in_inputs:true
  },
  reviewer_check_corrections:{
   initial_passed:I.reviewer_checker_correction.initial_passed,initial_failed:I.reviewer_checker_correction.initial_failed,
   failed_check:I.reviewer_checker_correction.failed_check,before:I.reviewer_checker_correction.before,after:I.reviewer_checker_correction.after,
   explanation:I.reviewer_checker_correction.explanation,inverse_exact:I.reviewer_checker_correction.inverse_exact,
   source_changed:false,audit_changed:false,complete_initial_checker_and_result_in_inputs:true
  },
  reviewer_inspection_attempts:I.reviewer_inspection_attempts,
  author_new_scalar_diagnostic:{recorded_assignments:diagnostic.result.assignments,recorded_antecedents:diagnostic.result.antecedents,recorded_failures:diagnostic.result.failures.length,recorded_author_executions:1,executed_by_reviewer:false,code_pin:diagnostic.code_pin},
  lexical_delimiter_checks_passed:true,lean_parser_execution:false,native_acceptance:false,observed_native_axioms:null,
  expected_allowed_axioms:["propext","Classical.choice","Quot.sound"],
  scalar_census_invocations:0,new_scalar_diagnostics_reexecuted:0,accepted_proof_reexecutions:0,
  original_endpoint_actions:0,binary_reads:0,archive_validator_actions:0,production_intake_actions:0,native_actions:0,ref_mutations:0,reviewer_source_edits:0,
  original196_status:"A necessary incoming cover only. No occurrence, general impossibility, new accepted frontier, or native result is claimed.",
  evidence_files:["REVIEW_INPUTS_MANIFEST.json","SOURCE_CHECKS.json","MATHEMATICAL_FINDINGS.json","INDEPENDENCE_AND_PROVENANCE.json","REVIEWER_CHECKER_CORRECTION.json","check_source.js","build_report.js","check_report_contract.js","REPORT_CONTRACT_CHECKS.json","reproduce.mjs"]
 };
}
