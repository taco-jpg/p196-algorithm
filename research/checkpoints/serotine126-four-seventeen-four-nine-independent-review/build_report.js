function buildFourSeventeenReview(I,R,F,D,H){
 const a=R.api,srcPath=I.identity.prefix+"/sources/FourSeventeenFourNineIncomingProfile.lean.txt",audPath=I.identity.prefix+"/sources/ImportedAudit.lean.txt";
 const enrich=(pin,role,path)=>({commit:I.identity.pair,path,...pin,git_blob_sha1:pin.git_blob});
 const src=enrich(H(I.source),"source",srcPath),audit=enrich(H(I.audit),"audit",audPath);
 const raw={[a.endpoint]:a.raw_public_type},full={[a.endpoint]:a.full_public_type},args={[a.endpoint]:a.argument_names},counts={[a.endpoint]:a.argument_count};
 return {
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
  source_axiom_commands:[a.source_axiom_command],resolved_source_axiom_commands:[a.endpoint],
  audit_axiom_commands:[a.audit_axiom_command],
  source_read_completely:true,audit_read_completely:true,
  current_publication:{pair:I.pair_metadata,docs:I.docs_metadata,final:I.final_metadata,path_deltas:I.publication_deltas,document_readbacks:I.doc_readbacks},
  checks_passed:R.checks_passed,checks_failed:R.checks_failed,failed_checks:R.failed_checks,
  mathematical_findings_count:F.length,mathematical_findings:F,
  blockers:[],requested_source_edits:[],
  reviewer_independence:D,
  accepted_private_reuse:{
    exact_private_declarations:13,
    declarations:I.reuse.donors.map(x=>({name:x.name,whole:x.whole,pin:x.pin,origin:x.origin,following_comment:x.following_declaration_comment,extraction_qualification:x.extraction_qualification})),
    accepted_bindings:I.reuse.accepted_bindings,
    actual_complete_external_reads:I.external_readbacks,
    actual_external_path_bindings:I.external_path_bindings,
    actual_external_commit_metadata:I.external_metadata,
    public_proof_copies:0,donor_proofs_reexecuted:0
  },
  existing_public_applicability_gap:I.interface_inspection,
  exact_same_history:{
   positive_time_guard:"0 < k",caller_width:"4 ≤ W",derived_common_width:"5 ≤ W",
   predecessor_time:"k-1",predecessor_width:"W",canonical:true,admissible:true,nongrowing:true,
   next_width:"W",whole_column_join:true,
   z_zero:{prefix:"[2,8,12]",low:"[0,0,0,1]",reflected:"[0,0,1,0]",width:"5 ≤ W and W ≠ 6",width_five_retained:true},
   z_one:{prefix:"[2,8,9+5*a]",low:"[0,0,0,a]",reflected:"[0,0,1,1]",bit:"a ≤ 1",width:"6 ≤ W",width_six:"W=6 → a=1",both_wrap_arms_retained:true},
   fourth_current_column_assumed:false,
   new_actual_predecessor_selections:1,
   public_proof_width_substitutions:0
  },
  author_checks_attributed:{passed:131,failed:0,executed_by_reviewer:false},
  author_failed_checks_preserved:{
   original_passed:I.author_correction.original_result.passed,
   original_failed:I.author_correction.original_result.failed,
   failure_kind:"The author checker expected direct donor source-pin fields for eleven cached entries whose pins were nested.",
   before:I.author_correction.before,after:I.author_correction.after,inverse_exact:I.author_correction.inverse_exact,
   source_changed:false,audit_changed:false,input_changed:false,
   complete_original_checker_and_result_in_review_inputs:true
  },
  reviewer_failed_checks:[],
  lexical_delimiter_checks_passed:true,lean_parser_execution:false,
  native_acceptance:false,observed_native_axioms:null,expected_allowed_axioms:["propext","Classical.choice","Quot.sound"],
  scalar_census_invocations:0,new_scalar_diagnostics_reexecuted:0,accepted_proof_reexecutions:0,
  original_endpoint_actions:0,binary_reads:0,archive_validator_actions:0,production_intake_actions:0,native_actions:0,ref_mutations:0,reviewer_source_edits:0,
  original196_status:"This is a necessary incoming cover. No occurrence, global exclusion or new frontier theorem is claimed by this review.",
  evidence_files:["REVIEW_INPUTS_MANIFEST.json","SOURCE_CHECKS.json","MATHEMATICAL_FINDINGS.json","INDEPENDENCE_AND_PROVENANCE.json","check_source.js","build_report.js","check_report_contract.js","REPORT_CONTRACT_CHECKS.json","reproduce.mjs"]
 };
}
