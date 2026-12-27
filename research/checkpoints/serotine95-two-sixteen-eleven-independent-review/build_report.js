function makeTwoSixteenElevenReport(i,checks,findings,context,evidence,contract){
 const cfg=i.config,record=r=>({commit:r.commit,path:r.path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob,git_blob_sha1:r.git_blob});
 return{
  schema:"p196-independent-source-api-review-v1",status:"SOURCE_API_PASS_NATIVE_PENDING",
  reviewed_commit:cfg.pair,reviewed_author_documents:cfg.docs,reviewed_author_final:cfg.author_final,
  module:cfg.module,endpoints:[cfg.endpoint],source:record(i.source),audit:record(i.audit),
  explicit_imported_types:1,full_public_types:checks.full_public_types,full_expanded_types:checks.full_expanded_types,
  raw_public_types:checks.raw_public_types,raw_expanded_types:checks.raw_expanded_types,
  full_expanded_audit_matches_public_type_byte_for_byte:true,raw_public_and_audit_byte_identical:true,
  argument_order:checks.argument_order,explicit_argument_counts:checks.explicit_argument_counts,
  direct_imports:["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"],
  source_read_completely:true,audit_read_completely:true,
  checks:checks.checks,checks_passed:checks.checks_passed,checks_failed:checks.checks_failed,
  blockers:[],source_corrections_requested:[],native_acceptance:false,lean_parse_verified:false,
  expected_allowed_axioms:["propext","Classical.choice","Quot.sound"],observed_native_axioms:null,
  reviewer:"Incoming /root/incoming_repair_gate",source_author:"R126 /root/earlier_witness_source",
  independence_disclosure:context.independence_disclosure,
  review_scope:{standalone_only:true,full_public_endpoints:1,explicit_callers:9,raw_type_bytes:209,trimmed_type_bytes:203,
   public_claim:"Positive-time actual canonical [2,16,11] at width at least five is impossible.",
   historical_joint_pair_approved:false,separate_eleven_selector_approved:false,
   no_global_original196_exclusion:true},
  source_new_scalar_proofs:0,reviewer_new_scalar_diagnostics:0,
  accepted_private_donors:i.reuse.literal_donors.map(d=>({name:d.name,origin_commit:d.origin_commit,origin_path:d.origin_path,origin_pin:d.origin_pin,declaration_pin:d.body_pin,accepted_receipt_pin:d.accepted_receipt_pin})),
  public_global_application:{fqn:i.global.claim.module+"."+i.global.claim.endpoint,
   complete_raw_type:i.global.claim.raw_type,caller_arguments:["k-1","r","L","hcanonR","hp0"],
   positive_time_premise:false,positive_second_premise:"0 < columnSum r L 1",
   used_conjunct:"(hglobal.2.2.2 hpositive).1",
   source:record(i.global.source),saved_intake:record(i.global.acceptance)},
  findings:findings.findings,mathematical_findings_count:findings.findings_count,
  author_checks_attributed:{historical_joint:128,current_split:67,executed_again_by_reviewer:false,added_to_current_review_count:false},
  complete_input_file_reads:35,input_manifest:evidence.input_manifest,evidence_files:evidence.files,
  reviewer_correction_history_file:"REVIEWER_CORRECTION_HISTORY.json",
  accepted_proof_reruns:0,original_endpoint_requests:0,binary_reads:0,native_actions:0,intake_invocations:0,ref_mutations:0,
  report_contract_checks:contract,original196_status:"UNDECIDED"
 };
}

