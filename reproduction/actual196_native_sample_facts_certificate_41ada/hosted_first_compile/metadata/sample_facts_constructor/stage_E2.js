function(S,F,H,make,ownSource) {
 const {clone,need,json,put,alias}=make(S,F,H),C=S.constants,N=S.counts;
 const clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),old=p=>JSON.parse(F.bodies[F.mapping[p].git_blob]);
 need(S.completed_stages.at(-1)==="E1_CURRENT_SOURCE_CONSUMER_EVIDENCE","All current consumer evidence required");
 S.constructor_data_invocations++;
 S.construction_source_pins.push(put("metadata/sample_facts_constructor/stage_E2.js",ownSource));
 const unresolved=S.checks.filter(x=>!x.pass&&!S.resolved_failures.some(r=>r.failed_id===x.id));
 need(unresolved.length===0,"No unresolved new author comparisons");
 const oldPreparation=JSON.parse(S.bodies[S.preparation_gate_pin.git_blob]),oldReviewSchema=JSON.parse(S.bodies[S.source_review_schema_pin.git_blob]);
 const actualFULL={commit:S.fulls[0].commit,path:S.fulls[0].path,...clean(S.fulls[0])};
 const directModule=S.modules.find(row=>row.module===S.pending_module.module);
 const preparation={...oldPreparation,
  schema:"p196-sample-facts-current-direct-FULL-preparation-gate-v1",
  status:"SOURCE_PACKET_FROZEN_PENDING_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW",
  genuine_FULL_imports:39,pending_FULL_imports:[],actual_direct_FULL:actualFULL,
  actual_direct_object:{bytes:directModule.object_bytes,sha256:directModule.object_sha256,git_blob:directModule.object_git_blob},
  dispatch_finalized:true,preparation_complete:true,
  historical_pending_gate:clean(S.preparation_gate_pin),original_source_freeze_kept_exact:true};
 S.preparation_gate_pin=json("metadata/sample_facts_preparation_gate.json",preparation);
 const reviewSchema={...oldReviewSchema,actual_direct_FULL:actualFULL,source_freeze_history_preserved:true,
  operations_genuine_actual_SampleUnit_FULL_bound:true,current_operations_imports:39,current_operations_pending_FULL:0};
 delete reviewSchema.operations_must_separately_bind_future_actual_SampleUnit_FULL;
 S.source_review_schema_pin=json("metadata/sample_facts_source_API_consumer_schema.json",reviewSchema);
 S.checks_pin=json("metadata/sample_facts_author_comparisons.json",{schema:"p196-sample-facts-new-source-metadata-comparisons-v1",records:S.checks,new_passes:S.checks.filter(x=>x.pass).length,retained_failures:S.checks.filter(x=>!x.pass).length,resolved_failures:S.resolved_failures,unresolved_failures:0,old_source_or_proof_comparisons_replayed:0,subject_calls:0});
 S.construction_pin=json("metadata/sample_facts_v8_construction_contract.json",{
  schema:"p196-sample-facts-v8-pure-source-construction-v1",status:"COMPLETED_PURE_DATA_SOURCE_CONSTRUCTION_NO_SUBJECT_EXECUTION",
  constructor_language:"JavaScript V8",constructor_data_invocations:S.constructor_data_invocations,constructor_sources:S.construction_source_pins,
  byte_identity_helper:S.mapping["metadata/sample_facts_constructor/byte_identity_helper.js"],
  donor:{commit:F.commit,tree:F.tree,prefix:F.prefix,paths:650,source_manifest:F.mapping["source_manifest.json"]},
  source_commit:C.source_commit,source:S.source_pin,source_API:S.api_pin,Root_source_API_alias:S.Root_API_pin,independent_Root_source_review_count:1,
  direct_FULLs:S.fulls.map(p=>({module:p.module,commit:p.commit,path:p.path,...clean(p)})),
  current_counts:N,current_path_coverage:S.coverage_pin,current_consumer_fields:S.consumer_fields_pin,
  forward_inverse_derivations:S.derivations_pin,metadata_incidents:S.incidents_pin,current_comparisons:S.checks_pin,
  preserved_snapshot_path:S.snapshot_destination,all_original_650_bodies_preserved:true,all_38_inherited_pairs_unchanged:true,
  newly_accepted_SampleUnit_pair:true,new_Lean_bytes_authored:0,all_subject_calls:0,old_validator_replays:0,
  all_actual_target_bindings_null:true,activation_owner:"Root",execution_authorized:false,P196:"UNRESOLVED"});
 for(const path of ["source_manifest.json","review_request.json","owned_decoder/review_request.json"])alias("history/accepted_sample_unit_operations/"+path,F.mapping[path]);
 const excluded=["owned_decoder/review_request.json","review_request.json","source_manifest.json"];
 const files=Object.values(S.mapping).filter(p=>!excluded.includes(p.path)).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const manifest={schema:"p196-hosted-native-sample-facts-certificate-source-manifest-v1",source_only:true,execution_authorized:false,
  module:C.module,source:clean(S.source_pin),source_api:{commit:C.source_API_commit,...clean(S.api_pin)},
  source_API_Root_review:{commit:C.Root_API_commit,...clean(S.Root_API_pin),same_single_independent_record:true},
  accepted_dependencies:39,target_closure:40,original_paths_preserved:117,original_payloads_preserved:115,
  current_restored_paths:N.protected_paths,current_payloads:N.distinct_payloads,checkout_payloads:N.checkout_payloads,checkout_payload_tree:S.index.git_tree,
  prospective_compile_protections:N.compile_protections,prospective_official_protections:N.official_protections,files,
  control_files_excluded_to_avoid_self_hash_cycle:excluded,all_subject_calls:0,all_actual_bindings_unbound:true,
  historical_donor_paths:{commit:F.commit,source_manifest:F.mapping["source_manifest.json"],paths:650,all_raw_file_bodies_preserved:true},
  source_derivations:S.derivations_pin,current_counts:S.counts_pin,consumer_path_coverage:S.coverage_pin,
  current_consumer_fields:S.consumer_fields_pin,current_author_checks:S.checks_pin,construction_contract:S.construction_pin,
  retained_constructor_incidents:S.incidents_pin,current_snapshot_and_parent_copy_disjoint:true};
 S.manifest=manifest;S.manifest_pin=json("source_manifest.json",manifest);S.review_fields.source_manifest_sha256=S.manifest_pin.sha256;
 const review={schema:"p196-native-sample-facts-hosted-first-compile-and-official-review-request-v1",
  status:"AWAITING_INDEPENDENT_SOURCE_ONLY_OPERATIONS_AND_DECODER_REVIEW",parent_commit:C.publication_parent_commit,parent_tree:C.publication_parent_tree,
  package:C.prefix,module:C.module,source:clean(S.source_pin),source_commit:C.source_commit,
  source_api:{commit:C.source_API_commit,...clean(S.api_pin)},Root_source_API_alias:{commit:C.Root_API_commit,...clean(S.Root_API_pin),same_single_record:true},
  accepted_direct_FULLs:S.fulls.map(p=>({module:p.module,commit:p.commit,path:p.path,...clean(p)})),
  required_review_status:S.plan.required_review_status,required_compile_status:S.plan.required_compile_status,required_decoder_status:S.plan.required_decoder_status,
  required_review_fields:S.review_fields,required_review_field_count:Object.keys(S.review_fields).length,
  required_dynamic_fields:{reviewed_commit:"Exact current immutable operations publication commit",reviewed_tree:"Exact current immutable operations root tree"},
  historical_donor_review_claims:{donor_commit:F.commit,donor_manifest:F.mapping["source_manifest.json"],all_donor_files_retained:true,old_checks_replayed:0,
   source_author_124_and_Root_22_with_10_semantic_obligations_adopted_without_replay:true},
  source_manifest:S.manifest_pin,plan:S.plan_pin,source_derivations:S.derivations_pin,current_consumer_path_coverage:S.coverage_pin,
  current_consumer_fields:S.consumer_fields_pin,author_current_checks:S.checks_pin,
  new_metadata_validation_summary:{new_passes:S.checks.filter(x=>x.pass).length,retained_metadata_selector_failures:S.checks.filter(x=>!x.pass).length,
   resolved_metadata_selector_failures:S.resolved_failures.length,unresolved_failures:0,all_38_inherited_pairs_unchanged:true,
   genuine_added_SampleUnit_FULL:true,all_117_paths_and_115_locators_preserved:true,all_85_prior_checkout_entries_preserved:true,
   source_program_derivations:S.derivations.length},
  review_scope:[
   "Review the exact new operations source derivatives and current data; preserve accepted donor evidence without replay.",
   "Verify two current endpoints, the exact 49-file parent source inventory, and the distinct reviewed_input snapshot.",
   "Verify all 27 coordinator dispatch digests and 80 current peer fields, including the single independent Root source review and actual SampleUnit FULL.",
   "Verify every current package, descriptor and compile path, including explicit null self-manifest references.",
   "Verify unchanged decoder byte helpers, whole UTF8 gate, ordered 37-role map and bounds without evaluating a decoder or fixture.",
   "The target strict compile, same-object kernel check and fresh two-endpoint audit remain future Root-owned calls."
  ],forbidden_in_this_review:old("review_request.json").forbidden_in_this_review,
  retained_constructor_exceptions:S.incidents_pin,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,
  actual_compile_receipt:null,actual_object:null,actual_kernel_receipt:null,actual_axiom_receipt:null,
  full_kernel_acceptance:false,activation_owner:"Root",P196:"UNRESOLVED"};
 S.review=review;S.request_pin=json("review_request.json",review);
 const previousDecoderRequest=old("owned_decoder/review_request.json"),fields=clone(previousDecoderRequest.required_review_fields);
 Object.assign(fields,{status:S.plan.required_decoder_status,module:C.module,decoder_function:S.decoder_contract.function_name,
  decoder_sha256:S.decoder_pin.sha256,decoder_git_blob:S.decoder_pin.git_blob,decoder_bytes:S.decoder_pin.bytes,
  producer_sha256:S.producer_pin.sha256,producer_git_blob:S.producer_pin.git_blob,producer_bytes:S.producer_pin.bytes,
  contract_sha256:S.decoder_contract_pin.sha256,contract_git_blob:S.decoder_contract_pin.git_blob,contract_bytes:S.decoder_contract_pin.bytes,
  protocol:S.decoder_contract.protocol,source_manifest_sha256:S.manifest_pin.sha256,plan_sha256:S.plan_pin.sha256});
 const decoderRequest={schema:"p196-native-sample-facts-owned-compile-official-decoder-review-request-v1",
  status:"AWAITING_INDEPENDENT_SOURCE_ONLY_DECODER_REVIEW",package:C.prefix,source_manifest:S.manifest_pin,
  required_review_fields:fields,required_review_field_count:Object.keys(fields).length,
  reviewed_commit_rule:"Use the exact current immutable operations source commit; no decoder or fixture invocation is authorized.",
  parent:{commit:F.commit,decoder:S.decoder_contract.parent_decoder},
  new_derivation:S.mapping[S.derivations.find(x=>x.path==="owned_decoder/decode_owned_original.js").derivation],
  current_operations_binding:"Current SampleFacts module, protocol and owned paths are explicit source substitutions. The five byte helpers, complete UTF8 gate, 37-role structure and limits remain unchanged. Current operations commit, plan, manifest and independent decoder source acceptance are required.",
  actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,actual_workspace:null,actual_original_log:null,proof_acceptance:false};
 S.decoder_request_pin=json("owned_decoder/review_request.json",decoderRequest);
 S.preparation_complete=true;S.completed_stages.push("E2_FROZEN_SOURCE_PACKET_PENDING_PUBLICATION");return S;
}