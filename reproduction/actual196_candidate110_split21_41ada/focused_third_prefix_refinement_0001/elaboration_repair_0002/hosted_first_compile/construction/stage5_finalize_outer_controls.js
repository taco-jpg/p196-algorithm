function finalizeFocused385OuterControls(s,d,H,e) {
 const f=s.files,C=s.config,J=v=>JSON.stringify(v,null,2)+'\n';
 const add=(path,raw)=>{f[path]={raw,pin:H.pinText(raw),existing:false};};
 const json=(path,v)=>add(path,J(v));
 const ref=path=>({path,...f[path].pin});
 if(d['HANDOFF.json']) f['history/accepted_Prefix_repair1_operations/HANDOFF.json']={pin:d['HANDOFF.json'].pin,existing:true};
 for(const [path,raw] of Object.entries(e.sources)) add(path,raw);
 json('validation/current_metadata_checks.json',e.checks);
 json('history/current_construction_incidents.json',e.incidents);
 json('metadata/current_construction_config.json',C);
 json('construction/construction_receipts.json',e.receipts);
 json('construction/input_inventory.json',{
  schema:'p196.focused385.repair1.constructor_inputs.v1',
  accepted_donor:C.reviewed_donor,
  durable_preparation_checkpoints:e.checkpoints,
  donor_inputs:Object.entries(d).map(([path,r])=>({
   input_key:path,package_alias:'history/accepted_Prefix_repair1_operations/'+path,identity:r.pin,
   origin_commit:path==='HANDOFF.json'?'75ce481358f0010f1fe01d586ed84d6766a6ffa8':C.donor_commit
  })),
  source_directory:{commit:C.source_commit,tree:C.source_tree,prefix:C.source_prefix,
   count:C.parent_source_files,inventory:ref('history/parent_source_inventory.json')},
  source_inputs:Object.keys(f).filter(path=>path.startsWith('prepared_source/')).map(ref),
  source_API_roles:{authority_count:1,aliases_one_record:true,
   independent_current_source_API:ref('compile_source/independent_source_API_review.json'),
   Root_source_API:ref('reference/current_Root_source_API_review.json')},
  additional_FULL_dependency:{commit:C.Prefix_dependency.Root_FULL.commit,
   record:ref('reference/PersistentPrefix_FULL_acceptance.json'),
   source:ref('reference/PersistentPrefix_source.lean'),object:ref('reference/PersistentPrefix_object.olean')},
  current_accepted_source_inventory:ref('reference/accepted_source_inventory.json'),
  construction_sequence:[
   'stage1_build_data.js','stage2_derive_programs.js','stage3_bind_plan_and_coordinator.js',
   'stage4_assemble_support.js','correct_scope_metadata_0001.js',
   'correct_authority_flag_0002.js','stage5_finalize_outer_controls.js'
  ],
  metadata_only_construction:true,subject_evaluation_calls:0,old_validator_replays:0
 });
 const excluded=new Set(['source_manifest.json','review_request.json','owned_decoder/review_request.json']);
 const rows=Object.entries(f).filter(([path])=>!excluded.has(path)).sort(([a],[b])=>a.localeCompare(b))
  .map(([path,r])=>({path,mode:'100644',...r.pin}));
 const manifest={
  schema:'p196-hosted-adaptive-third-prefix-register-0001-source-manifest-v1',
  status:'INERT_REPAIRED_SOURCE_PENDING_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW',
  package:C.package,module:C.module,source:C.source,source_commit:C.source_commit,source_tree:C.source_tree,
  source_API:C.source_API,Root_source_API:C.Root_source_API,
  source_API_unique_authority_count:1,source_API_roles_alias_one_record:true,
  accepted_dependencies:C.accepted_dependencies,target_closure:C.target_closure,pending_FULL_dependencies:0,
  counts:{restoration_paths:C.restoration_paths,payload_locators:C.distinct_payloads,
   compile_protections:C.compile_protections,official_protections:C.official_protections,
   checkout_payloads:C.checkout.count,checkout_bytes:C.checkout.bytes,
   checkout_maximum_payload_bytes:C.checkout.maximum,endpoint_count:C.endpoints.length,
   diagnostic_roles:37,dispatch_fields:s.named_bindings.length,parent_source_files:C.parent_source_files},
  source_directory:{commit:C.source_commit,prefix:C.source_prefix,file_count:C.parent_source_files,
   inventory:ref('history/parent_source_inventory.json')},
  resource_contract:C.limits,files:rows,file_count:rows.length,self_and_two_outer_requests_excluded:true,
  donor:C.reviewed_donor,
  retained_custody:{
   complete_accepted_donor_package:'history/accepted_Prefix_repair1_operations/',
   preparation_checkpoints:e.checkpoints,
   current_source_API_bindings_adopted:21,current_source_API_semantic_observations_adopted:2,
   historical_source_comparisons_adopted:632,historical_source_semantic_observations_adopted:18,
   additional_Prefix_FULL:C.Prefix_dependency.Root_FULL,
   additional_Prefix_FULL_peer_checks_adopted:1127,additional_Prefix_FULL_Root_bindings_adopted:42,
   current_metadata_checks:ref('validation/current_metadata_checks.json'),
   current_metadata_passed:e.checks.passed,current_metadata_failed:e.checks.failed,
   current_construction_incidents:ref('history/current_construction_incidents.json'),
   two_resolved_current_metadata_findings:['F385-M01','F385-M02'],
   unavailable_unpublished_pre_reset_results_not_reconstructed:true,old_checks_replayed:0
  },
  mathematical_scope:'Generic persistent-register projection, acceptance equivalence, prefix view, listed alias separation, and conditional original196 invariant lifting. No concrete successful DFA witness or Nat-candidate correspondence is asserted.',
  source_only:true,execution_authorized:false,target_compiled:false,full_kernel_acceptance:false,
  compiler_calls:0,kernel_calls:0,decoder_calls:0,original_calls:0,ref_calls:0,
  actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,P196:'UNRESOLVED'
 };
 json('source_manifest.json',manifest);
 const fields={...s.outer_operations_fields,source_manifest_sha256:f['source_manifest.json'].pin.sha256};
 const req={
  schema:'p196-adaptive-third-prefix-register-0001-repair1-hosted-source-review-request-v1',
  status:'INERT_SOURCE_ONLY_AWAITING_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW',
  package:C.package,module:C.module,namespace:C.namespace,
  source:{commit:C.source_commit,tree:C.source_tree,prefix:C.source_prefix,...C.source},
  source_API:C.source_API,Root_source_API:C.Root_source_API,
  source_API_authority_note:'Both declared source/API roles alias the same genuine independent Root review. There is one review authority; no second review is claimed.',
  additional_FULL_dependency:C.Prefix_dependency,
  reviewed_template:C.reviewed_donor,source_manifest:ref('source_manifest.json'),plan:ref('plan.json'),
  coordinator:ref('run_first_compile.py'),requirements:ref('requirements.json'),
  dependency_guard:ref('require_actual_dependencies.py'),official_wrapper:ref('official/run_same_object.py'),
  official_helper:ref('official/replay_owned_module.py'),
  decoder:ref('owned_decoder/decode_owned_original.js'),decoder_contract:ref('owned_decoder/binding_contract.json'),
  exact_derivation:ref('metadata/program_source_derivations.json'),
  current_metadata_comparisons:ref('validation/current_metadata_checks.json'),
  current_metadata_checker:ref('validation/verify_current_metadata.js'),
  required_status:C.operations_status,required_compile_status:C.compile_status,required_decoder_status:C.decoder_status,
  required_review_fields_count:Object.keys(fields).length,required_review_fields:fields,
  required_reviewed_commit_rule:'Bind the exact final immutable operations commit and its current owned tree. Activation and actual receipt fields remain unbound.',
  required_typed_values:{integers:'Exact integers, not booleans.',booleans:'Exact JSON booleans.',
   nulls:'Future actual source/run/job/object/receipt values remain null.'},
  source_only:true,execution_authorized:false,
  review_scope:[
   'Inspect the current ten exact program derivatives and current metadata bindings; preserve accepted unchanged helpers and the donor protocol.',
   'Check changed source size, directory inventory, sparse checkout, bootstrap aliases, branch/workflow, executable scalar and dispatch guards against the current supplied fixtures.',
   'The exact 11988-byte repaired target is unchanged. The single genuine independent Root source/API authority fills the two declared roles through exact aliases.',
   'Fourteen accepted source/object pairs give a fifteen-module closure. The added Prefix source7545/object344744 pair is supported by actual Root FULL70c1a8a2, not a pending or synthetic acceptance.',
   'One new target compile at120 seconds, one same-object kernel check at120 seconds and one fresh five-endpoint imported audit at60 seconds. Eight GiB, one thread, stack262144, fatal warnings.',
   'Thirty-eight restored paths and37 distinct payloads;39 compile protections and61 official protections. Twenty-two checkout blobs total1603259 bytes with maximum800836. Source directory inventory20, both bootstrap helper aliases present.',
   'Review the37-role producer/decoder current identity and bounded intake protocol without evaluation. Preserve every old closed run and do not infer target acceptance from source review.'
  ],
  excluded:[
   'No subject/compiler/kernel/runtime/producer/decoder/fixture/physical/solver execution.',
   'No original/archive acquisition, branch/ref mutation or activation.',
   'No accepted source/API validator, donor checker, old proof, physical table or candidate-search replay.'
  ],
  current_author_comparisons:{passed:e.checks.passed,failed:e.checks.failed,checker_invocations:1,
   source_program_evaluations:0,old_checks_replayed:0},
  retained_comparisons:{single_current_source_API_bindings:21,single_current_source_API_semantic_observations:2,
   historical_source_comparisons:632,historical_source_semantic_observations:18,
   accepted_donor_operations:C.donor_Root_adoption,additional_Prefix_FULL_peer:1127,
   additional_Prefix_FULL_Root:42,replayed:0},
  correction_history:{findings:['F385-M01','F385-M02'],resolved:true,
   exact_old_bodies_preserved:true,mathematical_source_changes:0,decoder_algorithm_changes:0},
  current_target_prior_attempts:0,actual_focused_target_failure_claimed:false,
  actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,
  actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null,
  activation_owner:'Root',P196:'UNRESOLVED'
 };
 json('review_request.json',req);
 const df={...s.outer_decoder_fields,source_manifest_sha256:f['source_manifest.json'].pin.sha256};
 const dr={
  schema:'p196-adaptive-third-prefix-register-0001-repair1-decoder-source-review-request-v1',
  status:'INERT_CURRENT_DECODER_SOURCE_PENDING_INDEPENDENT_REVIEW',package:C.package,module:C.module,
  required_status:C.decoder_status,required_review_fields_count:Object.keys(df).length,required_review_fields:df,
  source_manifest:ref('source_manifest.json'),plan:ref('plan.json'),
  decoder:ref('owned_decoder/decode_owned_original.js'),producer:ref('print_retained_diagnostics.py'),
  contract:ref('owned_decoder/binding_contract.json'),stdout_contract:ref('stdout_export_contract.json'),
  intake_contract:ref('original_intake_contract.json'),role_projection:ref('owned_decoder/role_projection.json'),
  exact_derivation:ref('derivations/owned_decoder__decode_owned_original.js.json'),
  producer_derivation:ref('derivations/print_retained_diagnostics.py.json'),
  current_data_checks:ref('validation/current_metadata_checks.json'),accepted_parent:C.reviewed_donor,
  source_only:true,execution_authorized:false,decoder_evaluation_authorized:false,
  actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_original_log:null,actual_decoder_binding:null,
  review_scope:[
   'Review current literal name/path/protocol derivatives and all current bindings.',
   'Thirty-seven fixed roles;4MiB/file,16MiB total,64MiB original,3072-byte chunks.',
   'The five accepted byte helpers and566-byte whole-UTF8 preparse gate are unchanged. No decoder, producer or fixture invocation is authorized.',
   'Root must bind the whole saved original identity and two independent bounded metadata headers before its one decoder invocation.',
   'Historical closed originals and donor validations remain closed. Current source/API authority is one exact Root review; added Prefix dependency has genuine FULL acceptance.'
  ],
  old_checks_replayed:0,P196:'UNRESOLVED'
 };
 json('owned_decoder/review_request.json',dr);
 s.files=f;s.manifest=manifest;s.request=req;s.decoder_request=dr;
 s.outer_operations_fields=fields;s.outer_decoder_fields=df;
 return s;
}
