function finalizePersistentPrefixRepair1OuterControls(s,d,H,e) {
 const f=s.files,C=s.config,P=s.plan,J=v=>JSON.stringify(v,null,2)+'\n';
 const add=(path,raw)=>{f[path]={raw,pin:H.pinText(raw),existing:false};};
 const json=(path,v)=>add(path,J(v));
 const ref=path=>({path,...f[path].pin});
 for(const [path,raw]of Object.entries(e.sources))add(path,raw);
 json('validation/current_metadata_checks.json',e.checks);
 json('history/current_construction_incidents.json',e.incidents);
 json('metadata/current_construction_config.json',C);
 json('construction/input_inventory.json',{
  schema:'p196.persistent_prefix.repair1.constructor_inputs.v1',accepted_donor:C.reviewed_donor,checkpoint:e.checkpoint,
  donor_inputs:Object.entries(d).map(([path,r])=>({input_key:path,package_alias:'donor_inputs/'+path,identity:r.pin})),
  source_inputs:Object.keys(f).filter(path=>path.startsWith('prepared_source/')).map(ref),
  source_API:ref('compile_source/independent_source_API_review.json'),Root_source_API:ref('reference/current_Root_source_API_review.json'),
  current_input_inventory:ref('reference/accepted_source_inventory.json'),
  construction_sequence:['stage1_build_data.js','stage2_derive_programs.js','stage3_bind_plan_and_coordinator.js','stage4_assemble_support.js','stage5_finalize_outer_controls.js'],
  metadata_only_construction:true,subject_evaluation_calls:0,old_validator_replays:0
 });
 const excluded=new Set(['source_manifest.json','review_request.json','owned_decoder/review_request.json']);
 const rows=Object.entries(f).filter(([path])=>!excluded.has(path)).sort(([a],[b])=>a.localeCompare(b)).map(([path,r])=>({path,mode:'100644',...r.pin}));
 const manifest={
  schema:'p196-hosted-persistent-prefix-register-0001-source-manifest-v1',
  status:'INERT_ELABORATION_REPAIR1_SOURCE_PENDING_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW',
  package:C.package,module:C.module,source:C.source,source_commit:C.source_commit,
  source_API:C.source_API,Root_source_API:C.Root_source_API,accepted_dependencies:13,target_closure:14,
  counts:{restoration_paths:35,payload_locators:35,compile_protections:36,official_protections:58,
   checkout_payloads:C.checkout.count,checkout_bytes:C.checkout.bytes,checkout_maximum_payload_bytes:C.checkout.maximum,
   endpoint_count:5,diagnostic_roles:37,dispatch_fields:27,parent_source_files:8},
  source_directory:{commit:C.source_commit,prefix:C.source_prefix,file_count:8,inventory:ref('history/parent_source_inventory.json')},
  resource_contract:C.limits,files:rows,file_count:rows.length,self_and_two_outer_requests_excluded:true,
  donor:C.reviewed_donor,
  retained_custody:{complete_accepted_donor_package:'history/accepted_original_Prefix_operations/',checkpoint:e.checkpoint,
   source_API_obligations_adopted:92,Root_API_bindings_adopted:43,closed_prior_attempt:C.old_actual,closed_prior_counters:C.original_and_decoder_closed,
   current_metadata_checks:ref('validation/current_metadata_checks.json'),current_metadata_passed:e.checks.passed,current_metadata_failed:e.checks.failed,
   current_construction_incidents:ref('history/current_construction_incidents.json'),old_checks_replayed:0},
  source_only:true,execution_authorized:false,target_compiled:false,compiler_calls:0,kernel_calls:0,decoder_calls:0,original_calls:0,ref_calls:0
 };
 json('source_manifest.json',manifest);
 const oldReq=JSON.parse(d['review_request.json'].raw),fields={};
 for(const [key,val]of Object.entries(oldReq.required_review_fields))fields[key]=Object.prototype.hasOwnProperty.call(P,key)?P[key]:val;
 Object.assign(fields,{
  status:C.operations_status,compile_status:C.compile_status,decoder_status:C.decoder_status,
  module:C.module,namespace:C.namespace,endpoint_count:5,endpoints:C.qualified_endpoints,
  source_sha256:C.source.sha256,source_git_blob:C.source.git_blob,source_bytes:C.source.bytes,
  source_api_review_commit:C.peer_commit,Root_source_API_commit:C.Root_commit,
  checkout_payload_count:C.checkout.count,checkout_payload_tree:C.checkout.tree,
  checkout_payload_bytes:C.checkout.bytes,checkout_maximum_payload_bytes:C.checkout.maximum,
  decoder_function_name:C.decoder_function,compiler_timeout_seconds:120,
  plan_sha256:f['plan.json'].pin.sha256,coordinator_sha256:f['run_first_compile.py'].pin.sha256,
  source_manifest_sha256:f['source_manifest.json'].pin.sha256,source_API_target_selector:'$',
  parent_source_prefix:C.source_prefix,parent_source_files:8,both_bootstrap_aliases_present:true,source_directory_sparse_checkout_complete:true
 });
 for(const row of s.named_bindings)fields[row.field]=f[row.path].pin.sha256;
 const req={
  schema:'p196-persistent-prefix-register-0001-elaboration-repair1-hosted-source-review-request-v1',
  status:'INERT_SOURCE_ONLY_AWAITING_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW',
  package:C.package,module:C.module,namespace:C.namespace,
  source:{commit:C.source_commit,prefix:C.source_prefix,...C.source},source_API:C.source_API,Root_source_API:C.Root_source_API,
  reviewed_template:C.reviewed_donor,source_manifest:ref('source_manifest.json'),plan:ref('plan.json'),coordinator:ref('run_first_compile.py'),
  requirements:ref('requirements.json'),dependency_guard:ref('require_actual_dependencies.py'),official_wrapper:ref('official/run_same_object.py'),
  official_helper:ref('official/replay_owned_module.py'),decoder:ref('owned_decoder/decode_owned_original.js'),decoder_contract:ref('owned_decoder/binding_contract.json'),
  exact_derivation:ref('metadata/program_source_derivations.json'),current_metadata_comparisons:ref('validation/current_metadata_checks.json'),
  current_metadata_checker:ref('validation/verify_current_metadata.js'),
  required_status:C.operations_status,required_compile_status:C.compile_status,required_decoder_status:C.decoder_status,
  required_review_fields_count:Object.keys(fields).length,required_review_fields:fields,
  required_reviewed_commit_rule:'Bind the exact final immutable repaired operations commit; activation and actual receipt fields remain unbound.',
  required_typed_values:{integers:'Exact integers, not booleans.',booleans:'Exact JSON booleans.',nulls:'Future actual source/run/job/object/receipts remain null.'},
  source_only:true,execution_authorized:false,
  review_scope:[
   'Inspect the current ten exact program derivatives and direct independent/Root repair source-API schemas; preserve the accepted unchanged helper and donor controls.',
   'Check every changed executable scalar, source-size, parent-directory, branch/workflow, dispatch and current checkout guard against the supplied current data.',
   'Only the accepted 7545-byte two-site repair is the target. All 23 declaration headers, ten definitions, direct Core import and five ordered endpoints are retained. No old mathematical validator or finite proof is rerun.',
   'One current target compilation at 120 seconds, one same-object kernel replay at 120 seconds, and one fresh five-endpoint audit at 60 seconds; 8 GiB, one thread, stack262144 and fatal warnings.',
   'Thirteen accepted source/object pairs, fourteen-module closure, 35 restored paths/locators, 36 compile/58 official protections, 20 checkout blobs. Current canonical source directory has eight exact files and both helper aliases.',
   'Review current 37-role producer/decoder identity and bounded original-intake protocol without evaluating either. The previous failed original and decoder stay permanently closed.'
  ],
  excluded:['No subject/compiler/kernel/runtime/producer/decoder/fixture/physical/constructor/solver execution.','No original/archive acquisition, branch/ref mutation or activation.','No accepted source/API, donor checker, old proof or trajectory replay.'],
  current_author_comparisons:{passed:e.checks.passed,failed:e.checks.failed,checker_invocations:1,source_program_evaluations:0,old_checks_replayed:0},
  retained_comparisons:{current_source_API:92,Root_current_source_API:43,accepted_donor_operations:C.donor_Root_adoption,replayed:0},
  closed_prior_attempt:{actual:C.old_actual,counters:C.original_and_decoder_closed,failure_record:ref('reference/closed_original_failure.json'),error_generated_sorryAx_rejected:true},
  actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null,
  activation_owner:'Root',P196:'UNRESOLVED'
 };
 json('review_request.json',req);
 const df={...JSON.parse(d['owned_decoder/review_request.json'].raw).required_review_fields};
 Object.assign(df,{
  status:C.decoder_status,module:C.module,source_sha256:C.source.sha256,source_bytes:C.source.bytes,endpoint_count:5,
  decoder_function:C.decoder_function,decoder_function_name:C.decoder_function,
  decoder_sha256:f['owned_decoder/decode_owned_original.js'].pin.sha256,decoder_git_blob:f['owned_decoder/decode_owned_original.js'].pin.git_blob,decoder_bytes:f['owned_decoder/decode_owned_original.js'].pin.bytes,
  producer_sha256:f['print_retained_diagnostics.py'].pin.sha256,producer_git_blob:f['print_retained_diagnostics.py'].pin.git_blob,producer_bytes:f['print_retained_diagnostics.py'].pin.bytes,
  contract_sha256:f['owned_decoder/binding_contract.json'].pin.sha256,contract_bytes:f['owned_decoder/binding_contract.json'].pin.bytes,
  stdout_export_contract_sha256:f['stdout_export_contract.json'].pin.sha256,original_intake_contract_sha256:f['original_intake_contract.json'].pin.sha256,
  plan_sha256:f['plan.json'].pin.sha256,source_manifest_sha256:f['source_manifest.json'].pin.sha256,
  accepted_donor_operations_commit:C.donor_commit,role_projection_sha256:f['owned_decoder/role_projection.json'].pin.sha256,
  branch:C.branch,workflow_path:C.workflow_path
 });
 const dr={
  schema:'p196-persistent-prefix-register-0001-elaboration-repair1-decoder-source-review-request-v1',
  status:'INERT_CURRENT_DECODER_SOURCE_PENDING_INDEPENDENT_REVIEW',package:C.package,module:C.module,
  required_status:C.decoder_status,required_review_fields_count:Object.keys(df).length,required_review_fields:df,
  source_manifest:ref('source_manifest.json'),plan:ref('plan.json'),decoder:ref('owned_decoder/decode_owned_original.js'),producer:ref('print_retained_diagnostics.py'),
  contract:ref('owned_decoder/binding_contract.json'),stdout_contract:ref('stdout_export_contract.json'),intake_contract:ref('original_intake_contract.json'),
  role_projection:ref('owned_decoder/role_projection.json'),exact_derivation:ref('derivations/owned_decoder__decode_owned_original.js.json'),
  producer_derivation:ref('derivations/print_retained_diagnostics.py.json'),current_data_checks:ref('validation/current_metadata_checks.json'),
  accepted_parent:C.reviewed_donor,closed_prior_attempt:{actual:C.old_actual,counters:C.original_and_decoder_closed,reopen_authorized:false},
  source_only:true,execution_authorized:false,decoder_evaluation_authorized:false,
  actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_original_log:null,actual_decoder_binding:null,
  review_scope:['Review only current literal name/path/protocol derivatives and all current bindings.','The 37 fixed roles and 4MiB/file,16MiB total,64MiB original,3072-byte chunk bounds remain exact.','Accepted byte helpers and whole-UTF8 preparse gate are retained; no decoder, producer or fixture evaluation.','Root must bind whole saved original identity and independent two bounded headers before its sole decoder invocation.'],
  old_checks_replayed:0,P196:'UNRESOLVED'
 };
 json('owned_decoder/review_request.json',dr);
 s.files=f;s.manifest=manifest;s.request=req;s.decoder_request=dr;return s;
}