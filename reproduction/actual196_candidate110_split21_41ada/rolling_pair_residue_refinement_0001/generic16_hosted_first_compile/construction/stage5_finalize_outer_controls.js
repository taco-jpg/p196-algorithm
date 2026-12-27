function finalizeRollingGeneric16OuterControls(state, donor, H, evidence) {
  const f=state.files,C=state.config,P=state.plan;
  const add=(path,raw)=>{f[path]={raw,pin:H.pinText(raw),existing:false};};
  const json=(path,obj)=>add(path,JSON.stringify(obj,null,2)+'\n');
  const ref=path=>({path,...f[path].pin});
  const rawOf=x=>typeof x==='string'?x:x.raw;
  json('history/current_metadata_incidents.json',evidence.incidents);
  for(const [path,raw] of Object.entries(evidence.sources)) add(path,raw);
  json('validation/current_data_checks.json',evidence.checks);
  json('metadata/current_construction_config.json',C);
  json('construction/input_inventory.json',{
    schema:'p196.rolling_pair_residue_memory.constructor_inputs.v1',
    accepted_donor:C.reviewed_donor,
    donor_inputs:Object.entries(donor).map(([path,x])=>({
      input_key:path,package_alias:'donor_inputs/'+path,
      identity:x.pin??H.pinText(rawOf(x))
    })),
    source_inputs:Object.keys(f).filter(x=>x.startsWith('prepared_source/')).map(ref),
    source_API:ref('compile_source/independent_source_API_review.json'),
    Root_source_API:ref('reference/current_Root_source_API_review.json'),
    metadata_only_construction:true,subject_evaluation_calls:0,
    construction_sequence:[
      'stage1_build_data.js','stage2_derive_programs.js',
      'stage3_bind_plan_and_coordinator.js','stage4_assemble_support.js',
      'stage5_finalize_outer_controls.js'
    ]
  });
  const excluded=new Set(['source_manifest.json','review_request.json','owned_decoder/review_request.json']);
  const rows=Object.entries(f).filter(([path])=>!excluded.has(path))
    .sort(([a],[b])=>a.localeCompare(b))
    .map(([path,x])=>({path,mode:'100644',...x.pin}));
  const manifest={
    schema:'p196-hosted-rolling-pair-residue-memory-0001-source-manifest-v1',
    status:'INERT_FIRST_COMPILE_AND_OFFICIAL_SOURCE_PENDING_INDEPENDENT_REVIEW',
    package:C.package,module:C.module,source:C.source,source_commit:C.source_commit,
    source_API:C.source_API,Root_source_API:C.Root_source_API,
    accepted_dependencies:13,target_closure:14,
    counts:{restoration_paths:35,payload_locators:35,compile_protections:36,
      official_protections:58,checkout_payloads:C.checkout.count,
      checkout_bytes:C.checkout.bytes,checkout_maximum_payload_bytes:C.checkout.maximum,
      endpoint_count:5,diagnostic_roles:37,dispatch_fields:27,parent_source_files:20},
    files:rows,file_count:rows.length,self_and_two_outer_requests_excluded:true,
    retained_history:{accepted_donor:C.reviewed_donor,
      complete_accepted_donor_package:'history/accepted_DepthThree_source/',
      data_checkpoint:evidence.checkpoint,
      source_API_checks_adopted:1507,Root_API_bindings_adopted:null,Root_API_consumer_record:C.Root_source_API.consumer_record,
      current_metadata_incidents:ref('history/current_metadata_incidents.json'),
      current_checks:ref('validation/current_data_checks.json'),current_checks_passed:641,
      old_accepted_checks_replayed:0},
    source_only:true,execution_authorized:false,target_compiled:false,
    compiler_calls:0,kernel_calls:0,decoder_calls:0,original_calls:0,ref_calls:0
  };
  json('source_manifest.json',manifest);
  const oldReq=JSON.parse(rawOf(donor['review_request.json']));
  const fields={};
  for(const [key,value] of Object.entries(oldReq.required_review_fields)) {
    fields[key]=Object.prototype.hasOwnProperty.call(P,key)?P[key]:value;
  }
  Object.assign(fields,{
    status:C.operations_status,compile_status:C.compile_status,decoder_status:C.decoder_status,
    module:C.module,namespace:C.namespace,endpoint_count:5,endpoints:C.qualified_endpoints,
    source_sha256:C.source.sha256,source_git_blob:C.source.git_blob,source_bytes:C.source.bytes,
    source_api_review_commit:C.peer_commit,Root_source_API_commit:C.Root_commit,
    planned_fresh_endpoint_count:5,target_axiom_print_commands:5,
    checkout_payload_count:C.checkout.count,checkout_payload_tree:C.checkout.tree,
    checkout_payload_bytes:C.checkout.bytes,checkout_maximum_payload_bytes:C.checkout.maximum,
    decoder_function_name:C.decoder_function,compiler_timeout_seconds:P.first_timeout_seconds,
    plan_sha256:f['plan.json'].pin.sha256,coordinator_sha256:f['run_first_compile.py'].pin.sha256,
    source_manifest_sha256:f['source_manifest.json'].pin.sha256
  });
  for(const row of state.named_bindings) fields[row.field]=f[row.path].pin.sha256;
  const req={
    schema:'p196-rolling-pair-residue-memory-0001-hosted-first-compile-source-review-request-v1',
    status:'INERT_SOURCE_ONLY_AWAITING_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW',
    package:C.package,module:C.module,namespace:C.namespace,
    source:{commit:C.source_commit,prefix:C.source_prefix,...C.source},
    source_API:C.source_API,Root_source_API:C.Root_source_API,
    accepted_parent:C.reviewed_donor,
    source_manifest:ref('source_manifest.json'),plan:ref('plan.json'),
    coordinator:ref('run_first_compile.py'),requirements:ref('requirements.json'),
    dependency_guard:ref('require_actual_dependencies.py'),
    official_wrapper:ref('official/run_same_object.py'),
    official_helper:ref('official/replay_owned_module.py'),
    decoder:ref('owned_decoder/decode_owned_original.js'),
    decoder_contract:ref('owned_decoder/binding_contract.json'),
    exact_derivation:ref('metadata/program_source_derivations.json'),
    current_metadata_comparisons:ref('validation/current_data_checks.json'),
    current_metadata_checker:ref('validation/verify_current_data.js'),
    required_status:C.operations_status,required_compile_status:C.compile_status,
    required_decoder_status:C.decoder_status,
    required_review_fields_count:99,required_review_fields:fields,
    required_reviewed_commit_rule:'Bind the exact final immutable operations commit; all future activation fields remain null.',
    required_typed_values:{
      integers:'Exact integers; booleans do not satisfy integer fields.',
      booleans:'Exact JSON booleans.',
      nulls:'Future actual source, run, job, object and receipts remain null.'
    },
    source_only:true,execution_authorized:false,
    review_scope:[
      'Review the current ten exact program derivatives and actual source/API receipt schemas. Generic official helper is byte-identical to the accepted donor.',
      'Check current executable scalar gates against the exact 13/14 import closure, 35 restoration paths, 36/58 protection maps and 20 checkout payloads.',
      'Preserve the exact 6528-byte generic structural source and five ordered endpoints. Arbitrary Nat labels and optional centers retain full-language/run-erasure correspondence; Closed, Safe and original seed acceptance remain explicit invariant-lifting hypotheses. The numeric-to-typed gap remains pending.',
      'One future target compilation, one same-object kernel replay and one fresh imported five-endpoint audit, each bounded at 60 seconds with 8 GiB, one thread, 262144 KiB stack and fatal warnings.',
      'Review the current 37-role producer and decoder bindings without evaluation. All original and execution scopes remain Root-owned.'
    ],
    excluded:[
      'No subject, runtime, compiler, kernel, producer, decoder, fixture, physical checker, constructor or solver invocation.',
      'No original or archive acquisition, branch/ref mutation or activation.',
      'No accepted source/API or donor validation replay; no P196 resolution claim.'
    ],
    author_current_data_checks:{passed:641,failed:0,checker_invocations:1,narrow_resolution_invocations:1,initial_passed:640,initial_failed:1,resolved_reviewer_selector_failures:1,
      subject_calls:0,old_checks_replayed:0},
    retained_comparisons:{source_API:1507,Root_source_API:null,Root_API_consumer_record:C.Root_source_API.consumer_record,old_checks_replayed:0,
      donor_operations:'Accepted corrected DepthThree reviews and actual FULL evidence, preserved verbatim.'},
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,
    actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null,
    activation_owner:'Root',P196:'UNRESOLVED'
  };
  json('review_request.json',req);
  const oldDec=JSON.parse(rawOf(donor['owned_decoder/review_request.json']));
  const df={...oldDec.required_review_fields};
  Object.assign(df,{
    status:C.decoder_status,module:C.module,source_sha256:C.source.sha256,
    source_bytes:C.source.bytes,endpoint_count:5,
    decoder_function:C.decoder_function,decoder_function_name:C.decoder_function,
    decoder_sha256:f['owned_decoder/decode_owned_original.js'].pin.sha256,
    decoder_git_blob:f['owned_decoder/decode_owned_original.js'].pin.git_blob,
    decoder_bytes:f['owned_decoder/decode_owned_original.js'].pin.bytes,
    producer_sha256:f['print_retained_diagnostics.py'].pin.sha256,
    producer_git_blob:f['print_retained_diagnostics.py'].pin.git_blob,
    producer_bytes:f['print_retained_diagnostics.py'].pin.bytes,
    contract_sha256:f['owned_decoder/binding_contract.json'].pin.sha256,
    contract_bytes:f['owned_decoder/binding_contract.json'].pin.bytes,
    stdout_export_contract_sha256:f['stdout_export_contract.json'].pin.sha256,
    original_intake_contract_sha256:f['original_intake_contract.json'].pin.sha256,
    plan_sha256:f['plan.json'].pin.sha256,source_manifest_sha256:f['source_manifest.json'].pin.sha256,
    accepted_donor_operations_commit:C.donor_commit,
    role_projection_sha256:f['owned_decoder/role_projection.json'].pin.sha256,
    branch:C.branch,workflow_path:C.workflow_path
  });
  const dr={
    schema:'p196-rolling-pair-residue-memory-0001-owned-compile-official-decoder-source-review-request-v1',
    status:'INERT_CURRENT_DECODER_SOURCE_PENDING_INDEPENDENT_REVIEW',
    package:C.package,module:C.module,required_status:C.decoder_status,
    required_review_fields_count:49,required_review_fields:df,
    source_manifest:ref('source_manifest.json'),plan:ref('plan.json'),
    decoder:ref('owned_decoder/decode_owned_original.js'),
    producer:ref('print_retained_diagnostics.py'),contract:ref('owned_decoder/binding_contract.json'),
    stdout_contract:ref('stdout_export_contract.json'),intake_contract:ref('original_intake_contract.json'),
    role_projection:ref('owned_decoder/role_projection.json'),
    exact_derivation:ref('derivations/owned_decoder__decode_owned_original.js.json'),
    producer_derivation:ref('derivations/print_retained_diagnostics.py.json'),
    current_data_checks:ref('validation/current_data_checks.json'),
    accepted_parent:C.reviewed_donor,
    source_only:true,execution_authorized:false,decoder_evaluation_authorized:false,
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,
    actual_original_log:null,actual_decoder_binding:null,
    review_scope:[
      'Current literal name, path and schema derivative with 37 fixed roles and unchanged limits.',
      'Five byte helpers and 566-byte full UTF8 preparse gate remain exact accepted donor spans.',
      'Whole raw original custody and separate actual tuple/workspace two-header review are required before Root may invoke the decoder once.',
      'No decoder, producer or fixture evaluation; no original acquisition. Source acceptance does not imply compilation or proof acceptance.'
    ],
    retained_checks_replayed:0,P196:'UNRESOLVED'
  };
  json('owned_decoder/review_request.json',dr);
  state.files=f;state.manifest=manifest;state.request=req;state.decoder_request=dr;
  return state;
}