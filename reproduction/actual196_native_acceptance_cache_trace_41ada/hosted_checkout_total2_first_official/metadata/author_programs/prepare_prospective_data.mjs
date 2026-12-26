import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

// New metadata construction only. Does not load, import, parse or run any subject program.
const R='/workspace/scratch/41adaf5a294f/cache_checkout_total2_official_preparation';
const P=R+'/packet';
const D=R+'/reference/pool_final_official';
const raw=(d,p)=>fs.readFileSync(d+'/'+p,'utf8');
const read=(d,p)=>JSON.parse(raw(d,p));
const pin=s=>{const b=Buffer.from(s);return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')}};
const write=(p,v)=>{const s=JSON.stringify(v,null,2)+'\n';fs.mkdirSync(path.dirname(P+'/'+p),{recursive:true});fs.writeFileSync(P+'/'+p,s);return pin(s)};
const C=read(P,'metadata/prospective_configuration.json');
const B=read(P,'binding_obligations.json');
const pins=read(P,'metadata/program_pins.json');
const old=read(P,'reference/current_compile/plan.json');
const imports=read(P,'reference/current_compile/compile_source/harness/import_inventory.json');
const endpoint=read(P,'reference/current_compile/compile_source/harness/endpoint_plan.json');
const execInputs=read(P,'reference/current_compile/compile_source/harness/execution_inputs.json');
const pairs=Object.fromEntries(imports.modules.map(x=>[x.module,{source:x.source_sha256,object:x.object_sha256}]));
const compilePrefix=C.compile_operations_prefix;
const sameObject={path:'anchored_successor_normalization/native/lean/'+C.module.replaceAll('.','/')+'.olean',sha256:null,bytes:null,git_blob:null};
const targetPath=sameObject.path.replace(/\.olean$/,'.lean');
const originalCompileHistory=C.working_relative+'/compile_history/'+C.group+'/attempt_0001';
const originalKnown=execInputs.protected_files.map(x=>({...x}));
const expectedOriginalMap=Object.fromEntries(originalKnown.map(x=>[x.path,x.sha256]));
expectedOriginalMap['/workspace/scratch/41adaf5a294f/'+targetPath]=C.source.sha256;
const slot={source_commit:null,run_id:null,job_id:null,attempt:null};
const planSeed={
  schema:'p196-native-acceptance-cache-trace-checkout-total2-first-official-plan-v1',
  status:'PROSPECTIVE_SOURCE_ONLY_ORIGINAL_COMPILE_AND_STRICT_ACCEPTANCE_REQUIRED',
  source_packet_commit:C.compile_operations_commit,source_packet_subdirectory:compilePrefix,
  source_endpoint_plan_sha256:old.endpoint_plan_sha256,published_endpoint_plan_sha256:old.endpoint_plan_sha256,
  import_inventory_sha256:old.inventory_sha256,module_count:1,endpoint_count:4,
  modules:[{name:C.group,module:C.module,namespace:C.namespace,endpoints:C.short_endpoints,
    source:targetPath,source_sha256:C.source.sha256,object:sameObject.path,object_sha256:null,object_bytes:null,
    compile_receipt:originalCompileHistory+'/receipt.json',compile_receipt_sha256:null,
    compile_log:originalCompileHistory+'/compiler.log',compile_log_sha256:null,
    source_snapshot:originalCompileHistory+'/source.lean.snapshot',compile_harness_sha256:old.harness_sha256}],
  files:{},accepted_module_pins:pairs,closures:null,accepted_import_module_count:34,
  accepted_imports_compiled:0,accepted_imports_replayed:0,source_recompile:false,
  compiler_sha256:old.compiler_sha256,checker_sha256:old.checker_sha256,
  per_step_seconds:1200,address_space_limit_bytes:8589934592,allowed_axioms:['Classical.choice','Quot.sound','propext'],
  original_compile_protection_count:91,original_protected_inputs:90,
  original_runtime_ready_path:C.working_relative+'/hosted_runtime/NATIVE_RUNTIME_READY.json',
  fresh_official_runtime_destination:'/workspace/scratch/41adaf5a294f/'+C.fresh_runtime_relative,
  compiled_only_result_commit:null,compiled_only_source_commit:null,compiled_only_report_sha256:null,
  independent_compiled_only_review_commit:null,independent_compiled_only_review_sha256:null,
  root_compiled_only_adoption_commit:null,root_compiled_only_adoption_sha256:null,
  original_compile_run:null,original_compile_job:null,original_compile_attempt:null,
  original_compile_artifact:null,original_compile_archive_sha256:null,original_compile_archive_downloaded:null,
  original_evidence_custody:null,original_compile_custody_manifest_sha256:null,original_stdout_sha256:null,
  original_runtime_ready_sha256:null,current_source_compiler_invocations:null,global_target_compiler_invocations:null,
  actual_strict_acceptance_bound:false,independent_support_package_complete:null,
  historical_unpublished_support_bodies_unavailable:null,official_acceptance:false,execution_authorized:false,P196:'UNRESOLVED'};
write('plan_seed.prospective.json',planSeed);
const digestFields=['hosted_plan_sha256','coordinator_sha256','source_manifest_sha256','restorer_sha256','requirements_sha256','harness_sha256','execution_inputs_sha256','workflow_sha256','freezer_sha256','plan_sha256','wrapper_sha256','helper_sha256','object_sha256','compile_receipt_sha256'];
const hosted={
  schema:'p196-native-acceptance-cache-trace-checkout-total2-hosted-first-official-plan-v1',
  status:'PROSPECTIVE_SOURCE_ONLY_NO_ACTUAL_COMPILE_OR_STRICT_BINDING',repository:C.repository,package:C.future_hosted_prefix,
  branch:'research/41ada-native-acceptance-cache-trace-checkout-total2-first-official',
  workflow_path:'.github/workflows/research-41ada-native-acceptance-cache-trace-checkout-total2-first-official.yml',
  workflow_sha256:pins['workflow_draft.yml'].sha256,module:C.module,module_count:1,endpoint_count:4,endpoints:C.endpoints,
  source_sha256:C.source.sha256,source_bytes:C.source.bytes,compile_preparation_commit:C.compile_operations_commit,
  parent_source_prefix:compilePrefix,parent_source_files:C.parent_source_file_count,
  required_review_status:'PASS_NATIVE_ACCEPTANCE_CACHE_TRACE_CHECKOUT_TOTAL2_FIRST_REPLAY_SOURCE_REVIEW',
  required_hosted_review_status:'PASS_NATIVE_ACCEPTANCE_CACHE_TRACE_CHECKOUT_TOTAL2_HOSTED_FIRST_OFFICIAL_PACKET',
  dispatch_schema:'p196-native-acceptance-cache-trace-checkout-total2-first-official-dispatch-v1',
  dispatch_mode:'FIRST_SAME_OBJECT_OFFICIAL_REPLAY_ONLY',dispatch_digest_fields:digestFields,
  original_protected_paths:90,original_compile_protection_entries:91,accepted_dependencies:34,target_closure:35,
  harness_sha256:old.harness_sha256,execution_inputs_sha256:old.execution_inputs_sha256,
  inventory_sha256:old.inventory_sha256,endpoint_plan_sha256:old.endpoint_plan_sha256,
  helper_sha256:pins['replay_owned_module.py'].sha256,object_sha256:null,object_bytes:null,compile_receipt_sha256:null,
  compiled_report_sha256:null,official_plan_sha256:null,wrapper_sha256:null,freezer_sha256:null,
  requirements_sha256:null,restorer_sha256:null,frozen_input_inventory_sha256:null,protected_paths:null,
  official_plan_files:null,actual_official_expected_protection_entries:null,distinct_payloads:null,
  checkout_payload_index_sha256:null,checkout_payload_tree:null,checkout_payload_count:null,
  checkout_payload_total_bytes:null,checkout_payload_maximum_bytes:null,actual_strict_acceptance_bound:false,
  original_runtime_ready:null,original_compile_source:null,original_compile_run:null,original_compile_job:null,
  original_compile_attempt:null,root_actual_strict_adoption_commit:null,independent_actual_strict_review_commit:null,
  per_stage_timeout_seconds:1200,official_wrapper_outer_timeout_seconds:2460,restoration_timeout_seconds:1800,
  address_space_limit_bytes:8589934592,lean_threads:1,official_wrapper_invocation_limit:1,
  source_recompiles:0,old_import_compiles:0,old_proof_replays:0,
  diagnostic_printer_sha256:pins['print_retained_diagnostics.py'].sha256,
  diagnostic_decoder_source_sha256:pins['decoder/decode_owned_official_stdout.js'].sha256,
  diagnostic_decoder_peer_commit:null,actual_official_decoder_binding:null,current_actual_source_run_job:null,
  parent_source_inventory_sha256:pin(raw(P,'history/parent_source_inventory.json')).sha256,
  actual_official_receipt:null,actual_official_object_acceptance:null,execution_authorized:false,activation_owner:'Root',P196:'UNRESOLVED'};
write('hosted_plan.prospective.json',hosted);
write('actual_compile_acceptance.prospective.json',{
  schema:'p196-native-acceptance-cache-trace-checkout-total2-actual-compile-acceptance-binding-v1',
  status:'ACTUAL_STRICT_BINDING_UNAVAILABLE_SOURCE_PREPARATION_ONLY',...slot,custody_commit:null,
  source_sha256:C.source.sha256,object_sha256:null,object_bytes:null,compile_receipt_sha256:null,
  accepted_dependencies:34,closure_modules:35,original_log_and_decoder_closed:null,original_artifact_acquisitions:null,
  independent_acceptance:null,root_adoption:null,actual_selectors_bound:false,source_only:true,execution_authorized:false});
write('known_original_protections.json',{
  schema:'p196-cache-checkout-total2-original-protection-map-projection-v1',status:'SOURCE_DERIVED_EXPECTED_MAP_NOT_AN_ACTUAL_RECEIPT',
  original_inputs:{sha256:old.execution_inputs_sha256,files:originalKnown},
  target_source:{path:'/workspace/scratch/41adaf5a294f/'+targetPath,...C.source},
  expected_compile_protection_entries:91,expected_map:expectedOriginalMap,actual_before:null,actual_after:null,
  actual_original_protection_equality_checked:false,source_only:true});
write('frozen_inputs.prospective.json',{
  schema:'p196-native-acceptance-cache-trace-checkout-total2-first-official-frozen-inputs-v1',
  status:'INCOMPLETE_ACTUAL_OBJECT_EVIDENCE_AND_STRICT_GATES_REQUIRED',original_input_count:90,
  original_compile_protection_count:91,source_sha256:C.source.sha256,object_sha256:null,
  files:null,original_files:originalKnown,expected_original_target_source:{path:targetPath,...C.source},
  final_frozen_input_count:null,final_plan_file_count:null,source_only:true,execution_authorized:false});
write('restoration_preparation.json',{
  schema:'p196-cache-checkout-total2-first-official-restoration-preparation-v1',
  status:'EXACT_ORIGINAL_MAP_RETAINED_NEW_ACTUAL_EVIDENCE_PENDING',
  original_requirements:pin(raw(P,'reference/current_compile/requirements.json')),
  original_checkout_index:pin(raw(P,'reference/current_compile/checkout_payload_index.json')),
  original_paths:90,original_payloads:90,original_checkout_entries:60,original_checkout_bytes:7088505,
  original_checkout_maximum_bytes:3154488,original_runtime_locators_preserved:true,
  original_paths_and_payloads_must_remain_byte_identical:true,
  explicit_new_inputs_required:['same compiled target source and object','source snapshot and original compiler receipt/log',
    'original compiled-only report and READY','Root and independent strict reviews with exact actual selectors',
    'original source package and all original evidence/protection aliases','frozen input table and freezer',
    'plan seed and wrapper template/scope/unchanged proof helper','both top-level bootstrap helper aliases'],
  required_top_level_bootstrap_aliases:['download_bootstrap_artifacts.py','restore_runtime_portable.py'],
  all_final_count_sum_max_size_origin_literals:null,final_requirements:null,final_checkout_index:null,
  final_checkout_tree:null,actual_restore_calls:0,source_only:true,execution_authorized:false});
write('activation_dispatch_contract.json',{
  schema:'p196-cache-checkout-total2-official-dispatch-source-contract-v1',mode:hosted.dispatch_mode,
  digest_fields:digestFields,expected_digest_field_count:14,source_review_status:hosted.required_review_status,
  hosted_review_status:hosted.required_hosted_review_status,reviewed_commit:null,actual_source_commit:null,
  actual_run_id:null,actual_job_id:null,actual_attempt:null,independent_current_review:null,
  source_only:true,execution_authorized:false,activation_owner:'Root'});

// Pure JSON string transport for the 25 fixed owned paths; no diagnostic evaluation.
const transform=s=>s
  .replaceAll('reproduction/actual196_native_lookup_pool_transport_41ada/hosted_first_official',C.future_hosted_prefix)
  .replaceAll('native_lookup_pool_transport/first_compile',C.working_relative)
  .replaceAll('/official_gate/','/checkout_total2_official_gate/')
  .replaceAll('/hosted_first_official/','/hosted_checkout_total2_first_official/')
  .replaceAll('/hosted_official_runtime/','/hosted_checkout_total2_official_runtime/')
  .replaceAll('NativeLookupPoolTransport',C.group);
const donorExport=read(D,'stdout_export_contract.json');
const fixedRoles=donorExport.fixed_roles.map(x=>({role:x.role,path:transform(x.path)}));
const decoderContract={
  schema:'p196-native-acceptance-cache-trace-checkout-total2-owned-first-official-decoder-contract-v1',
  status:'INERT_NEW_DECODER_SOURCE_ONLY_ORIGINAL_COMPILE_AND_OFFICIAL_BINDINGS_PENDING',
  function:'decodeNativeAcceptanceCacheTraceOwnedOfficialDiagnostics',
  protocol:'p196-native-acceptance-cache-trace-checkout-total2-owned-first-official-stage-stdout-v1',
  accepted_parent:{commit:C.accepted_recipe_commit,prefix:'reproduction/actual196_native_lookup_pool_transport_41ada/hosted_first_official',
    decoder:pin(raw(D,'decoder/decode_owned_official_stdout.js')),producer:pin(raw(D,'print_retained_diagnostics.py')),
    actual_FULL_adoption_commit:C.accepted_recipe_full_commit},
  decoder:pins['decoder/decode_owned_official_stdout.js'],producer:pins['print_retained_diagnostics.py'],
  fixed_roles:fixedRoles,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
  maximum_input_utf8_bytes:67108864,unpaired_utf16_surrogates_refused:true,
  complete_input_bound_before_split_and_json:true,original_log_acquisition_limit:1,decoder_invocation_limit:1,
  preparation_prefix:C.preparation_prefix,future_hosted_prefix:C.future_hosted_prefix,
  known_target_scope:{module:C.module,namespace:C.namespace,source:C.source,accepted_dependencies:34,target_closure:35,endpoints:C.endpoints},
  prepared_compile_operations_commit:C.compile_operations_commit,compile_candidate_metadata:C.original_compile_candidate,
  original_compiled_evidence:null,genuine_strict_acceptance_bound:false,current_actual_compile_source_run_job:null,
  original_compile_intake_counters:null,actual_official_source_commit:null,actual_official_run_id:null,
  actual_official_job_id:null,actual_official_attempt:null,actual_official_log_sha256:null,actual_official_log_bytes:null,
  actual_decoder_binding:null,independent_decoder_review:null,current_final_operations_commit:null,
  proof_acceptance:false,original_proof_stage_status:'NOT_INFERRED',actual_workspace_observation_required:true,
  expected_workspace:'/home/runner/work/p196-algorithm/p196-algorithm',
  source_only:true,decoder_source_evaluations:0,decoder_invocations:0,producer_calls:0,original_calls:0,
  execution_authorized:false,activation_owner:'Root',original_intake_owner:'Root',P196:'UNRESOLVED'};
const decoderPin=write('decoder/decoder_contract.json',decoderContract);
write('stdout_export_contract.json',{...decoderContract,schema:'p196-native-acceptance-cache-trace-checkout-total2-owned-first-official-export-contract-v1',decoder_contract:decoderPin});
write('decoder/review_request.json',{
  schema:'p196-cache-checkout-total2-official-decoder-source-review-request-v1',
  status:'INDEPENDENT_NEW_DECODER_SOURCE_REVIEW_PENDING',source_commit:null,source_prefix:C.preparation_prefix,
  decoder:decoderContract.decoder,producer:decoderContract.producer,contract:decoderPin,
  required_review_fields:{status:'PASS_NATIVE_ACCEPTANCE_CACHE_TRACE_CHECKOUT_TOTAL2_FIRST_OFFICIAL_STDOUT_DECODER_SOURCE',
    reviewed_commit:null,decoder_sha256:decoderContract.decoder.sha256,decoder_bytes:decoderContract.decoder.bytes,
    decoder_git_blob:decoderContract.decoder.git_blob,producer_sha256:decoderContract.producer.sha256,
    producer_bytes:decoderContract.producer.bytes,producer_git_blob:decoderContract.producer.git_blob,
    decoder_contract_sha256:decoderPin.sha256,decoder_function:decoderContract.function,protocol:decoderContract.protocol,
    exact_roles:25,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,maximum_input_utf8_bytes:67108864,
    whole_utf8_bound_preserved:true,five_byte_helpers_unchanged:true,exact_forward_inverse:true,
    source_only:true,execution_authorized:false,decoder_invocations:0,producer_invocations:0,fixture_calls:0,
    original_log_calls:0,original_archive_calls:0,proof_calls:0,ref_mutations:0,
    actual_official_source_commit:null,actual_official_run_id:null,actual_official_job_id:null,actual_official_attempt:null,
    actual_official_log_sha256:null,actual_official_log_bytes:null},
  independent_final_operations_review_pending:true,actual_compile_binding_pending:true,
  actual_official_binding_pending:true,source_only:true,execution_authorized:false});
write('export_budget.prospective.json',{
  schema:'p196-cache-checkout-total2-official-diagnostic-budget-v1',status:'SOURCE_CAPS_FROZEN_FINAL_ACTUAL_MAP_SIZE_MODEL_PENDING',
  roles:25,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,maximum_input_utf8_bytes:67108864,
  same_original_object_exported_in_official_stdout:false,
  budget_remaining_obligation:'After genuine original receipt/object/READY and final map are bound, calculate each successful-stage essential receipt/plan/log envelope and independent base64 padding; do not infer sizes from older failures.',
  successful_export_modeled_raw_upper_bound:null,successful_export_modeled_base64_upper_bound:null,
  essential_original_roles_complete_under_caps:null,original_intake_owner:'Root',source_only:true});
const readiness={schema:'p196-cache-checkout-total2-first-official-source-readiness-v1',
  status:'INERT_TEMPLATES_PREPARED_WAITING_FOR_ROOT_ORIGINAL_COMPILE_CUSTODY',
  source:C.source,module:C.module,endpoints:C.endpoints,accepted_imports:34,target_closure:35,
  parent_source_commit:C.compile_operations_commit,parent_source_file_count:C.parent_source_file_count,
  actual_compiled_object:null,actual_compile_receipt:null,actual_original_log:null,
  independent_actual_strict_review:null,root_actual_strict_adoption:null,final_current_source_review:null,
  missing_actual_bindings:Object.keys(C.actual_compile),unresolved_source_tokens:Object.keys(B.tokens),
  same_object_only:true,source_recompiles:0,accepted_import_recompiles:0,old_proof_replays:0,
  compiler_calls:0,freezer_calls:0,wrapper_calls:0,decoder_calls:0,original_calls:0,ref_mutations:0,
  source_only:true,execution_authorized:false,P196:'UNRESOLVED'};
write('readiness.json',readiness);
console.log(JSON.stringify({status:readiness.status,source_bytes:C.source.bytes,import_count:imports.modules.length,
  expected_original_map_count:Object.keys(expectedOriginalMap).length,dispatch_digests:digestFields.length,
  decoder_roles:fixedRoles.length,unbound_tokens:Object.keys(B.tokens).length,actual_object:null,actual_receipt:null}));
