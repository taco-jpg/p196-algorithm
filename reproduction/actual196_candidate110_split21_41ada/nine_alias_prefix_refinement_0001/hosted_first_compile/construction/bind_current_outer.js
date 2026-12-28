
function bindNineAliasOuter(s,H){
 const F=s.files,C=s.config,P=s.plan,J=p=>JSON.parse(F[p].raw),desc=p=>({path:p,...F[p].pin});
 const put=(p,x)=>{const raw=JSON.stringify(x,null,2)+'\n';F[p]={raw,pin:H.pinText(raw),existing:false};};
 for(const p of ['source_manifest.json','review_request.json','owned_decoder/review_request.json'])delete F[p];
 const deriv=J('metadata/program_source_derivations.json');
 const manifest={
 schema:'p196-hosted-nine-alias-prefix-refinement-0001-source-manifest-v1',
 status:'INERT_SOURCE_PENDING_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW',package:C.package,module:C.module,
 source:C.source,source_commit:C.source_commit,source_tree:C.source_tree,source_API:C.source_API,Root_source_API:C.Root_source_API,
 source_API_unique_authority_count:2,source_API_roles_alias_one_record:false,
 accepted_dependencies:15,target_closure:16,pending_FULL_dependencies:0,
 counts:{restoration_paths:41,payload_locators:41,compile_protections:42,official_protections:64,
 checkout_payloads:26,checkout_bytes:2042373,checkout_maximum_payload_bytes:800836,endpoint_count:5,diagnostic_roles:37,dispatch_fields:27,parent_source_files:13},
 source_directory:{commit:C.source_commit,prefix:C.source_prefix,file_count:13,inventory:desc('history/parent_source_inventory.json')},
 resource_contract:C.limits,
 files:Object.keys(F).sort().map(path=>({path,mode:'100644',...F[path].pin})),
 file_count:Object.keys(F).length,self_and_two_outer_requests_excluded:true,donor:C.reviewed_donor,
 program_derivation_summary:{programs:10,changed_programs:9,unchanged_generic_helper:1,operations:deriv.operations,substitutions:deriv.substitutions,record:desc('metadata/program_source_derivations.json')},
 retained_custody:{accepted_donor_body_aliases:'donor_inputs/',donor_history_retained_at_original_immutable_commit:true,
 current_static_checks:desc('validation/current_static_checks.json'),current_static_check_count:1022,
 adopted_review_record:desc('metadata/retained_review_adoption.json'),old_checks_replayed:0,
 metadata_authoring_incidents:['history/metadata_endpoint_selector_failure.json','history/metadata_endpoint_selector_resolution.json','history/metadata_transport_declaration_incident.json']},
 mathematical_scope:'The five existing prefix/register projection and saved-alias separation endpoints. No numeric-to-typed full-language correspondence or invariant witness is established by this source package.',
 source_only:true,execution_authorized:false,target_compiled:false,full_kernel_acceptance:false,
 compiler_calls:0,kernel_calls:0,decoder_calls:0,original_calls:0,ref_calls:0,
 actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,P196:'UNRESOLVED'};
 put('source_manifest.json',manifest);
 const req={
 status:C.operations_status,compile_status:C.compile_status,decoder_status:C.decoder_status,module:C.module,module_count:1,endpoint_count:5,endpoints:C.qualified_endpoints,
 accepted_dependencies:15,required_dependencies:15,pending_full_dependencies:0,target_closure:16,physical_import_paths:30,protected_paths:41,distinct_payloads:41,
 prospective_compile_protection_entries:42,prospective_official_protection_entries:64,source_sha256:C.source.sha256,source_bytes:C.source.bytes,source_git_blob:C.source.git_blob,
 source_api_review_commit:C.peer_commit,source_api_review_pending:false,direct_full_acceptance_pending:false,source_proof_unchanged:true,
 planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:5,
 target_axiom_print_commands:5,new_target_axiom_print_commands_added:0,existing_source_axiom_prints_preserved:true,target_source_modified_for_audit:false,
 checkout_payload_count:26,checkout_payload_tree:C.checkout.tree,checkout_payload_bytes:2042373,checkout_maximum_payload_bytes:800836,
 decoder_source_reviewed:true,diagnostic_role_count:37,decoder_function_name:C.decoder_function,
 maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
 decoder_evaluation_calls:0,old_import_compiles:0,old_proof_replays:0,compiler_calls:0,kernel_calls:0,producer_calls:0,original_log_reads:0,archive_reads:0,
 source_only:true,execution_authorized:false,full_kernel_acceptance:false,
 actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null,P196:'UNRESOLVED'
 };
 for(const [k,p] of Object.entries(s.dispatch_paths))req[k]=F[p].pin.sha256;
 Object.assign(req,{
 namespace:C.namespace,Root_source_API_commit:C.Root_commit,
 compiler_timeout_seconds:120,scheduled_proof_stage_budget_seconds:300,compile_child_outer_timeout_seconds:240,official_child_outer_timeout_seconds:300,
 address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
 source_API_target_selector:'$',official_timeout_by_stage:{official_kernel_replay:120,imported_axiom_audit:60},same_object_kernel_timeout_seconds:120,fresh_imported_axiom_audit_timeout_seconds:60,
 parent_source_prefix:C.source_prefix,parent_source_files:13,both_bootstrap_aliases_present:true,source_directory_sparse_checkout_complete:true,
 source_API_unique_authority_count:2,source_API_roles_alias:false,
 Prefix_FULL_commit:C.Prefix_FULL_commit,Prefix_FULL_acceptance_sha256:F['reference/PersistentPrefix_FULL_acceptance.json'].pin.sha256,
 Adaptive_FULL_commit:C.Adaptive_FULL_commit,Adaptive_FULL_acceptance_sha256:F['reference/AdaptiveThird_FULL_acceptance.json'].pin.sha256,
 additional_FULL_dependency_pairs:2,current_target_prior_attempts:0,direct_p196_imports:C.direct_imports,installed_direct_import_guard_matches_source:true,
 branch:C.branch,workflow_path:C.workflow_path,source_proof_unchanged_reference:'Original accepted 16767-byte NineAlias source at '+C.source_commit,
 current_source_API_schema:C.source_API_schema,current_Root_readiness_schema:C.Root_API_schema,current_Root_readiness_status:C.Root_API_status,
 current_requirements_status:C.requirements_status,source_parent_inventory_consumed_commit_key:true,
 inherited_parent_dependency_copies_are_history_only:true,current_target_compiled:false,numeric_to_typed_correspondence_pending:true
 });
 const ops={
 schema:'p196-nine-alias-prefix-refinement-0001-operations-review-request-v1',
 status:'INERT_CURRENT_OPERATIONS_PENDING_INDEPENDENT_REVIEW',package:C.package,module:C.module,namespace:C.namespace,
 source:{commit:C.source_commit,prefix:C.source_prefix,...C.source},source_API:C.source_API,Root_source_API:C.Root_source_API,
 source_API_authority_note:'The original independent source/API record and current Root prerequisite-readiness record are distinct authorities. Historical pending claims remain preserved; active current dependency bindings use genuine FULL receipts.',
 additional_FULL_dependencies:[{name:'PersistentPrefixRegister0001',commit:C.Prefix_FULL_commit,record:desc('reference/PersistentPrefix_FULL_acceptance.json')},{name:'AdaptiveThirdPrefixRegister0001',commit:C.Adaptive_FULL_commit,record:desc('reference/AdaptiveThird_FULL_acceptance.json')}],
 reviewed_template:C.reviewed_donor,
 source_manifest:desc('source_manifest.json'),plan:desc('plan.json'),coordinator:desc('run_first_compile.py'),requirements:desc('requirements.json'),
 dependency_guard:desc('require_actual_dependencies.py'),official_wrapper:desc('official/run_same_object.py'),official_helper:desc('official/replay_owned_module.py'),
 decoder:desc('owned_decoder/decode_owned_original.js'),decoder_contract:desc('owned_decoder/binding_contract.json'),
 exact_derivation:desc('metadata/program_source_derivations.json'),current_metadata_comparisons:desc('validation/current_static_checks.json'),
 current_metadata_checker:desc('validation/check_current_metadata.js'),outer_binding_checker:desc('validation/check_outer_bindings.js'),
 required_status:C.operations_status,required_compile_status:C.compile_status,required_decoder_status:C.decoder_status,
 required_review_fields_count:Object.keys(req).length,required_review_fields:req,
 required_reviewed_commit_rule:'Bind the final immutable operations commit, root and owned tree; no activation or future actual tuple is supplied.',
 required_typed_values:{integers:'Exact JSON integers, not booleans',booleans:'Exact booleans',nulls:'Future actual tuples and receipts remain null'},
 source_only:true,execution_authorized:false,
 review_scope:[
 'Adopt the original 16767-byte source/API and current Root readiness without replay.',
 'Review the exact new opaque-text derivatives from accepted Focused385 repair2 operations, with donor controls and accepted peer records preserved.',
 'Bind 15 FULL imports,16 closure,30 source/object paths,41 restoration destinations and distinct bodies,42 compile and64 official protections.',
 'Check strict current status/schema selectors for the original independent peer,current Root readiness,genuine Prefix FULL and genuine Adaptive FULL.',
 'Check the operative compile-helper import receipt hash and30-path guard,execution-input hash,41 restored inputs,and exact singleton AdaptiveThird import.',
 'Check all13 parent-source inventory paths,consumed commit key,sparse checkout and both bootstrap aliases;historical parent dependency copies stay inactive.',
 'Check one target120s compile,one same-object120s kernel replay and one fresh60s five-endpoint audit under8GiB/j1/s262144/fatal warnings.',
 'Check27 current dispatch digests,current plan/manifest/request pins and all future actual bindings null.',
 'Check the current37-role producer/decoder source bindings and unchanged limits without invocation.Root owns later activation,original intake and decoder.'
 ],
 excluded:['No Lean,compiler,kernel,physical predicate,constructor,search or old validator replay.','No execution of guards,installer,restorer,producer,decoder or fixtures.','No original/archive/artifact acquisition or ref mutation.'],
 current_author_comparisons:{current_static_passes:1022,current_static_failures:0,old_passes_replayed:0,subject_evaluations:0,outer_binding_results:'Separate immutable publication-readback companion'},
 retained_comparisons:{source_peer:157,source_semantic_observations:16,original_Root:42,current_Root_readiness:55,readiness_author:122,readiness_outer:77,donor_peer:1530,replayed:0},
 current_target_prior_attempts:0,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,
 actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null,activation_owner:'Root',P196:'UNRESOLVED'
 };
 put('review_request.json',ops);
 const D=F['owned_decoder/decode_owned_original.js'].pin,V=F['print_retained_diagnostics.py'].pin,B=F['owned_decoder/binding_contract.json'].pin;
 const dr={
 status:C.decoder_status,module:C.module,source_sha256:C.source.sha256,source_bytes:C.source.bytes,endpoint_count:5,
 decoder_function:C.decoder_function,decoder_function_name:C.decoder_function,decoder_sha256:D.sha256,decoder_git_blob:D.git_blob,decoder_bytes:D.bytes,
 producer_sha256:V.sha256,producer_git_blob:V.git_blob,producer_bytes:V.bytes,contract_sha256:B.sha256,contract_bytes:B.bytes,
 stdout_export_contract_sha256:F['stdout_export_contract.json'].pin.sha256,original_intake_contract_sha256:F['original_intake_contract.json'].pin.sha256,
 plan_sha256:F['plan.json'].pin.sha256,source_manifest_sha256:F['source_manifest.json'].pin.sha256,accepted_donor_operations_commit:C.donor_commit,
 decoder_roles:37,maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
 unchanged_byte_helpers:5,whole_UTF8_gate_bytes:566,whole_UTF8_preparse_gate_unchanged:true,actual_original_bindings_all_null:true,actual_binding_required_before_invocation:true,
 decoder_calls:0,producer_calls:0,fixture_calls:0,original_log_reads:0,archive_reads:0,compiler_calls:0,proof_calls:0,source_only:true,execution_authorized:false,full_kernel_acceptance:false,
 actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_original_log:null,actual_decoder_binding:null,P196:'UNRESOLVED',
 role_projection_sha256:F['owned_decoder/role_projection.json'].pin.sha256,branch:C.branch,workflow_path:C.workflow_path,current_target_prior_attempts:0};
 const dec={
 schema:'p196-nine-alias-prefix-refinement-0001-decoder-source-review-request-v1',
 status:'INERT_CURRENT_DECODER_SOURCE_PENDING_INDEPENDENT_REVIEW',package:C.package,module:C.module,
 required_status:C.decoder_status,required_review_fields_count:Object.keys(dr).length,required_review_fields:dr,
 source_manifest:desc('source_manifest.json'),plan:desc('plan.json'),decoder:desc('owned_decoder/decode_owned_original.js'),producer:desc('print_retained_diagnostics.py'),
 contract:desc('owned_decoder/binding_contract.json'),stdout_contract:desc('stdout_export_contract.json'),intake_contract:desc('original_intake_contract.json'),
 role_projection:desc('owned_decoder/role_projection.json'),exact_derivation:desc('derivations/owned_decoder__decode_owned_original.js.json'),
 producer_derivation:desc('derivations/print_retained_diagnostics.py.json'),current_data_checks:desc('validation/current_static_checks.json'),
 accepted_parent:C.reviewed_donor,source_only:true,execution_authorized:false,decoder_evaluation_authorized:false,
 actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_original_log:null,actual_decoder_binding:null,
 review_scope:['Review only current function/protocol/runtime/path literal derivatives and current exact source/plan/manifest bindings.',
 'Retain accepted five byte helpers and the566-byte whole-UTF8 preparse gate without invoking the decoder.',
 '37 ordered roles;4MiB/file,16MiB total,64MiB whole original UTF8,3072-byte chunks.',
 'Whole saved raw identity must precede at most two key-order-independent metadata headers of at most8192B each.',
 'Root owns the sole future original and decoder;all decoded raw custody precedes mathematical semantics.',
 'All old actual scopes remain closed;new target/compiler/original/decoder scopes have not run.'],
 old_checks_replayed:0,P196:'UNRESOLVED'};
 put('owned_decoder/review_request.json',dec);
 s.manifest=manifest;s.operations_request=ops;s.decoder_request=dec;
 return s;
}
