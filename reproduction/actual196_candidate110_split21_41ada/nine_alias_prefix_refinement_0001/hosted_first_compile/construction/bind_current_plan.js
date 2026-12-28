function bindNineAliasPlan(s,d,H){
 const C=s.config,f=s.files,J=x=>JSON.stringify(x,null,2)+'\n',clone=x=>JSON.parse(JSON.stringify(x));
 const map=x=>s.replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
 const rename=x=>typeof x==='string'?map(x):Array.isArray(x)?x.map(rename):x&&typeof x==='object'?Object.fromEntries(Object.entries(x).map(([a,b])=>[map(a),rename(b)])):x;
 function live(p){const x=clone(d[p].data);for(const a of ['prior_actual_scope','accepted_donor','reviewed_immediate_template',
 'donor_operations','source_API_repair_record','Root_source_API_repair_record'])delete x[a];return rename(x);}
 const put=(p,x)=>{const raw=J(x);f[p]={raw,pin:H.pinText(raw),existing:false};return f[p].pin;};
 const desc=p=>({path:p,...f[p].pin}),sha=p=>f[p].pin.sha256;
 const scope='NINE_ALIAS_ORIGINAL_SOURCE_FIRST_COMPILE_NOT_ACTIVATED';
 const role=live('owned_decoder/role_projection.json');role.producer=desc('print_retained_diagnostics.py');role.decoder=desc('owned_decoder/decode_owned_original.js');
 put('owned_decoder/role_projection.json',role);
 const dec=live('owned_decoder/binding_contract.json');
 Object.assign(dec,{decoder:desc('owned_decoder/decode_owned_original.js'),producer:desc('print_retained_diagnostics.py'),
 accepted_donor:{commit:C.donor_commit,source:d['owned_decoder/decode_owned_original.js'].pin,
 producer:d['print_retained_diagnostics.py'].pin,peer_commit:C.donor_peer_commit,peer_record:s.config.reviewed_donor.decoder,
 accepted_checks_replayed:0},reviewed_immediate_template:C.reviewed_donor,current_role_projection:desc('owned_decoder/role_projection.json'),
 current_dependency_guard_sha256:sha('require_actual_dependencies.py'),current_target_prior_attempts:0,current_scope:scope});
 Object.assign(dec.scope,{source:C.source,endpoint_count:5,endpoints:C.qualified_endpoints,accepted_dependencies:15,prospective_target_closure:16});
 put('owned_decoder/binding_contract.json',dec);
 const stdout=live('stdout_export_contract.json');
 Object.assign(stdout,{producer:desc('print_retained_diagnostics.py'),source:{module:C.module,...C.source},
 endpoints:C.qualified_endpoints,current_genuine_FULL_dependencies:15});put('stdout_export_contract.json',stdout);
 const intake=live('original_intake_contract.json');
 Object.assign(intake,{decoder:desc('owned_decoder/decode_owned_original.js'),producer:desc('print_retained_diagnostics.py'),
 source:C.source,endpoints:C.qualified_endpoints,fixed_role_projection:desc('owned_decoder/role_projection.json'),
 current_target_prior_attempts:0,current_scope:scope});put('original_intake_contract.json',intake);
 const budget={schema:'p196.nine_alias.first_attempt_budget.v1',status:'SOURCE_ONLY_UNMEASURED_BOUNDED_FIRST_ATTEMPT',
 source:C.source,retained_workload:{current_register_codes:398,inherited_prefix_codes:385,new_prefix_codes:13,
 ordered_public_endpoints:5,new_finite_physical_rows:0,finite_checks_executed:0},
 first_compile_timeout_seconds:120,same_object_kernel_timeout_seconds:120,fresh_imported_axiom_audit_timeout_seconds:60,
 scheduled_proof_stage_budget_seconds:300,compile_child_outer_timeout_seconds:240,official_child_outer_timeout_seconds:300,
 address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
 rationale:'One first compile of the unchanged accepted 16767-byte source, one same-produced-object kernel replay and one fresh five-endpoint audit. All fifteen import objects are reused. The current target has no previous compiler attempt.',
 profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,actual_duration:null,current_target_prior_attempts:0};
 put('metadata/first_attempt_budget.json',budget);
 const contract=live('compile_source/first_compile_contract.json');
 Object.assign(contract,{status:C.plan_status,source_bytes:C.source.bytes,source_review_sha256:C.peer.sha256,
 source_review_status:C.source_API_status,harness_sha256:sha('compile_source/harness/compile_new_module.py'),
 execution_inputs_sha256:sha('compile_source/harness/execution_inputs.json'),inventory_sha256:sha('compile_source/harness/import_inventory.json'),
 endpoint_plan_sha256:sha('compile_source/harness/endpoint_plan.json'),requirements_sha256:sha('requirements.json'),
 accepted_import_receipt_sha256:sha('accepted_imports.json'),accepted_dependencies:15,target_closure:16,
 protected_paths:C.restoration_paths,prospective_compile_protection_entries:C.compile_protections,
 prospective_official_protection_entries:C.official_protections,endpoints:C.qualified_endpoints,
 Root_source_API_commit:C.Root_commit,Root_source_API_review_sha256:C.Root.sha256,Root_source_API_required_status:C.Root_API_status,
 single_source_API_authority:false,Adaptive_FULL_commit:C.Adaptive_FULL_commit});
 put('compile_source/first_compile_contract.json',contract);
 deriveNineAlias(s,d,H,'install_new_source.py',[
 [d['compile_source/first_compile_contract.json'].pin.sha256,sha('compile_source/first_compile_contract.json'),'Current first-compile contract digest',true],
 [d['compile_source/first_compile_contract.json'].data.status,C.plan_status,'Current 15-import compile status',true],
 [s.old_config.source_API_status,C.source_API_status,'Original independent source/API status',true],
 ["contract['protected_paths']==38","contract['protected_paths']==41",'Current exact restoration protection count',true]]);
 const plan=live('plan.json');
 const keyPaths={restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',requirements_sha256:'requirements.json',
 harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',
 workflow_sha256:'workflow.yml.draft',dependency_guard_sha256:'require_actual_dependencies.py',
 compile_contract_sha256:'compile_source/first_compile_contract.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',
 inventory_sha256:'compile_source/harness/import_inventory.json',accepted_import_receipt_sha256:'accepted_imports.json',
 checkout_payload_index_sha256:'checkout_payload_index.json',checkout_transport_contract_sha256:'checkout_transport_contract.json',
 official_wrapper_sha256:'official/run_same_object.py',official_helper_sha256:'official/replay_owned_module.py',
 stdout_producer_sha256:'print_retained_diagnostics.py',owned_decoder_source_sha256:'owned_decoder/decode_owned_original.js',
 owned_decoder_contract_sha256:'owned_decoder/binding_contract.json',expected_official_protection_shape_sha256:'expected_official_protection_shape.json',
 accepted_native_cnf_verification_sha256:'reference/native_cnf_verification.json',accepted_import_source_inventory_sha256:'reference/accepted_source_inventory.json',
 dependency_binding_sha256:'dependency_binding.json',acceptance_contracts_sha256:'acceptance_contracts.json',
 stdout_export_contract_sha256:'stdout_export_contract.json',first_attempt_budget_sha256:'metadata/first_attempt_budget.json',
 parent_source_inventory_sha256:'history/parent_source_inventory.json'};
 for(const[a,p]of Object.entries(keyPaths))plan[a]=sha(p);
 Object.assign(plan,{status:C.plan_status,source_bytes:C.source.bytes,parent_source_files:13,accepted_dependencies:15,required_dependencies:15,
 pending_full_dependencies:0,target_closure:16,physical_import_paths:30,protected_paths:41,distinct_payloads:41,
 prospective_compile_protection_entries:42,prospective_official_protection_entries:64,
 checkout_payload_count:C.checkout.count,checkout_payload_bytes:C.checkout.bytes,checkout_maximum_payload_bytes:C.checkout.maximum,
 checkout_payload_tree:C.checkout.tree,endpoints:C.qualified_endpoints,source_api_review_commit:C.peer_commit,
 source_api_review_sha256:C.peer.sha256,source_preparation_review_sha256:C.peer.sha256,source_Root_API_adoption_sha256:C.Root.sha256,
 Root_source_API_commit:C.Root_commit,Root_source_api_review_sha256:C.Root.sha256,
 source_API_roles_alias_one_exact_Root_record:false,source_API_unique_authority_count:2,source_API_roles_alias:false,
 prospective_current_source_API_required_status:C.source_API_status,prospective_current_Root_source_API_required_status:C.Root_API_status,
 source_API_current_schema:C.source_API_schema,Root_source_API_current_schema:C.Root_API_schema,
 reviewed_immediate_template:C.reviewed_donor,donor_operations:{immediate_accepted:C.reviewed_donor,accepted_checks_replayed:0},
 old_target_attempts:0,old_target_attempts_counting_scope:'This unchanged NineAlias target has no prior compiler attempt.',
 current_target_prior_attempts:0,material_source_edit_count:0,source_API_record:C.source_API,Root_readiness_record:C.Root_source_API,
 current_scope:scope,additional_FULL_dependency_pairs:2,accepted_base_dependency_pairs_unchanged:13,
 accepted_donor_dependency_pairs_unchanged:14,Adaptive_FULL_commit:C.Adaptive_FULL_commit,
 Adaptive_FULL_acceptance_sha256:sha('reference/AdaptiveThird_FULL_acceptance.json'),source_proof_status:'UNCOMPILED'});
 delete plan.current_repaired_source_attempts;
 plan.fresh_imported_audit_query='import '+C.module+'\n'+C.qualified_endpoints.map(q=>'#print axioms '+q+'\n').join('');
 plan.compile_source_files=['first_compile_contract.json','harness/compile_new_module.py','harness/endpoint_plan.json',
 'harness/execution_inputs.json','harness/import_inventory.json','independent_source_API_review.json',C.name+'.lean.txt']
 .map(p=>({path:p,...f['compile_source/'+p].pin}));
 plan.owned_stdout_decoder={...desc('owned_decoder/decode_owned_original.js'),function_name:C.decoder_function};
 plan.stdout_diagnostic.sha256=sha('print_retained_diagnostics.py');
 put('plan.json',plan);
 const op=(a,b,l)=>[a,b,l,true],count=(key,a,b)=>op(key+a,key+b,'Current '+key.trim()+' value');
 deriveNineAlias(s,d,H,'run_first_compile.py',[
 op(d['plan.json'].pin.sha256,sha('plan.json'),'Exact completed current plan'),
 op("PROTECTED_COUNT = int('38')","PROTECTED_COUNT = int('41')",'Forty-one protected original inputs'),
 count("inventory['required_dependency_modules'] == ",14,15),count("inventory['accepted_dependency_modules'] == ",14,15),
 count("inventory['prospective_total_module_closure'] == ",15,16),
 op('Actual14-pair accepted dependency inventory','Actual15-pair accepted dependency inventory','Current import description'),
 op('["P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001"], \'Exact new direct imports\'',
 '["P196.FoldedDFAMonitor.NativeRefinements.AdaptiveThirdPrefixRegister0001"], \'Exact new direct imports\'','Exact current source direct import'),
 count("review['accepted_dependencies'] == ",14,15),count("review['target_closure'] == ",15,16),count("review['required_dependencies'] == ",14,15),
 op("'p196-hosted-adaptive-third-prefix-register-0001-source-manifest-v1'","'p196-hosted-nine-alias-prefix-refinement-0001-source-manifest-v1'",'Current outer manifest schema'),
 count("len(parent_inventory['files']) == ",8,13),
 op('Eight exact published current mathematical-source custody inputs','Thirteen exact published current mathematical-source custody inputs','Exact original source directory count'),
 op(', 12036)',', 16767)','Current source snapshot and target bytes'),
 count("plan['source_bytes'] == ",12036,16767),count("official['source_bytes'] == ",12036,16767),
 count('len(new_closure) == ',15,16),count("'accepted_dependencies': ",14,15),
 op(d['plan.json'].data.status,C.plan_status,'Current source-only plan discriminator'),
 count("plan['accepted_dependencies'] == plan['required_dependencies'] == ",14,15),
 count("plan['target_closure'] == ",15,16),
 op("plan['source_api_review_sha256'] == '"+s.old_config.Root.sha256+"'",
 "plan['source_api_review_sha256'] == '"+C.peer.sha256+"'",'Genuine original peer source/API pin'),
 count("dependency_readback['accepted_dependency_modules'] == ",14,15),
 count("dependency_readback['complete_target_closure'] == ",15,16),
 op('Installed pairs equal all14 actual accepted pairs','Installed pairs equal all15 actual accepted pairs','Current installed closure description')]);
 const boundary={schema:'p196.nine_alias.current_source_only_boundary.v1',status:'SOURCE_ONLY_ALL_PREREQUISITES_BOUND',
 source:{module:C.module,namespace:C.namespace,source_commit:C.source_commit,source_prefix:C.source_prefix,source:C.source,endpoints:C.qualified_endpoints},
 source_API:C.source_API,Root_readiness:C.Root_source_API,accepted_dependencies:15,target_closure:16,
 physical_import_paths:30,restoration_paths:41,payload_locators:41,compile_protection_entries:42,official_protection_entries:64,
 checkout:C.checkout,parent_source_files:13,both_bootstrap_aliases_present:true,source_sparse_checkout_complete:true,
 inherited_parent_dependency_copies_are_history_only:true,current_active_dependencies:['Core13','Prefix7545_FULL','Adaptive12036_FULL'],
 reviewed_template:C.reviewed_donor,source_unchanged:true,source_proof_checks_replayed:0,old_operations_checks_replayed:0,
 current_target_prior_attempts:0,actual:C.actual,subject_calls:0,execution_authorized:false,activation_owner:'Root',
 full_kernel_acceptance:false,numeric_to_typed_DFA_correspondence:'PENDING',P196:'UNRESOLVED'};
 put('source_only_boundary.json',boundary);
 put('scope_and_acceptance_contract.json',{...boundary,schema:'p196.nine_alias.scope_and_acceptance.v1',
 planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:5,
 resources:C.limits,original_intake_contract:desc('original_intake_contract.json'),no_accepted_import_recompile:true,
 actual_acceptance_requires_complete_original_custody:true});
 put('metadata/source_API_selector_binding.json',{schema:'p196.nine_alias.current_API_selector_binding.v1',
 source:C.source,source_commit:C.source_commit,independent_source_API:C.source_API,Root_readiness:C.Root_source_API,
 unique_source_API_authorities:2,roles_alias:false,contracts:desc('acceptance_contracts.json'),
 dependency_guard:desc('require_actual_dependencies.py'),peer_schema:C.source_API_schema,Root_schema:C.Root_API_schema,
 peer_source_status_selector:'source_status',Root_source_status_selector:'source_status',
 peer_endpoints_selector:'ordered_endpoints',Root_endpoints_selector:'endpoints',
 current_prefix_FULL:{commit:C.Prefix_FULL_commit,record:f['reference/PersistentPrefix_FULL_acceptance.json'].pin},
 current_adaptive_FULL:{commit:C.Adaptive_FULL_commit,record:f['reference/AdaptiveThird_FULL_acceptance.json'].pin},
 historical_pending_claims_preserved:true,current_pending_imports:0,subject_calls:0});
 put('metadata/program_source_derivations.json',{schema:'p196.nine_alias.current_program_derivations.v1',
 donor:C.reviewed_donor,current_source:C.source,program_count:Object.keys(s.derivations).length,
 operations:Object.values(s.derivations).reduce((n,x)=>n+x.operation_count,0),
 substitutions:Object.values(s.derivations).reduce((n,x)=>n+x.substitutions,0),programs:s.derivations,
 source_programs_evaluated:0,old_comparisons_replayed:0});
 const dispatchKeys={plan_sha256:'plan.json',coordinator_sha256:'run_first_compile.py',source_manifest_sha256:'source_manifest.json',
 restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',requirements_sha256:'requirements.json',
 harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',
 workflow_sha256:'workflow.yml.draft',dependency_guard_sha256:'require_actual_dependencies.py',
 compile_contract_sha256:'compile_source/first_compile_contract.json',source_api_review_sha256:'compile_source/independent_source_API_review.json',
 endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',inventory_sha256:'compile_source/harness/import_inventory.json',
 accepted_import_receipt_sha256:'accepted_imports.json',checkout_payload_index_sha256:'checkout_payload_index.json',
 checkout_transport_contract_sha256:'checkout_transport_contract.json',accepted_native_cnf_verification_sha256:'reference/native_cnf_verification.json',
 accepted_import_source_inventory_sha256:'reference/accepted_source_inventory.json',dependency_binding_sha256:'dependency_binding.json',
 source_Root_API_adoption_sha256:'reference/current_Root_source_API_review.json',acceptance_contracts_sha256:'acceptance_contracts.json',
 official_wrapper_sha256:'official/run_same_object.py',official_helper_sha256:'official/replay_owned_module.py',
 stdout_producer_sha256:'print_retained_diagnostics.py',owned_decoder_source_sha256:'owned_decoder/decode_owned_original.js',
 owned_decoder_contract_sha256:'owned_decoder/binding_contract.json'};
 const bindings=Object.entries(dispatchKeys).map(([field,path])=>({field,path,identity:f[path]?.pin||null,
 binding:path==='source_manifest.json'?'RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED':'EXACT_CURRENT_SOURCE_BYTES'}));
 put('metadata/named_dispatch_fields.json',{schema:'p196.nine_alias.named_dispatch_fields.v1',source:f['run_first_compile.py'].pin,
 count:bindings.length,bindings,current_scope:scope});
 put('activation_dispatch_contract.json',{schema:'p196.nine_alias.activation_dispatch_contract.v1',dispatch_schema:plan.dispatch_schema,
 mode:plan.dispatch_mode,bindings,current_scope:scope,expected_parent:null,independent_review_sha256:null,actual_candidate:null,
 required_status:C.operations_status,branch:C.branch,workflow_path:C.workflow_path,activation_owner:'Root',
 source_only:true,execution_authorized:false,ref_mutations:0});
 put('metadata/current_construction_config.json',C);
 s.plan=plan;s.plan_key_paths=keyPaths;s.dispatch_paths=dispatchKeys;return s;
}