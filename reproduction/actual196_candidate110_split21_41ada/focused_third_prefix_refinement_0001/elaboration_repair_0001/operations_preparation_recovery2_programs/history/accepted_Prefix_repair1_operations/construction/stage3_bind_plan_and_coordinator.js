function bindPersistentPrefixRepair1Plan(state,d,H) {
 const f=state.files,C=state.config,J=v=>JSON.stringify(v,null,2)+'\n';
 const mapString=x=>state.replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
 function rename(x){if(typeof x==='string')return mapString(x);if(Array.isArray(x))return x.map(rename);if(x&&typeof x==='object')return Object.fromEntries(Object.entries(x).map(([k,v])=>[mapString(k),rename(v)]));return x;}
 function add(path,raw,existing=false){f[path]={raw,pin:H.pinText(raw),existing};return f[path].pin;}
 function json(path,v){return add(path,J(v));}
 function desc(path){return{path,...f[path].pin};}
 const sourceAPI={commit:C.peer_commit,record:C.peer,readback_commit:C.peer_readback,selector:'$',current_obligations_adopted:92,replayed:0};
 const rootAPI={commit:C.Root_commit,path:C.Root_API_path,record:C.Root,Root_bindings_adopted:43,replayed:0};
 const donor={commit:C.donor_commit,prefix:C.donor_package,manifest:d['source_manifest.json'].pin,Root_operations_acceptance:C.donor_Root_adoption,
  original_operations_request:d['review_request.json'].pin,original_decoder_request:d['owned_decoder/review_request.json'].pin,
  full_source_package_preserved:'history/accepted_original_Prefix_operations/',old_checks_replayed:0,donor_programs_evaluated:false};
 C.source_API=sourceAPI;C.Root_source_API=rootAPI;C.reviewed_donor=donor;
 const role=rename(JSON.parse(d['owned_decoder/role_projection.json'].raw));
 role.producer=desc('print_retained_diagnostics.py');role.decoder=desc('owned_decoder/decode_owned_original.js');
 json('owned_decoder/role_projection.json',role);
 const dec=rename(JSON.parse(d['owned_decoder/binding_contract.json'].raw));
 dec.decoder=desc('owned_decoder/decode_owned_original.js');dec.producer=desc('print_retained_diagnostics.py');
 dec.scope.source=C.source;
 dec.accepted_donor={commit:C.donor_commit,source:d['owned_decoder/decode_owned_original.js'].pin,producer:d['print_retained_diagnostics.py'].pin,Root_adoption:C.donor_Root_adoption,accepted_checks_replayed:0};
 dec.reviewed_immediate_template=donor;
 dec.current_role_projection=desc('owned_decoder/role_projection.json');
 dec.current_dependency_guard_sha256=f['require_actual_dependencies.py'].pin.sha256;
 dec.closed_prior_attempt={actual:C.old_actual,counters:C.original_and_decoder_closed,failure_record:C.failure_record,reopen_authorized:false};
 json('owned_decoder/binding_contract.json',dec);
 const stdout=rename(JSON.parse(d['stdout_export_contract.json'].raw));
 stdout.producer=desc('print_retained_diagnostics.py');stdout.source={module:C.module,...C.source};
 json('stdout_export_contract.json',stdout);
 const intake=rename(JSON.parse(d['original_intake_contract.json'].raw));
 intake.decoder=desc('owned_decoder/decode_owned_original.js');intake.producer=desc('print_retained_diagnostics.py');
 intake.source=C.source;intake.fixed_role_projection=desc('owned_decoder/role_projection.json');
 intake.closed_prior_attempt={actual:C.old_actual,counters:C.original_and_decoder_closed,reopen_authorized:false};
 json('original_intake_contract.json',intake);
 const budget=rename(JSON.parse(d['metadata/first_attempt_budget.json'].raw));
 budget.source=C.source;budget.rationale='The current 7545-byte source changes two rejected elaboration sites while preserving all declarations, definitions and finite instance fields. The original failed run is permanently closed. Current-source timing is unmeasured. One target compile has a 120-second bound, same-object kernel replay 120 seconds, and one fresh five-endpoint audit 60 seconds; memory, thread, stack and fatal-warning controls are unchanged.';
 budget.closed_prior_attempt={actual:C.old_actual,counters:C.original_and_decoder_closed,failure_record:C.failure_record};budget.actual_duration=null;
 json('metadata/first_attempt_budget.json',budget);
 const contract=rename(JSON.parse(d['compile_source/first_compile_contract.json'].raw));
 Object.assign(contract,{source_bytes:C.source.bytes,source_review_target_selector:'$',source_review_status:C.source_API_status,Root_source_API_required_status:C.Root_API_status,
  harness_sha256:f['compile_source/harness/compile_new_module.py'].pin.sha256,
  execution_inputs_sha256:f['compile_source/harness/execution_inputs.json'].pin.sha256,
  inventory_sha256:f['compile_source/harness/import_inventory.json'].pin.sha256,
  endpoint_plan_sha256:f['compile_source/harness/endpoint_plan.json'].pin.sha256,
  requirements_sha256:f['requirements.json'].pin.sha256,
  accepted_import_receipt_sha256:f['accepted_imports.json'].pin.sha256});
 json('compile_source/first_compile_contract.json',contract);
 function derive(path,extra) {
  let raw=d[path].raw;const original=raw,ops=[];
  function replace(before,after,label,required=false){if(before===after)return;const count=raw.split(before).length-1;if(!count){if(required)throw Error('Missing exact derivative span '+path+': '+label);return;}
   const bp=H.pinText(raw),positions=[];let pos=0;while((pos=raw.indexOf(before,pos))!==-1){positions.push(pos);pos+=before.length;}raw=raw.split(before).join(after);ops.push({kind:'exact_literal_substitution',label,before,after,count,utf16_offsets_before:positions,before_pin:bp,after_pin:H.pinText(raw)});}
  for(const [a,b]of state.replacements)replace(a,b,'current repair1 source, API, path or stage identity');for(const op of extra)replace(...op);
  let inv=raw;for(const op of [...ops].reverse()){let delta=0;const positions=[];for(const off of op.utf16_offsets_before){const at=off+delta;if(inv.slice(at,at+op.after.length)!==op.after)throw Error('Inverse position differs '+path);positions.push(at);delta+=op.after.length-op.before.length;}for(const at of positions.reverse())inv=inv.slice(0,at)+op.before+inv.slice(at+op.after.length);}
  if(inv!==original)throw Error('Exact inverse mismatch '+path);
  const pin=add(path,raw),rec={schema:'p196.exact_current_program_derivative.v1',source_path:path,donor_commit:C.donor_commit,donor_pin:d[path].pin,current_pin:pin,operation_count:ops.length,substitutions:ops.reduce((n,x)=>n+x.count,0),operations:ops,inverse_exact:true,subject_program_evaluated:false};
  state.derivations[path]=rec;json('derivations/'+path.replaceAll('/','__')+'.json',rec);
 }
 derive('install_new_source.py',[
  [d['compile_source/first_compile_contract.json'].pin.sha256,f['compile_source/first_compile_contract.json'].pin.sha256,'current exact compile contract',true]
 ]);
 const plan=rename(JSON.parse(d['plan.json'].raw));
 const keyPaths={
  restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',requirements_sha256:'requirements.json',
  harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',
  workflow_sha256:'workflow.yml.draft',dependency_guard_sha256:'require_actual_dependencies.py',
  compile_contract_sha256:'compile_source/first_compile_contract.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',
  inventory_sha256:'compile_source/harness/import_inventory.json',accepted_import_receipt_sha256:'accepted_imports.json',
  checkout_payload_index_sha256:'checkout_payload_index.json',checkout_transport_contract_sha256:'checkout_transport_contract.json',
  official_wrapper_sha256:'official/run_same_object.py',official_helper_sha256:'official/replay_owned_module.py',
  stdout_producer_sha256:'print_retained_diagnostics.py',owned_decoder_source_sha256:'owned_decoder/decode_owned_original.js',
  owned_decoder_contract_sha256:'owned_decoder/binding_contract.json',expected_official_protection_shape_sha256:'expected_official_protection_shape.json',
  accepted_native_cnf_verification_sha256:'reference/native_cnf_verification.json',accepted_import_source_inventory_sha256:'reference/accepted_source_inventory.json',
  dependency_binding_sha256:'dependency_binding.json',acceptance_contracts_sha256:'acceptance_contracts.json',stdout_export_contract_sha256:'stdout_export_contract.json',
  first_attempt_budget_sha256:'metadata/first_attempt_budget.json',parent_source_inventory_sha256:'history/parent_source_inventory.json'
 };
 for(const [key,path]of Object.entries(keyPaths))plan[key]=f[path].pin.sha256;
 Object.assign(plan,{source_bytes:C.source.bytes,parent_source_files:C.parent_source_files,
  checkout_payload_count:C.checkout.count,checkout_payload_bytes:C.checkout.bytes,checkout_maximum_payload_bytes:C.checkout.maximum,checkout_payload_tree:C.checkout.tree,
  required_review_status:C.operations_status,required_compile_status:C.compile_status,required_decoder_status:C.decoder_status,
  source_API_target_selector:'$',prospective_current_source_API_required_status:C.source_API_status,
  prospective_current_Root_source_API_required_status:C.Root_API_status,
  reviewed_immediate_template:donor,donor_operations:{immediate_accepted:donor,accepted_checks_replayed:0},
  old_target_attempts:1,prior_target_attempt:C.old_actual,prior_target_original_and_decoder:C.original_and_decoder_closed,
  current_repaired_source_attempts:0,material_source_edit_count:2,
  source_API_repair_record:sourceAPI,Root_source_API_repair_record:rootAPI});
 plan.compile_source_files=['first_compile_contract.json','harness/compile_new_module.py','harness/endpoint_plan.json','harness/execution_inputs.json','harness/import_inventory.json','independent_source_API_review.json',C.name+'.lean.txt'].map(path=>({path,...f['compile_source/'+path].pin}));
 plan.owned_stdout_decoder={...desc('owned_decoder/decode_owned_original.js'),function_name:C.decoder_function};
 plan.stdout_diagnostic.sha256=f['print_retained_diagnostics.py'].pin.sha256;
 json('plan.json',plan);
 derive('run_first_compile.py',[
  [d['plan.json'].pin.sha256,f['plan.json'].pin.sha256,'exact completed repair1 plan',true],
  ['== 7372','== '+C.source.bytes,'current repaired source scalar size',true],
  [', 7372)',', '+C.source.bytes+')','current repaired source checked byte size',true],
  ["len(parent_inventory['files']) == 5","len(parent_inventory['files']) == "+C.parent_source_files,'all eight exact source-directory files',true],
  ['Five exact published current mathematical-source custody inputs','Eight exact published current mathematical-source custody inputs','current parent custody description',true]
 ]);
 const boundary=rename(JSON.parse(d['source_only_boundary.json'].raw));
 boundary.source={module:C.module,namespace:C.namespace,short_name:C.name,source_commit:C.source_commit,source_prefix:C.source_prefix,source:C.source,endpoints:C.qualified_endpoints};
 boundary.source_API=sourceAPI;boundary.Root_source_API=rootAPI;boundary.reviewed_template=donor;
 boundary.checkout_bytes=C.checkout.bytes;boundary.source_workload_unmeasured=true;
 boundary.closed_prior_attempt={actual:C.old_actual,counters:C.original_and_decoder_closed,failure_record:C.failure_record};
 boundary.current_repaired_source_attempts=0;boundary.source_status='UNCOMPILED';
 json('source_only_boundary.json',boundary);
 const scope=rename(JSON.parse(d['scope_and_acceptance_contract.json'].raw));scope.source=C.source;scope.source_API=sourceAPI;scope.Root_source_API=rootAPI;
 delete scope.no_prior_target_execution;scope.no_prior_current_repaired_source_execution=true;
 scope.prior_failed_target_attempt=C.old_actual;scope.prior_original_decoder_archive_closed=C.original_and_decoder_closed;
 scope.material_source_edits=2;scope.mathematical_scope=JSON.parse(f['compile_source/independent_source_API_review.json'].raw).semantic_scope;
 json('scope_and_acceptance_contract.json',scope);
 json('metadata/source_API_selector_binding.json',{schema:'p196.persistent_prefix.repair1.current_API_selector_binding.v1',source:C.source,source_commit:C.source_commit,
  independent_review:sourceAPI,Root_review:rootAPI,target_selector:'$',prior_aggregate_selector:'generic_donor',prior_aggregate_is_history_only:true,
  contracts:desc('acceptance_contracts.json'),dependency_guard:desc('require_actual_dependencies.py'),source_status:'UNCOMPILED',old_source_checks_replayed:0,subject_calls:0});
 json('metadata/program_source_derivations.json',{schema:'p196.persistent_prefix.repair1.current_program_derivations.v1',donor,current_source:C.source,program_count:Object.keys(state.derivations).length,
  operations:Object.values(state.derivations).reduce((n,x)=>n+x.operation_count,0),substitutions:Object.values(state.derivations).reduce((n,x)=>n+x.substitutions,0),
  programs:state.derivations,source_programs_evaluated:0,old_comparisons_replayed:0});
 state.files=f;state.config=C;state.plan=plan;state.plan_key_paths=keyPaths;return state;
}