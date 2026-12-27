function bindGeneric16Repair1Plan(state,d,H,oldDecoderRequest){
 const f=state.files,C=state.config,O=state.old_config,J=x=>JSON.stringify(x,null,2)+'\n',v=p=>d[p].value||JSON.parse(d[p].raw);
 const mapString=x=>state.replacements.reduce((z,[a,b])=>z.split(a).join(b),x);
 function rename(x){if(typeof x==='string')return mapString(x);if(Array.isArray(x))return x.map(rename);if(x&&typeof x==='object')return Object.fromEntries(Object.entries(x).map(([k,val])=>[mapString(k),rename(val)]));return x;}
 const add=(p,raw,existing=false)=>(f[p]={raw,pin:H.pinText(raw),existing}).pin,json=(p,x)=>add(p,J(x));
 const desc=(p,git=true)=>git?{path:p,...f[p].pin}:{path:p,bytes:f[p].pin.bytes,sha256:f[p].pin.sha256};
 f['history/accepted_generic16_source/owned_decoder/review_request.json']={raw:oldDecoderRequest.raw,pin:oldDecoderRequest.pin,existing:true};
 f['donor_inputs/owned_decoder/review_request.json']={raw:oldDecoderRequest.raw,pin:oldDecoderRequest.pin,existing:true};
 const role=rename(v('owned_decoder/role_projection.json'));role.producer={path:'print_retained_diagnostics.py',mode:'100644',...f['print_retained_diagnostics.py'].pin};role.decoder={path:'owned_decoder/decode_owned_original.js',mode:'100644',...f['owned_decoder/decode_owned_original.js'].pin};json('owned_decoder/role_projection.json',role);
 const dec=rename(v('owned_decoder/binding_contract.json'));dec.decoder=desc('owned_decoder/decode_owned_original.js');dec.producer=desc('print_retained_diagnostics.py');dec.scope.source=C.source;
 dec.accepted_donor={commit:C.donor_commit,source:d['owned_decoder/decode_owned_original.js'].pin,source_review:desc('reference/accepted_generic16_decoder_review.json'),operations_review:desc('reference/accepted_generic16_operations_review.json'),Root_adoption:C.donor_Root_adoption,accepted_checks_replayed:0};
 dec.reviewed_immediate_template=C.reviewed_donor;dec.current_role_projection=desc('owned_decoder/role_projection.json');dec.current_dependency_guard_sha256=f['require_actual_dependencies.py'].pin.sha256;
 json('owned_decoder/binding_contract.json',dec);
 const stdout=rename(v('stdout_export_contract.json'));stdout.producer=desc('print_retained_diagnostics.py');stdout.source={module:C.module,...C.source};json('stdout_export_contract.json',stdout);
 const intake=rename(v('original_intake_contract.json'));intake.decoder=desc('owned_decoder/decode_owned_original.js');intake.producer=desc('print_retained_diagnostics.py');intake.source=C.source;intake.fixed_role_projection=desc('owned_decoder/role_projection.json');
 intake.prior_failed_scope_closed={...C.prior_failed_scope,original_requests:1,decoder_invocations:1,archive_requests:0};
 json('original_intake_contract.json',intake);
 const budget=rename(v('metadata/first_attempt_budget.json'));budget.source=C.source;
 budget.rationale='The changed 6568-byte source repairs one local zero-division elaboration at acceptance_iff. All definitions, endpoint statements and other proof bodies are unchanged. The previous source failed in 0.5693226839999994 seconds without an object; this does not measure completion of the repaired proof. Compile, same-object kernel replay and one fresh five-endpoint audit retain separate 60-second limits, 8 GiB, one thread, 262144 KiB stack and fatal warnings. No profiling, search, physical check or old import proof is repeated.';
 budget.prior_failed_scope=C.prior_failed_scope;budget.actual_duration=null;
 json('metadata/first_attempt_budget.json',budget);
 const contract=rename(v('compile_source/first_compile_contract.json'));
 Object.assign(contract,{source_bytes:C.source.bytes,source_review_status:C.source_API_status,harness_sha256:f['compile_source/harness/compile_new_module.py'].pin.sha256,execution_inputs_sha256:f['compile_source/harness/execution_inputs.json'].pin.sha256,inventory_sha256:f['compile_source/harness/import_inventory.json'].pin.sha256,endpoint_plan_sha256:f['compile_source/harness/endpoint_plan.json'].pin.sha256,requirements_sha256:f['requirements.json'].pin.sha256,accepted_import_receipt_sha256:f['accepted_imports.json'].pin.sha256});
 json('compile_source/first_compile_contract.json',contract);
 function derive(path,extra){
   const original=d[path].raw;let raw=original;const operations=[];
   function replace(before,after,label,required=false){if(before===after)return;const positions=[];let at=0;while((at=raw.indexOf(before,at))!==-1){positions.push(at);at+=before.length;}if(!positions.length){if(required)throw Error('Missing required span '+path+' '+label);return;}const before_pin=H.pinText(raw);raw=raw.split(before).join(after);operations.push({kind:'exact_literal_substitution',label,before,after,count:positions.length,utf16_offsets_before:positions,before_pin,after_pin:H.pinText(raw)});}
   for(const[a,b]of state.replacements)replace(a,b,'repair1 current path, status or immutable source/API binding');for(const op of extra)replace(...op);
   let inverse=raw;for(const op of [...operations].reverse()){const positions=op.utf16_offsets_before.map((x,j)=>x+j*(op.after.length-op.before.length));for(const off of positions.reverse()){if(inverse.slice(off,off+op.after.length)!==op.after)throw Error('Inverse span mismatch '+path);inverse=inverse.slice(0,off)+op.before+inverse.slice(off+op.after.length);}}if(inverse!==original)throw Error('Inverse byte mismatch '+path);
   add(path,raw);const rec={schema:'p196.generic16.repair1.current_program_derivative.v1',source_path:path,donor_commit:C.donor_commit,donor_pin:d[path].pin,current_pin:f[path].pin,operation_count:operations.length,substitutions:operations.reduce((n,x)=>n+x.count,0),operations,inverse_exact:true,subject_program_evaluated:false};state.derivations[path]=rec;json('derivations/'+path.replaceAll('/','__')+'.json',rec);
 }
 derive('install_new_source.py',[[d['compile_source/first_compile_contract.json'].pin.sha256,f['compile_source/first_compile_contract.json'].pin.sha256,'exact current compile-contract digest',true]]);
 const plan=rename(v('plan.json'));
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
   dependency_binding_sha256:'dependency_binding.json',acceptance_contracts_sha256:'acceptance_contracts.json',
   stdout_export_contract_sha256:'stdout_export_contract.json',first_attempt_budget_sha256:'metadata/first_attempt_budget.json',
   parent_source_inventory_sha256:'history/parent_source_inventory.json'
 };
 for(const[k,p]of Object.entries(keyPaths))plan[k]=f[p].pin.sha256;
 Object.assign(plan,{source_bytes:C.source.bytes,parent_source_files:11,checkout_payload_count:C.checkout.count,checkout_payload_bytes:C.checkout.bytes,checkout_maximum_payload_bytes:C.checkout.maximum,checkout_payload_tree:C.checkout.tree,required_review_status:C.operations_status,required_compile_status:C.compile_status,required_decoder_status:C.decoder_status,prospective_current_source_API_required_status:C.source_API_status,reviewed_immediate_template:C.reviewed_donor,donor_operations:{immediate_accepted:C.reviewed_donor,earlier_accepted_lineage_preserved_at:'history/accepted_generic16_source/',accepted_checks_replayed:0},old_target_attempts:1,current_source_attempts:0,source_proof_status:'UNCOMPILED_SINGLE_SITE_ELABORATION_REPAIR',prior_failed_scope:C.prior_failed_scope});
 plan.compile_source_files=['first_compile_contract.json','harness/compile_new_module.py','harness/endpoint_plan.json','harness/execution_inputs.json','harness/import_inventory.json','independent_source_API_review.json',C.name+'.lean.txt'].map(p=>({path:p,...f['compile_source/'+p].pin}));
 plan.owned_stdout_decoder={...desc('owned_decoder/decode_owned_original.js'),function_name:C.decoder_function};plan.stdout_diagnostic.sha256=f['print_retained_diagnostics.py'].pin.sha256;
 json('plan.json',plan);
 derive('run_first_compile.py',[
   [d['plan.json'].pin.sha256,f['plan.json'].pin.sha256,'exact current completed plan digest',true],
   ['== 6528','== 6568','exact repaired source scalar gate',true],
   [', 6528)',', 6568)','exact repaired source snapshot sizes',true],
   ["len(parent_inventory['files']) == 20","len(parent_inventory['files']) == 11",'exact current eleven-file source directory',true],
   ['Twenty exact published current mathematical-source custody inputs','Eleven exact published current mathematical-source custody inputs','current source-directory description',true]
 ]);
 const boundary=rename(v('source_only_boundary.json'));boundary.source={module:C.module,namespace:C.namespace,short_name:C.name,source_commit:C.source_commit,source_prefix:C.source_prefix,source:C.source,endpoints:C.qualified_endpoints};boundary.source_API=C.source_API;boundary.Root_source_API=C.Root_source_API;boundary.reviewed_template=C.reviewed_donor;boundary.checkout_bytes=C.checkout.bytes;boundary.source_unchanged=true;boundary.source_status='UNCOMPILED_SINGLE_SITE_ELABORATION_REPAIR';boundary.source_unchanged_relative_to='CURRENT_ROOT_ACCEPTED_REPAIR1_SOURCE';boundary.changed_from_prior_failed_source=true;boundary.prior_failed_scope=C.prior_failed_scope;
 json('source_only_boundary.json',boundary);
 const scope=rename(v('scope_and_acceptance_contract.json'));scope.source=C.source;scope.source_API=C.source_API;scope.Root_source_API=C.Root_source_API;scope.source_unchanged=true;scope.source_unchanged_relative_to='CURRENT_ROOT_ACCEPTED_REPAIR1_SOURCE';scope.no_prior_target_execution=false;scope.no_prior_current_source_execution=true;scope.prior_failed_scope=C.prior_failed_scope;scope.material_source_edit='Only the failed local rfl in acceptance_iff becomes change 0 / 16 = 0; exact Nat.zero_div 16.';
 json('scope_and_acceptance_contract.json',scope);
 json('metadata/program_source_derivations.json',{schema:'p196.generic16.repair1.current_program_derivations.v1',donor:C.reviewed_donor,current_source:C.source,program_count:Object.keys(state.derivations).length,operations:Object.values(state.derivations).reduce((n,r)=>n+r.operation_count,0),substitutions:Object.values(state.derivations).reduce((n,r)=>n+r.substitutions,0),programs:state.derivations,source_programs_evaluated:0,old_comparisons_replayed:0});
 state.files=f;state.plan=plan;state.plan_key_paths=keyPaths;return state;
}