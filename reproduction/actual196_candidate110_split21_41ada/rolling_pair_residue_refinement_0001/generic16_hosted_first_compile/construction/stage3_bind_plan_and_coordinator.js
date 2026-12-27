function bindRollingGeneric16Plan(state,i,H) {
 const f=state.files,C=state.config,J=v=>JSON.stringify(v,null,2)+'\n',clone=x=>JSON.parse(JSON.stringify(x));
 const mapString=x=>state.replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
 function rename(x){if(typeof x==='string')return mapString(x);if(Array.isArray(x))return x.map(rename);if(x&&typeof x==='object')return Object.fromEntries(Object.entries(x).map(([k,v])=>[mapString(k),rename(v)]));return x;}
 function add(path,raw,existing=false){f[path]={raw,pin:H.pinText(raw),existing};return f[path].pin;}
 function json(path,o){return add(path,J(o));}
 function desc(path,git=true){return git?{path,...f[path].pin}:{path,bytes:f[path].pin.bytes,sha256:f[path].pin.sha256};}
 const sourceAPI={commit:C.peer_commit,record:C.peer,readback_commit:C.peer_readback,accepted_checks:1489,semantic_obligations:18,replayed:0};
 const rootAPI={commit:C.Root_commit,record:C.Root,consumer_record:JSON.parse(f['reference/current_Root_source_API_review.json'].raw).Root_consumer,accepted_checks:null,replayed:0};
 const donor={commit:C.donor_commit,prefix:C.donor_package,manifest:i['expected/source_manifest.json'].pin,
   Root_source_adoption:C.donor_Root_adoption,
   current_source_review:i['reference/accepted_DepthThree_operations_review.json'].pin,
   current_decoder_review:i['reference/accepted_DepthThree_decoder_review.json'].pin,
   Root_adoption_record:i['reference/accepted_DepthThree_Root_source_adoption.json'].pin,
   actual_independent_FULL_commit:'47734b22134971aa3b22a4f030739db4ce879046',
   actual_independent_FULL_review:i['reference/accepted_DepthThree_actual_FULL_peer.json'].pin,
   actual_Root_FULL_commit:C.donor_actual_FULL_Root,accepted_checks_replayed:0,donor_programs_executed:false};
 C.source_API=sourceAPI;C.Root_source_API=rootAPI;C.reviewed_donor=donor;
 const role=rename(JSON.parse(i['owned_decoder/role_projection.json'].raw));
 role.producer={path:'print_retained_diagnostics.py',mode:'100644',...f['print_retained_diagnostics.py'].pin};
 role.decoder={path:'owned_decoder/decode_owned_original.js',mode:'100644',...f['owned_decoder/decode_owned_original.js'].pin};
 json('owned_decoder/role_projection.json',role);
 const dec=rename(JSON.parse(i['owned_decoder/binding_contract.json'].raw));
 dec.decoder=desc('owned_decoder/decode_owned_original.js');dec.producer=desc('print_retained_diagnostics.py');
 dec.scope.source=C.source;dec.scope.endpoint_count=5;dec.scope.endpoints=C.qualified_endpoints;
 dec.accepted_donor={commit:C.donor_commit,source:i['owned_decoder/decode_owned_original.js'].pin,
   source_review:{path:'reference/accepted_DepthThree_decoder_review.json',...i['reference/accepted_DepthThree_decoder_review.json'].pin},
   operations_review:{path:'reference/accepted_DepthThree_operations_review.json',...i['reference/accepted_DepthThree_operations_review.json'].pin},
   Root_adoption:C.donor_Root_adoption,accepted_checks_replayed:0};
 dec.reviewed_immediate_template=donor;
 dec.current_role_projection=desc('owned_decoder/role_projection.json');
 dec.current_dependency_guard_sha256=f['require_actual_dependencies.py'].pin.sha256;
 json('owned_decoder/binding_contract.json',dec);
 const stdout=rename(JSON.parse(i['stdout_export_contract.json'].raw));
 stdout.producer=desc('print_retained_diagnostics.py');stdout.source={module:C.module,...C.source};
 stdout.endpoint_count=5;stdout.endpoints=C.qualified_endpoints;stdout.source_stages.endpoint_count=5;
 json('stdout_export_contract.json',stdout);
 const intake=rename(JSON.parse(i['original_intake_contract.json'].raw));
 intake.decoder=desc('owned_decoder/decode_owned_original.js');intake.producer=desc('print_retained_diagnostics.py');
 intake.source=C.source;intake.endpoint_count=5;intake.endpoints=C.qualified_endpoints;
 intake.fixed_role_projection=desc('owned_decoder/role_projection.json');
 intake.sequence=intake.sequence.map(x=>x.replace('fresh three-endpoint audit','fresh five-endpoint audit'));
 json('original_intake_contract.json',intake);
 const budget=rename(JSON.parse(i['metadata/first_attempt_budget.json'].raw));
 budget.source=C.source;budget.retained_workload={generic_register_states:16,ordered_public_endpoints:5,saved_alias_pairs:8,numeric_constructor_executed:0,physical_checks_executed:0};
 delete budget.fresh_three_endpoint_audit_timeout_seconds;budget.fresh_five_endpoint_audit_timeout_seconds=60;
 budget.rationale='One unchanged 6528-byte generic structural source preserves arbitrary-label DFA runs and language while tracking a 16-state rolling residue register. Runtime is unmeasured. The numeric candidate and constructor are not executed. One target compile, one same-object kernel replay and one fresh five-endpoint audit each have an independent 60-second bound.';
 json('metadata/first_attempt_budget.json',budget);
 const contract=rename(JSON.parse(i['compile_source/first_compile_contract.json'].raw));
 Object.assign(contract,{source_bytes:C.source.bytes,source_review_status:C.source_API_status,
   harness_sha256:f['compile_source/harness/compile_new_module.py'].pin.sha256,
   execution_inputs_sha256:f['compile_source/harness/execution_inputs.json'].pin.sha256,
   inventory_sha256:f['compile_source/harness/import_inventory.json'].pin.sha256,
   endpoint_plan_sha256:f['compile_source/harness/endpoint_plan.json'].pin.sha256,
   requirements_sha256:f['requirements.json'].pin.sha256,
   accepted_import_receipt_sha256:f['accepted_imports.json'].pin.sha256,
   endpoint_count:5,endpoints:C.qualified_endpoints,planned_fresh_endpoint_count:5,target_axiom_print_commands:5});
 json('compile_source/first_compile_contract.json',contract);
 function derive(path,extra){
   let raw=i[path].raw,original=raw;const ops=[];
   function replace(before,after,label,required=false){if(before===after)return;const count=raw.split(before).length-1;if(!count){if(required)throw Error('Missing exact new span '+path+': '+label);return;}const positions=[];let pos=0;while((pos=raw.indexOf(before,pos))!==-1){positions.push(pos);pos+=before.length;}const bp=H.pinText(raw);raw=raw.split(before).join(after);ops.push({kind:'exact_literal_substitution',label,before,after,count,utf16_offsets_before:positions,before_pin:bp,after_pin:H.pinText(raw)});}
   for(const [a,b]of state.replacements)replace(a,b,'current target name/path/source/API identity');
   for(const x of extra)replace(...x);
   let inverse=raw;for(const op of [...ops].reverse()){let change=0,positions=[];for(const off of op.utf16_offsets_before){const actual=off+change;if(inverse.slice(actual,actual+op.after.length)!==op.after)throw Error('Inverse position '+path);positions.push(actual);change+=op.after.length-op.before.length;}for(const off of positions.reverse())inverse=inverse.slice(0,off)+op.before+inverse.slice(off+op.after.length);}
   if(inverse!==original)throw Error('Inverse exactness '+path);
   const pin=add(path,raw);const d={schema:'p196.exact_current_program_derivative.v1',source_path:path,donor_commit:C.donor_commit,donor_pin:i[path].pin,current_pin:pin,operation_count:ops.length,substitutions:ops.reduce((n,r)=>n+r.count,0),operations:ops,inverse_exact:true,subject_program_evaluated:false};state.derivations[path]=d;json('derivations/'+path.replaceAll('/','__')+'.json',d);
 }
 derive('install_new_source.py',[
   [i['compile_source/first_compile_contract.json'].pin.sha256,f['compile_source/first_compile_contract.json'].pin.sha256,'current compile contract digest',true],
   ['PASS_ROLLING_PAIR_RESIDUE_MEMORY_0001_PHYSICAL_SOURCE_API',C.source_API_status,'exact current peer status',true]
 ]);
 const plan=rename(JSON.parse(i['accepted/plan.json'].raw));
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
   accepted_native_cnf_verification_sha256:'reference/native_cnf_verification.json',
   accepted_import_source_inventory_sha256:'reference/accepted_source_inventory.json',dependency_binding_sha256:'dependency_binding.json',
   acceptance_contracts_sha256:'acceptance_contracts.json',stdout_export_contract_sha256:'stdout_export_contract.json',
   first_attempt_budget_sha256:'metadata/first_attempt_budget.json',parent_source_inventory_sha256:'history/parent_source_inventory.json'
 };
 for(const[key,path]of Object.entries(keyPaths))plan[key]=f[path].pin.sha256;
 Object.assign(plan,{source_bytes:C.source.bytes,endpoint_count:5,endpoints:C.qualified_endpoints,parent_source_files:C.parent_source_files,
   checkout_payload_count:C.checkout.count,checkout_payload_bytes:C.checkout.bytes,checkout_maximum_payload_bytes:C.checkout.maximum,checkout_payload_tree:C.checkout.tree,
   required_review_status:C.operations_status,required_compile_status:C.compile_status,required_decoder_status:C.decoder_status,
   planned_fresh_endpoint_count:5,target_axiom_print_commands:5,source_API_roles_alias_one_exact_Root_record:false,
   prospective_current_source_API_required_status:C.source_API_status,
   reviewed_immediate_template:donor,donor_operations:{immediate_accepted:donor,earlier_accepted_lineage_preserved_at:'history/accepted_DepthThree_source/',accepted_checks_replayed:0},
   fresh_imported_audit_query:'import '+C.module+'\n'+C.qualified_endpoints.map(e=>'#print axioms '+e).join('\n')+'\n'});
 plan.compile_source_files=[
   'first_compile_contract.json','harness/compile_new_module.py','harness/endpoint_plan.json','harness/execution_inputs.json',
   'harness/import_inventory.json','independent_source_API_review.json',C.name+'.lean.txt'
 ].map(path=>({path,...f['compile_source/'+path].pin}));
 plan.owned_stdout_decoder={...desc('owned_decoder/decode_owned_original.js'),function_name:C.decoder_function};
 plan.stdout_diagnostic.sha256=f['print_retained_diagnostics.py'].pin.sha256;
 json('plan.json',plan);
 const oldFull='["Agent104.DFASafety.NativeRefinements.RollingPairResidueMemory0001.new_negative_chain_checked","Agent104.DFASafety.NativeRefinements.RollingPairResidueMemory0001.negative_head_rejected","Agent104.DFASafety.NativeRefinements.RollingPairResidueMemory0001.accepted_positive_requires_separation"]';
 derive('run_first_compile.py',[
   [i['accepted/plan.json'].pin.sha256,f['plan.json'].pin.sha256,'exact completed current plan digest',true],
   ['fresh three-endpoint audit','fresh five-endpoint audit','current documentation',true],
   ["review['endpoint_count'] == 3","review['endpoint_count'] == 5",'exact current review endpoint count',true],
   ["plan['endpoint_count'] == 3","plan['endpoint_count'] == 5",'exact current plan endpoint count',true],
   [oldFull,JSON.stringify(C.qualified_endpoints),'all five fixed endpoint names',true],
   ['== 2317','== 6528','exact current source bytes',true],
   [', 2317)',', 6528)','exact current source byte checks',true],
   ["len(parent_inventory['files']) == 5","len(parent_inventory['files']) == 20",'exact twenty canonical parent files',true],
   ['Five exact published current mathematical-source custody inputs','Twenty exact published current mathematical-source custody inputs','current parent directory documentation',true],
   ['the three exact endpoints','the five exact endpoints','current audit documentation',true],
   ["'target_axiom_print_commands': 3","'target_axiom_print_commands': 5",'retained target print count',true],
   ["official['fresh_endpoint_audits'] == 3","official['fresh_endpoint_audits'] == 5",'completed official endpoint count',true],
   ["'fresh_endpoint_audits': 3","'fresh_endpoint_audits': 5",'completion endpoint count',true]
 ]);
 const boundary=rename(JSON.parse(i['source_only_boundary.json'].raw));
 boundary.source={module:C.module,namespace:C.namespace,short_name:C.name,source_commit:C.source_commit,source_prefix:C.source_prefix,source:C.source,endpoints:C.qualified_endpoints};
 boundary.source_API=sourceAPI;boundary.Root_source_API=rootAPI;boundary.reviewed_template=donor;
 boundary.checkout_bytes=C.checkout.bytes;boundary.ordered_endpoint_count=5;
 boundary.generic_register_states=16;
 boundary.numeric_to_typed_DFA_correspondence='PENDING_INHERITED_GAP';
 boundary.numeric_candidate_compilation_authorized=false;
 boundary.Closed_Safe_and_original_seed_remain_explicit=true;
 json('source_only_boundary.json',boundary);
 const scope=rename(JSON.parse(i['scope_and_acceptance_contract.json'].raw));
 scope.source=C.source;scope.source_API=sourceAPI;scope.Root_source_API=rootAPI;
 scope.endpoints=C.qualified_endpoints;scope.endpoint_count=5;scope.planned_fresh_endpoint_count=5;
 scope.mathematical_scope='For arbitrary N, one supplied DFA M, every Nat pair label and every optional center, the unchanged generic source proves run erasure, full-language equivalence and rolling last-two residue correspondence. Closed M, Safe M and original seed acceptance remain explicit hypotheses for invariant lifting. The numeric candidate is not a compile target; its inherited Nat-to-typed correspondence gap remains explicit. No repair of a non-Closed language, invariant existence or P196 resolution is asserted.';
 json('scope_and_acceptance_contract.json',scope);
 const sourceMap={schema:'p196.rolling_memory.current_program_derivations.v1',donor:donor,current_source:C.source,program_count:Object.keys(state.derivations).length,operations:Object.values(state.derivations).reduce((n,r)=>n+r.operation_count,0),substitutions:Object.values(state.derivations).reduce((n,r)=>n+r.substitutions,0),programs:state.derivations,source_programs_evaluated:0,old_comparisons_replayed:0};
 json('metadata/program_source_derivations.json',sourceMap);
 state.files=f;state.config=C;state.plan=plan;state.plan_key_paths=keyPaths;
 return state;
}