function verifyRollingGeneric16CurrentData(state,i,H) {
 const f=state.files,C=state.config,checks=[],J=v=>JSON.stringify(v),eq=(a,b)=>J(a)===J(b),parse=path=>JSON.parse(f[path].raw);
 function test(id,pass,expected,observed){checks.push({id,pass:pass===true,expected,observed});}
 function same(id,a,b){test(id,eq(a,b),b,a);}
 const plan=parse('plan.json'),req=parse('requirements.json'),inv=parse('compile_source/harness/import_inventory.json'),
   srcInv=parse('reference/accepted_source_inventory.json'),ex=parse('compile_source/harness/execution_inputs.json'),
   ep=parse('compile_source/harness/endpoint_plan.json'),shape=parse('expected_official_protection_shape.json'),
   index=parse('checkout_payload_index.json'),trans=parse('checkout_transport_contract.json'),dep=parse('dependency_binding.json'),
   contracts=parse('acceptance_contracts.json'),cc=parse('compile_source/first_compile_contract.json'),
   role=parse('owned_decoder/role_projection.json'),dec=parse('owned_decoder/binding_contract.json'),
   out=parse('stdout_export_contract.json'),intake=parse('original_intake_contract.json'),budget=parse('metadata/first_attempt_budget.json');
 const oldreq=JSON.parse(i['expected/requirements.json'].raw),oldinv=JSON.parse(i['expected/import_inventory.json'].raw);
 same('source/exact_all_bytes',f['compile_source/'+C.name+'.lean.txt'].pin,C.source);
 same('source/current_Root_pin',f['reference/current_Root_source_API_review.json'].pin,C.Root);
 same('source/current_peer_pin',f['compile_source/independent_source_API_review.json'].pin,C.peer);
 const printed=[...f['compile_source/'+C.name+'.lean.txt'].raw.matchAll(/^#print axioms (\w+)$/gm)].map(m=>C.namespace+'.'+m[1]);
 same('source/exact_printed_order',printed,C.qualified_endpoints);
 same('source/current_imports',[...f['compile_source/'+C.name+'.lean.txt'].raw.matchAll(/^import (.+)$/gm)].map(m=>m[1]),['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']);
 same('inventory/13_rows_unchanged',inv.modules,oldinv.modules);
 same('inventory/source_projection_13_rows',srcInv.modules,JSON.parse(i['reference/accepted_source_inventory.json'].raw).modules);
 same('inventory/current_module',inv.module,C.module);same('inventory/current_source_bytes',inv.source_bytes,C.source.bytes);
 same('inventory/current_source_digest',inv.source_sha256,C.source.sha256);
 same('inventory/current_source_inventory_pin',inv.source_inventory_sha256,f['reference/accepted_source_inventory.json'].pin.sha256);
 same('inventory/core_direct_import',inv.direct_p196_imports,['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']);
 same('inventory/counts',[inv.accepted_dependency_modules,inv.required_dependency_modules,inv.pending_full_dependency_modules,inv.prospective_total_module_closure],[13,13,0,14]);
 const oldby=Object.fromEntries(oldreq.destinations.map(r=>[r.path,r]));
 const by=Object.fromEntries(req.destinations.map(r=>[r.path,r]));
 let pairCount=0;for(const row of inv.modules)for(const what of ['source','object']){
   const path='/workspace/scratch/41adaf5a294f/'+row[what],r=by[path];
   same('imports/unchanged_destination/'+path,r,oldby[path]);
   same('imports/exact_locator/'+path,req.contents[r.content_key],oldreq.contents[oldby[path].content_key]);
   same('imports/current_pin/'+path,{sha256:r.sha256,bytes:r.bytes},{sha256:row[what+'_sha256'],bytes:row[what+'_bytes']});pairCount++;
 }
 same('imports/exact_physical_count',pairCount,26);
 for(const path of Object.keys(oldby).filter(p=>p.includes('/toolchain/'))){same('tools/unchanged_destination/'+path,by[path],oldby[path]);same('tools/unchanged_locator/'+path,req.contents[by[path].content_key],oldreq.contents[oldby[path].content_key]);}
 same('restore/destination_count',req.destinations.length,35);same('restore/unique_paths',Object.keys(by).length,35);
 same('restore/payload_count',Object.keys(req.contents).length,35);same('restore/declared_counts',[req.required_paths,req.distinct_payloads],[35,35]);
 same('restore/total_bytes',req.required_bytes,req.destinations.reduce((n,r)=>n+r.bytes,0));
 same('restore/unique_bytes',req.unique_bytes,Object.values(req.contents).reduce((n,r)=>n+r.bytes,0));
 same('restore/runtime_unchanged',req.runtime,oldreq.runtime);same('restore/artifacts_unchanged',req.artifacts,oldreq.artifacts);
 for(const row of req.destinations){const c=req.contents[row.content_key];same('restore/content/'+row.path,[c.sha256,c.bytes],[row.sha256,row.bytes]);}
 for(const c of Object.values(req.contents).filter(r=>r.package_path)){
   const fp=f[c.package_path];test('restore/supplied_alias/'+c.package_path,!!fp&&fp.pin.git_blob===c.blob&&fp.pin.sha256===c.sha256&&fp.pin.bytes===c.bytes,c,fp?.pin||null);
 }
 same('restore/no_target_object',req.new_target_object_in_inputs,false);
 same('execute/protected_exact_current_destinations',ex.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 same('execute/requirements_pin',ex.requirements_sha256,f['requirements.json'].pin.sha256);
 same('execute/inventory_pin',ex.import_inventory_sha256,f['compile_source/harness/import_inventory.json'].pin.sha256);
 same('execute/source_identity',[ex.source_sha256,ex.source_bytes],[C.source.sha256,C.source.bytes]);
 const indexRows=Object.values(req.contents).filter(r=>r.kind==='git_blob').map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 same('checkout/exhaustive_current_rows',index.entries,indexRows);
 same('checkout/count',[index.entry_count,index.entries.length,plan.checkout_payload_count],[20,20,20]);
 same('checkout/sum',[index.total_payload_bytes,plan.checkout_payload_bytes,trans.checkout.total_payload_bytes],[C.checkout.bytes,C.checkout.bytes,C.checkout.bytes]);
 same('checkout/max',[index.maximum_payload_bytes,plan.checkout_maximum_payload_bytes],[800836,800836]);
 same('checkout/tree',[index.git_tree,trans.checkout.git_tree,plan.checkout_payload_tree],[C.checkout.tree,C.checkout.tree,C.checkout.tree]);
 same('checkout/requirement_pin',[index.origin_requirements.sha256,index.requirements_sha256,trans.requirements.sha256],[f['requirements.json'].pin.sha256,f['requirements.json'].pin.sha256,f['requirements.json'].pin.sha256]);
 for(const row of index.entries)same('checkout/alias/'+row.sha256,f['checkout_payloads/'+row.sha256].pin,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
 same('shape/current_fixed_map',shape.original_fixed_files,ex.protected_files);
 same('shape/fixed_path_index',shape.original_fixed_paths,ex.protected_files.map(r=>r.path));
 same('shape/35_plus_23',[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[35,23,58]);
 same('shape/unique_total_paths',new Set([...shape.original_fixed_files,...shape.newly_bound_paths].map(r=>r.path)).size,58);
 for(const row of shape.newly_bound_paths)test('shape/future_binding/'+row.path,row.sha256===null&&row.bytes===null&&row.identity_binding==='BOUND_FROM_EXACT_CURRENT_FILES_BEFORE_FIRST_OFFICIAL_STAGE','runtime-only exact current binding',row);
 same('endpoints/five',ep.endpoint_count,5);same('endpoints/exact_order',ep.endpoints.map(r=>r.qualified_name),C.qualified_endpoints);
 same('endpoints/source_pin',ep.source,C.source);same('endpoints/actual_axioms_null',ep.actual_axioms,null);
 for(const row of ep.endpoints)same('endpoints/uncompiled/'+row.name,[row.compiled,row.official_audited],[false,false]);
 const pAPI=parse('compile_source/independent_source_API_review.json'),rAPI=parse('reference/current_Root_source_API_review.json');
 for(const[key,value]of Object.entries(contracts.source_api.required_fields))same('source_API/current_typed_field/'+key,pAPI[key],value);
 for(const[key,value]of Object.entries(contracts.Root_source_api.required_fields))same('Root_API/current_typed_field/'+key,rAPI[key],value);
 same('source_API/current_status',contracts.source_api.required_status,C.source_API_status);
 same('source_API/current_subject',contracts.source_api.required_subject_commit,C.source_commit);
 same('Root_API/current_subject',[rAPI.source_commit,rAPI.independent_review_commit],[C.source_commit,C.peer_commit]);
 same('Root_API/current_schema',rAPI.schema,'p196.root.register_source_API_adoption.v1');
 same('Root_API/five_endpoints',rAPI.public_endpoints,C.endpoints);
 same('Root_API/actual_object_null',rAPI.actual.object,null);
 same('Root_API/exact_peer_identity',rAPI.independent_review,C.peer);
 for(const [who,d,path]of [['peer',contracts.source_api.actual_review,'compile_source/independent_source_API_review.json'],['Root',contracts.Root_source_api.actual_review,'reference/current_Root_source_API_review.json'],['inventory',contracts.source_inventory,'reference/accepted_source_inventory.json']])
   same('contracts/current_descriptor/'+who,d,{path,bytes:f[path].pin.bytes,sha256:f[path].pin.sha256});
 same('dependency/peer_descriptor',dep.source_api_review,contracts.source_api.actual_review);
 same('dependency/Root_descriptor',dep.Root_source_api_review,contracts.Root_source_api.actual_review);
 same('dependency/current_pins',[dep.original_source_inventory_sha256,dep.runtime_inventory_sha256],[f['reference/accepted_source_inventory.json'].pin.sha256,f['compile_source/harness/import_inventory.json'].pin.sha256]);
 same('plan/current_parent',[plan.compile_preparation_commit,plan.parent_source_prefix,plan.parent_source_files],[C.source_commit,C.source_prefix,20]);
 const parent=parse('history/parent_source_inventory.json');
 same('parent/exact_twenty',[parent.commit,parent.prefix,parent.files.length],[C.source_commit,C.source_prefix,20]);
 for(const row of parent.files)same('parent/canonical_copy/'+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},f['prepared_source/'+row.path].pin);
 const workflow=f['workflow.yml.draft'].raw,sp=workflow.split('sparse-checkout: |')[1]?.split('- name:')[0]||'';
 test('workflow/exact_current_source_directory',sp.includes(C.source_prefix),C.source_prefix,sp.trim());
 test('workflow/exact_current_package',sp.includes(C.package),C.package,sp.trim());
 test('workflow/no_donor_source_directory',!sp.includes('/depth_three_alias_separation_0001/'),false,sp.includes('/depth_three_alias_separation_0001/'));
 test('workflow/exact_current_branch',workflow.includes('branches: ['+C.branch+']'),C.branch,workflow.split('\n').find(l=>l.includes('branches:')));
 test('workflow/top_level_helper_aliases',!!f['download_bootstrap_artifacts.py']&&!!f['restore_runtime_portable.py'],true,true);
 for(const path of ['download_bootstrap_artifacts.py','restore_runtime_portable.py'])same('workflow/helper_byte_identity/'+path,f[path].pin,f['helpers/'+path].pin);
 same('plan/source_identity',[plan.source_sha256,plan.source_git_blob,plan.source_bytes],[C.source.sha256,C.source.git_blob,C.source.bytes]);
 same('plan/target_counts',[plan.endpoint_count,plan.planned_fresh_endpoint_count,plan.target_axiom_print_commands],[5,5,5]);
 same('plan/endpoints',plan.endpoints,C.qualified_endpoints);
 same('plan/no_source_audit_change',[plan.target_source_modified_for_audit,plan.new_target_axiom_print_commands_added],[false,0]);
 same('plan/proof_counts',[plan.planned_new_target_compiles,plan.planned_same_object_kernel_replays,plan.planned_fresh_imported_axiom_audits],[1,1,1]);
 same('plan/resource_limits',[plan.first_timeout_seconds,plan.official_timeout_per_step,plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib,plan.warning_as_error],[60,60,8589934592,1,262144,true]);
 same('plan/fresh_query',plan.fresh_imported_audit_query,'import '+C.module+'\n'+C.qualified_endpoints.map(e=>'#print axioms '+e).join('\n')+'\n');
 for(const[key,path]of Object.entries(state.plan_key_paths))same('plan/current_digest/'+key,plan[key],f[path].pin.sha256);
 for(const row of plan.compile_source_files)same('plan/compile_source_descriptor/'+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},f['compile_source/'+row.path].pin);
 same('compile_contract/current_source',[cc.source_boundary_commit,cc.source_sha256,cc.source_bytes],[C.source_commit,C.source.sha256,C.source.bytes]);
 same('compile_contract/current_peer',[cc.source_review_status,cc.source_review_sha256],[C.source_API_status,C.peer.sha256]);
 same('compile_contract/endpoints',[cc.endpoint_count,cc.planned_fresh_endpoint_count,cc.target_axiom_print_commands],[5,5,5]);
 same('compile_contract/five_names',cc.endpoints,C.qualified_endpoints);
 for(const key of ['harness_sha256','execution_inputs_sha256','inventory_sha256','endpoint_plan_sha256','requirements_sha256','accepted_import_receipt_sha256'])same('compile_contract/current_digest/'+key,cc[key],plan[key]);
 same('decoder/role_order',role.roles.map(r=>r.role),dec.roles.map(r=>r.role));
 same('decoder/role_counts',[role.roles.length,role.role_count,dec.role_count,intake.role_count,out.role_count],[37,37,37,37,37]);
 same('decoder/future_binding',dec.actual_source_commit,null);
 same('decoder/source_identity',dec.scope.source,C.source);
 same('decoder/five_endpoint_scope',[dec.scope.endpoint_count,dec.scope.endpoints],[5,C.qualified_endpoints]);
 same('decoder/current_function',dec.function_name,C.decoder_function);
 for(const[path,obj]of [['owned_decoder/decode_owned_original.js',dec.decoder],['print_retained_diagnostics.py',dec.producer],['owned_decoder/role_projection.json',dec.current_role_projection]])
   same('decoder/current_descriptor/'+path,obj,{path,...f[path].pin});
 same('decoder/current_guard',dec.current_dependency_guard_sha256,f['require_actual_dependencies.py'].pin.sha256);
 same('decoder/unchanged_limits',[dec.maximum_original_utf8_bytes,dec.maximum_file_bytes,dec.maximum_total_bytes,dec.chunk_bytes],[67108864,4194304,16777216,3072]);
 const decoder=f['owned_decoder/decode_owned_original.js'].raw,producer=f['print_retained_diagnostics.py'].raw;
 let lastD=-1,lastP=-1;
 for(const row of role.roles){const literal="'"+row.role+"'";const di=decoder.indexOf(literal,lastD+1),pi=producer.indexOf(literal,lastP+1);
   test('roles/ordered_static/'+row.role,di>lastD&&pi>lastP&&di>=0&&pi>=0,true,{decoder_position:di,producer_position:pi});lastD=di;lastP=pi;
   test('roles/decoder_expression/'+row.role,decoder.includes(row.javascript_expression),row.javascript_expression,decoder.includes(row.javascript_expression));
   test('roles/producer_expression/'+row.role,producer.includes(row.python_expression),row.python_expression,producer.includes(row.python_expression));
 }
 same('stdout/current_source',out.source,{module:C.module,...C.source});
 same('stdout/five_endpoint_counts',[out.endpoint_count,out.source_stages.endpoint_count],[5,5]);
 same('stdout/five_order',out.endpoints,C.qualified_endpoints);
 same('intake/source_identity',intake.source,C.source);
 same('intake/current_descriptor',intake.decoder,dec.decoder);
 same('intake/Root_only',[intake.owner,intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget],['Root',1,1,0]);
 same('intake/bounded_header_limits',[intake.bounded_predecoder_metadata_gate.maximum_headers,intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each,intake.bounded_predecoder_metadata_gate.kind_key_order_independent],[2,8192,true]);
 same('budget/generic_sixteen_states',budget.retained_workload.generic_register_states,16);
 same('budget/five_endpoints',budget.retained_workload.ordered_public_endpoints,5);
 same('budget/60_each',[budget.first_compile_timeout_seconds,budget.same_object_kernel_timeout_seconds,budget.fresh_five_endpoint_audit_timeout_seconds],[60,60,60]);
 const controls={
   'require_actual_dependencies.py':["binding['source_bytes'] == plan['source_bytes'] == 6528","source_inventory['source_bytes'] == 6528",C.source_API_status,"root_review['independent_review_commit']","root_review['independent_review']['sha256']","root_review['independent_review']['git_blob']","root_review['actual']['object'] is None","source_inventory['direct_p196_imports']","len(git_rows) == 20"],
   'restore_inputs.py':["'[0-9a-f]{40}'","== "+C.checkout.bytes,"CHECKOUT_INDEX_BYTES = "+f['checkout_payload_index.json'].pin.bytes,"CHECKOUT_TREE = '"+C.checkout.tree+"'",f['requirements.json'].pin.sha256,f['checkout_payload_index.json'].pin.sha256],
   'install_new_source.py':[f['compile_source/first_compile_contract.json'].pin.sha256,C.source_API_status,C.source.sha256,"not target.exists()","protected_paths']==35"],
   'compile_source/harness/compile_new_module.py':[f['compile_source/harness/execution_inputs.json'].pin.sha256,'"-j1"','"-DwarningAsError=true"','resource.RLIMIT_AS,(8*1024**3,8*1024**3)',C.module,'reuse successful object'],
   'official/run_same_object.py':["SOURCE_BYTES = 6528","endpoint['endpoint_count'] == 5","review['endpoint_count'] == 5",'fresh_endpoint_audits=5',"'fresh_endpoint_audits': 5",C.operations_status,"len(before) == int('58')","cr['protected_inputs_before'] == original","report['complete_closure'] == closure","steps) == 2","rec['timeout_per_step'] == 60"],
   'run_first_compile.py':["PLAN_SHA = '"+f['plan.json'].pin.sha256+"'","'[0-9a-f]{40}'","review['endpoint_count'] == 5","plan['endpoint_count'] == 5","len(parent_inventory['files']) == 20",JSON.stringify(C.qualified_endpoints),"'target_axiom_print_commands': 5","official['fresh_endpoint_audits'] == 5","'fresh_endpoint_audits': 5","plan['source_bytes'] == 6528","old_import_compiles'] == plan['old_proof_replays'] == 0"]
 };
 for(const[path,strings]of Object.entries(controls))for(const value of strings)test('current_source_scalar/'+path+'/'+value,f[path].raw.includes(value),value,f[path].raw.includes(value));
 for(const[path,d]of Object.entries(state.derivations)){same('derivative/current_pin/'+path,d.current_pin,f[path].pin);same('derivative/retained_construction_inverse/'+path,d.inverse_exact,true);same('derivative/no_source_evaluation/'+path,d.subject_program_evaluated,false);}
 same('helper/entire_generic_helper_unchanged',f['official/replay_owned_module.py'].pin,i['official/replay_owned_module.py'].pin);
 const before=i['owned_decoder/decode_owned_original.js'].raw;
 const prefix=decoder.slice(0,decoder.indexOf('function '+C.decoder_function)),oldPrefix=before.slice(0,before.indexOf('function decodeDepth'));
 same('decoder/sha_helper_unchanged',H.pinText(prefix),H.pinText(oldPrefix));
 const gate=s=>s.slice(s.indexOf('  const MAX_ORIGINAL_LOG_UTF8_BYTES='),s.indexOf("  const alphabet="));
 same('decoder/full_UTF8_gate_unchanged',H.pinText(gate(decoder)),H.pinText(gate(before)));
 const enc=s=>s.slice(s.indexOf("  const alphabet="),s.indexOf("  const ROOT="));
 same('decoder/base64_helpers_unchanged',H.pinText(enc(decoder)),H.pinText(enc(before)));
 const suffix=s=>s.slice(s.indexOf("  function "),s.indexOf("  const ROOT="));
 same('decoder/inner_base64_bodies_unchanged',H.pinText(suffix(decoder)),H.pinText(suffix(before)));
 for(const row of state.named_bindings){if(row.path==='source_manifest.json'){same('dispatch/self_hash_explicitly_runtime_bound',row.identity,null);continue;}same('dispatch/current_descriptor/'+row.field,row.identity,f[row.path].pin);}
 for(const path of ['plan.json','source_only_boundary.json','owned_decoder/binding_contract.json','original_intake_contract.json']){
   const o=parse(path);for(const key of ['actual_source_commit','actual_run_id','actual_job_id'])if(key in o)same('actual_null/'+path+'/'+key,o[key],null);
   same('execution_not_authorized/'+path,o.execution_authorized,false);
 }
 return {schema:'p196.rolling_memory.current_source_data_checks.v1',checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,subject_calls:0,compiler_calls:0,decoder_calls:0,old_checks_replayed:0};
}