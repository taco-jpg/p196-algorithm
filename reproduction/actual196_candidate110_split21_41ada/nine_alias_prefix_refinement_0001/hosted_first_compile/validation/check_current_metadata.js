function verifyNineAliasCurrent(s,d,I,H){
 const checks=[],f=s.files,C=s.config,J=p=>JSON.parse(f[p].raw),canon=x=>x===null||typeof x!=='object'?JSON.stringify(x):Array.isArray(x)?'['+x.map(canon).join(',')+']':'{'+Object.keys(x).sort().map(k=>JSON.stringify(k)+':'+canon(x[k])).join(',')+'}';
 const check=(name,actual,expected)=>checks.push({name,pass:canon(actual)===canon(expected),actual,expected});
 const truth=(name,value)=>check(name,!!value,true),pin=(p,r)=>check('pin:'+p,f[p].pin,r);
 const contains=(p,fragment,label)=>truth('operative:'+p+':'+label,f[p].raw.includes(fragment));
 pin('compile_source/'+C.name+'.lean.txt',I.source.pin);pin('compile_source/independent_source_API_review.json',I.peer_API.pin);
 pin('reference/current_Root_source_API_review.json',I.Root_readiness.pin);
 pin('reference/PersistentPrefix_FULL_acceptance.json',I.Prefix_FULL.pin);
 pin('reference/AdaptiveThird_FULL_acceptance.json',I.Adaptive_FULL.pin);
 const inv=J('compile_source/harness/import_inventory.json'),si=J('reference/accepted_source_inventory.json'),
 ai=J('accepted_imports.json'),req=J('requirements.json'),ex=J('compile_source/harness/execution_inputs.json'),
 co=J('acceptance_contracts.json'),dep=J('dependency_binding.json'),plan=J('plan.json'),contract=J('compile_source/first_compile_contract.json'),
 ep=J('compile_source/harness/endpoint_plan.json'),shape=J('expected_official_protection_shape.json'),ix=J('checkout_payload_index.json');
 const currentMeta={module:C.module,source_sha256:C.source.sha256,source_bytes:C.source.bytes};
 for(const p of ['reference/accepted_source_inventory.json','compile_source/harness/import_inventory.json','compile_source/harness/execution_inputs.json','dependency_binding.json','plan.json','compile_source/first_compile_contract.json'])
 for(const[a,v]of Object.entries(currentMeta))check('current_target:'+p+':'+a,J(p)[a],v);
 const nmap={
 'reference/accepted_source_inventory.json':{accepted_import_module_count:15,pending_import_module_count:0,target_closure_module_count:16},
 'compile_source/harness/import_inventory.json':{accepted_dependency_modules:15,required_dependency_modules:15,pending_full_dependency_modules:0,prospective_total_module_closure:16},
 'accepted_imports.json':{accepted_dependency_modules:15,target_closure_modules:16},
 'requirements.json':{status:C.requirements_status,accepted_dependencies:15,target_closure:16,required_paths:41,distinct_payloads:41,source_api_review_pending:false},
 'compile_source/harness/execution_inputs.json':{dependency_count:15,complete_closure_count:16,source_api_review_pending:false},
 'dependency_binding.json':{status:C.dependency_binding_status,accepted_dependencies:15,target_closure:16,protected_paths:41,distinct_payloads:41,source_API_authority_count:2,source_API_roles_alias:false},
 'plan.json':{status:C.plan_status,accepted_dependencies:15,required_dependencies:15,pending_full_dependencies:0,target_closure:16,physical_import_paths:30,protected_paths:41,distinct_payloads:41,
 prospective_compile_protection_entries:42,prospective_official_protection_entries:64,parent_source_files:13,current_target_prior_attempts:0,old_target_attempts:0,
 endpoint_count:5,source_API_unique_authority_count:2,source_API_roles_alias:false,source_API_roles_alias_one_exact_Root_record:false,execution_authorized:false},
 'compile_source/first_compile_contract.json':{status:C.plan_status,accepted_dependencies:15,target_closure:16,protected_paths:41,prospective_compile_protection_entries:42,prospective_official_protection_entries:64,endpoint_count:5,single_source_API_authority:false},
 'expected_official_protection_shape.json':{original_fixed_count:41,newly_bound_count:23,expected_complete_count:64},
 'checkout_payload_index.json':{entry_count:26,total_payload_bytes:2042373,maximum_payload_bytes:800836},
 'source_only_boundary.json':{accepted_dependencies:15,target_closure:16,physical_import_paths:30,restoration_paths:41,payload_locators:41,compile_protection_entries:42,official_protection_entries:64,parent_source_files:13,current_target_prior_attempts:0,execution_authorized:false}};
 for(const[p,fields]of Object.entries(nmap))for(const[a,v]of Object.entries(fields))check('discriminator:'+p+':'+a,J(p)[a],v);
 check('direct_import:source_inventory',si.direct_p196_imports,C.direct_imports);check('direct_import:harness_inventory',inv.direct_p196_imports,C.direct_imports);
 check('inventory:modules_binding',inv.modules,si.modules);check('inventory:row_count',inv.modules.length,15);
 for(let i=0;i<14;i++)check('retained_current_donor_pair:'+i,inv.modules[i],d['reference/accepted_source_inventory.json'].data.modules[i]);
 const a=inv.modules.at(-1),af=I.Adaptive_FULL.data;
 for(const[field,expected]of Object.entries({module:af.module,direct_p196_imports:['P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001'],
 source_bytes:af.source_bytes,source_sha256:af.source_sha256,source_git_blob:af.source_git_blob,
 object_bytes:af.object_bytes,object_sha256:af.object_sha256,object_git_blob:af.object_git_blob}))check('additional_Adaptive_pair:'+field,a[field],expected);
 const agg=new Map(I.inventory30.data.modules.map(x=>[x.module,x]));
 for(const r of inv.modules){const expected=agg.get(r.module);truth('current_inventory_row:'+r.module,!!expected);
 for(const role of ['source','object']){check('current_inventory_pin:'+r.module+':'+role+':bytes',r[role+'_bytes'],expected[role].bytes);
 check('current_inventory_pin:'+r.module+':'+role+':sha256',r[role+'_sha256'],expected[role].sha256);}
 check('current_inventory_direct_imports:'+r.module,r.direct_p196_imports,expected.direct_imports);}
 const ROOT='/workspace/scratch/41adaf5a294f/',accepted=inv.modules.flatMap(r=>['source','object'].map(role=>({path:ROOT+r[role],bytes:r[role+'_bytes'],sha256:r[role+'_sha256']})));
 check('accepted_import_receipt:all30pairs',ai.protected_files,accepted);check('accepted_import_receipt:unique30',new Set(accepted.map(r=>r.path)).size,30);
 const expected=[...accepted,...d['requirements.json'].data.destinations.filter(r=>r.path.includes('/toolchain/')).map(({path,sha256,bytes})=>({path,sha256,bytes})),
 ...s.source_evidence.map(([r,p])=>({path:ROOT+C.runtime+'/'+r,sha256:f[p].pin.sha256,bytes:f[p].pin.bytes}))];
 const expectedMap=new Map(expected.map(r=>[r.path,r]));
 check('requirements:exact_union_size',expected.length,41);check('requirements:unique_paths',new Set(req.destinations.map(r=>r.path)).size,41);
 for(const r of req.destinations){check('restoration_row:'+r.path,{path:r.path,sha256:r.sha256,bytes:r.bytes},expectedMap.get(r.path));
 check('restoration_content_key:'+r.path,r.content_key,r.sha256);
 const item=req.contents[r.content_key];truth('restoration_locator_present:'+r.path,!!item);
 check('restoration_locator_pin:'+r.path,{sha256:item?.sha256,bytes:item?.bytes},{sha256:r.sha256,bytes:r.bytes});}
 const flat=rows=>Object.fromEntries(rows.map(r=>[r.path,{sha256:r.sha256,bytes:r.bytes}]));
 check('compile_protections:exact_union',flat(ex.protected_files),flat(expected));
 check('official_fixed_protections:exact_union',flat(shape.original_fixed_files),flat(expected));
 check('official_fixed_protections:pathlist',shape.original_fixed_paths,ex.protected_files.map(r=>r.path));
 check('requirements:all_distinct_contents',Object.keys(req.contents).length,41);
 check('requirements:required_bytes',req.required_bytes,req.destinations.reduce((n,r)=>n+r.bytes,0));
 check('requirements:unique_bytes',req.unique_bytes,Object.values(req.contents).reduce((n,r)=>n+r.bytes,0));
 check('requirements:unchanged_artifacts',req.artifacts,d['requirements.json'].data.artifacts);
 check('requirements:unchanged_runtime',req.runtime,d['requirements.json'].data.runtime);
 const oldReq=d['requirements.json'].data;
 const preserved=oldReq.destinations.filter(r=>accepted.some(q=>q.path===r.path)||r.path.includes('/toolchain/'));
 for(const r of preserved)check('retained_locator:'+r.path,req.contents[r.content_key],oldReq.contents[r.content_key]);
 const gitRows=Object.values(req.contents).filter(r=>r.kind==='git_blob').map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 check('checkout:exact_git_inputs',ix.entries,gitRows);
 for(const r of ix.entries)check('checkout:exact_alias:'+r.sha256,f['checkout_payloads/'+r.sha256].pin,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 check('checkout:entry_count',ix.entries.length,26);check('checkout:sum',ix.entries.reduce((n,r)=>n+r.bytes,0),2042373);
 check('checkout:plan_tree',plan.checkout_payload_tree,ix.git_tree);check('checkout:transport_tree',J('checkout_transport_contract.json').checkout.git_tree,ix.git_tree);
 check('checkout:transport_count',J('checkout_transport_contract.json').checkout.unique_payloads,26);
 check('checkout:transport_body_count',J('checkout_transport_contract.json').current_records.payloads,41);
 check('no_target_object_restored',req.destinations.some(r=>r.path.endsWith('/'+C.name+'.olean')),false);
 for(const [key,p]of Object.entries(s.plan_key_paths))check('plan_digest:'+key,plan[key],f[p].pin.sha256);
 for(const row of plan.compile_source_files)check('compile_source_descriptor:'+row.path,row,{path:row.path,...f['compile_source/'+row.path].pin});
 check('compile_source_descriptor_count',plan.compile_source_files.length,7);
 for(const [key,p]of [['harness_sha256','compile_source/harness/compile_new_module.py'],['execution_inputs_sha256','compile_source/harness/execution_inputs.json'],
 ['inventory_sha256','compile_source/harness/import_inventory.json'],['endpoint_plan_sha256','compile_source/harness/endpoint_plan.json'],
 ['requirements_sha256','requirements.json'],['accepted_import_receipt_sha256','accepted_imports.json']])check('compile_contract_digest:'+key,contract[key],f[p].pin.sha256);
 check('source_peer_contract_pin',co.source_api.actual_review,{path:'compile_source/independent_source_API_review.json',bytes:C.peer.bytes,sha256:C.peer.sha256});
 check('Root_readiness_contract_pin',co.Root_source_api.actual_review,{path:'reference/current_Root_source_API_review.json',bytes:C.Root.bytes,sha256:C.Root.sha256});
 for(const [kind,actual]of [['source_api',I.peer_API.data],['Root_source_api',I.Root_readiness.data],['Prefix_FULL',I.Prefix_FULL.data],['Adaptive_FULL',I.Adaptive_FULL.data]])
 for(const [key,value]of Object.entries(co[kind].required_fields))check('actual_schema_field:'+kind+':'+key,actual[key],value);
 check('distinct_authority_contract',co.single_source_API_authority,{authority_count:2,aliases_one_exact_record:false,second_reviewer_claimed:true});
 check('source_API:peer_commit',plan.source_api_review_commit,C.peer_commit);check('source_API:Root_commit',plan.Root_source_API_commit,C.Root_commit);
 check('source_API:peer_hash',plan.source_api_review_sha256,C.peer.sha256);check('source_API:Root_hash',plan.Root_source_api_review_sha256,C.Root.sha256);
 check('source_API:dispatch_Root_hash',plan.source_Root_API_adoption_sha256,C.Root.sha256);
 const parent=J('history/parent_source_inventory.json');check('parent_inventory:exact_current',parent,I.parent_inventory);
 check('parent_inventory:commit',parent.commit,plan.compile_preparation_commit);check('parent_inventory:prefix',parent.prefix,plan.parent_source_prefix);
 check('parent_inventory:count',parent.files.length,13);
 for(const row of parent.files)check('prepared_source_alias:'+row.path,f['prepared_source/'+row.path].pin,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
 const wf=f['workflow.yml.draft'].raw;
 truth('workflow:sparse_package',wf.includes('            '+C.package+'\n'));
 truth('workflow:sparse_exact_parent',wf.includes('            '+C.source_prefix+'\n'));
 truth('workflow:no_donor_source_directory',!wf.includes(s.old_config.source_prefix));
 truth('workflow:branch',wf.includes('branches: ['+C.branch+']'));
 truth('workflow:read_only_permissions',wf.includes('  contents: read\n  actions: read'));
 for(const helper of ['download_bootstrap_artifacts.py','restore_runtime_portable.py']){
 check('bootstrap_root_alias:'+helper,f[helper].pin,d[helper].pin);check('bootstrap_nested_alias:'+helper,f['helpers/'+helper].pin,f[helper].pin);}
 for(const [p,field]of [['plan.json','endpoints'],['compile_source/first_compile_contract.json','endpoints'],
 ['owned_decoder/binding_contract.json','scope'],['original_intake_contract.json','endpoints'],['stdout_export_contract.json','endpoints']])
 check('endpoints:'+p,field==='scope'?J(p).scope.endpoints:J(p)[field],C.qualified_endpoints);
 check('endpoint_plan:ordered_names',ep.endpoints.map(r=>r.qualified_name),C.qualified_endpoints);
 check('fresh_query:exact',plan.fresh_imported_audit_query,'import '+C.module+'\n'+C.qualified_endpoints.map(q=>'#print axioms '+q+'\n').join(''));
 for(const[a,v]of Object.entries({first_timeout_seconds:120,same_object_kernel_timeout_seconds:120,fresh_imported_axiom_audit_timeout_seconds:60,
 scheduled_proof_stage_budget_seconds:300,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
 planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:5,
 target_axiom_print_commands:5,new_target_axiom_print_commands_added:0,target_source_modified_for_audit:false}))check('plan_resource_and_budget:'+a,plan[a],v);
 for(const a of ['actual_source_commit','actual_run_id','actual_job_id','actual_compile_receipt','actual_object','actual_kernel_receipt','actual_axiom_receipt'])
 check('current_actual_unbound:'+a,plan[a],null);
 for(const a of ['compiler_calls','checker_calls','decoder_calls','original_requests','workflow_activations','ref_mutations'])check('no_execution:'+a,plan[a],0);
 const h='compile_source/harness/compile_new_module.py',r='restore_inputs.py',g='require_actual_dependencies.py',w='official/run_same_object.py',c='run_first_compile.py',ins='install_new_source.py';
 contains(h,'if sha(rp)!="'+f['accepted_imports.json'].pin.sha256+'"','current operative receipt hash');
 contains(h,'if len(rows)!=30 or len({row["path"] for row in rows})!=30','thirty exact import paths');
 contains(h,'if len(rows)!=41 or len({row["path"] for row in rows})!=41','forty-one exact inputs');
 contains(h,'if sha(extra_path)!="'+f['compile_source/harness/execution_inputs.json'].pin.sha256+'"','current operative protection hash');
 contains(h,'data["accepted_dependency_modules"]!=15 or data["target_closure_modules"]!=16','current accepted counts');
 contains(r,"requirements['status'] == '"+C.requirements_status+"' and\n         requirements['source_api_review_pending'] is False",'one exact current restoration discriminator');
 contains(r,"requirements['accepted_dependencies'] == 15 and requirements['target_closure'] == 16",'current restoration import counts');
 contains(r,"len(rows) == len({x['path'] for x in rows}) == int('41') and len(contents) == int('41')",'current restoration cardinalities');
 contains(r,"REQUIREMENTS_SHA = '"+f['requirements.json'].pin.sha256+"'",'operative requirements digest');
 contains(r,"CHECKOUT_INDEX_SHA = '"+f['checkout_payload_index.json'].pin.sha256+"'",'operative checkout digest');
 contains(r,"CHECKOUT_TREE = '"+ix.git_tree+"'",'operative checkout tree');
 contains(g,"source_review['schema'] == '"+C.source_API_schema+"'",'actual independent peer schema');
 contains(g,"source_review['source_status'] == 'UNCOMPILED' and source_review['compiled'] is False",'actual peer uncompiled fields');
 contains(g,"root_review['schema'] == '"+C.Root_API_schema+"'",'actual Root readiness schema');
 contains(g,"root_review['status'] == '"+C.Root_API_status+"'",'actual Root readiness status');
 contains(g,"root_review['accepted_imports'] == 15 and root_review['pending_full_imports'] == 0",'resolved imports from Root');
 contains(g,"root_review['total_closure'] == 16 and root_review['physical_source_object_paths'] == 30",'Root closure counts');
 contains(g,"binding['source_API_authority_count'] == 2 and binding['source_API_roles_alias'] is False",'distinct authorities');
 contains(g,"adaptive_full['schema'] == '"+I.Adaptive_FULL.data.schema+"'",'actual Adaptive FULL schema');
 contains(g,"adaptive_full['status'] == '"+I.Adaptive_FULL.data.status+"'",'actual Adaptive FULL status');
 contains(g,"prefix_full['schema'] == '"+I.Prefix_FULL.data.schema+"'",'unchanged Prefix FULL schema');
 contains(g,"prefix_full['status'] == 'FULL' and prefix_full['full_kernel_acceptance'] is True",'exact Prefix FULL status');
 contains(g,"['P196.FoldedDFAMonitor.NativeRefinements.AdaptiveThirdPrefixRegister0001'],\n         'Exact fifteen accepted imports",'current direct import');
 contains(g,"'protected_paths': 41",'dependency readback count');
 contains(ins,"contract['status']=='"+C.plan_status+"'",'current compile status');
 contains(ins,"contract['source_review_status']=='"+C.source_API_status+"'",'current peer source status');
 contains(ins,"contract['protected_paths']==41",'current protection count');
 contains(ins,f['compile_source/first_compile_contract.json'].pin.sha256,'operative contract digest');
 contains(c,"PLAN_SHA = '"+f['plan.json'].pin.sha256+"'",'operative plan digest');
 contains(c,"len(parent_inventory['files']) == 13",'actual thirteen source files');
 contains(c,'["'+C.direct_imports[0]+'"], \'Exact new direct imports\'','actual direct target import');
 contains(c,"plan['source_api_review_sha256'] == '"+C.peer.sha256+"'",'actual original peer digest');
 contains(c,"plan['source_bytes'] == 16767",'actual target byte count');
 contains(c,"plan['status'] == '"+C.plan_status+"'",'current exact plan status');
 contains(c,"re.fullmatch('[0-9a-f]{40}', head)",'Git identifier width unchanged');
 contains(w,'SOURCE_BYTES = 16767','current target bytes');
 contains(w,JSON.stringify(C.endpoints).replaceAll(',', ', '),'five ordered endpoint names');
 contains(w,"len(before) == int('64')",'current official protection count');
 contains(w,"len(original) == int('42')",'current compile protection count');
 contains(w,"len(closure) == 16",'current complete closure');
 contains(w,'fresh_endpoint_audits=5','exact invocation endpoint counter');
 contains(w,"'fresh_endpoint_audits': 5",'exact official report endpoint counter');
 check('official_helper:unchanged',f['official/replay_owned_module.py'].pin,d['official/replay_owned_module.py'].pin);
 const roles=J('owned_decoder/role_projection.json'),bc=J('owned_decoder/binding_contract.json'),out=J('stdout_export_contract.json'),intake=J('original_intake_contract.json');
 check('decoder_roles:count',roles.roles.length,37);check('decoder_roles:unique',new Set(roles.roles.map(r=>r.role)).size,37);
 check('decoder_roles:unique_paths',new Set(roles.roles.map(r=>r.canonical_expected_path)).size,37);
 for(const row of roles.roles){
 const dr=bc.roles[row.index],pr=out.roles[row.index];
 check('decoder_role_binding:'+row.role,dr,{role:row.role,javascript_path_expression:row.javascript_expression});
 check('producer_role_binding:'+row.role,pr,{role:row.role,python_path_expression:row.python_expression,python_root:row.python_root});
 contains('owned_decoder/decode_owned_original.js',"['"+row.role+"',"+row.javascript_expression+"]",'literal role '+row.role);
 contains('print_retained_diagnostics.py',"('"+row.role+"', "+row.python_expression+', '+row.python_root+')','literal role '+row.role);
 const m=row.javascript_expression.match(/^([A-Z]+)\+'([^']*)'$/);truth('role_expression_simple:'+row.role,!!m);
 if(m)check('role_canonical_path:'+row.role,roles.variables[m[1]]+m[2],row.canonical_expected_path);
 }
 for(const p of ['owned_decoder/binding_contract.json','original_intake_contract.json','stdout_export_contract.json'])
 for(const [key,v]of Object.entries({role_count:37,maximum_file_bytes:4194304,maximum_total_bytes:16777216,maximum_original_utf8_bytes:67108864,chunk_bytes:3072}))
 check('decoder_limits:'+p+':'+key,J(p)[key],v);
 check('decoder_function',bc.function_name,C.decoder_function);check('protocol',bc.protocol,C.protocol);
 check('intake_original_budget',intake.original_log_request_budget,1);check('intake_decoder_budget',intake.decoder_invocation_budget,1);
 check('intake_archive_budget',intake.archive_read_budget,0);check('intake_future_original',intake.raw_log,null);
 truth('intake_five_endpoint_prose',intake.sequence[5].includes('five-endpoint'));
 for(const p of ['owned_decoder/binding_contract.json','original_intake_contract.json'])for(const field of ['actual_source_commit','actual_run_id','actual_job_id','actual_attempt'])check('actual_decoder_binding_null:'+p+':'+field,J(p)[field],null);
 for(const [p,record]of Object.entries(s.derivations)){check('derivation_current_identity:'+p,record.current_pin,f[p].pin);
 check('derivation_source_identity:'+p,record.donor_pin,d[p].pin);check('derivation_inverse_already_recorded:'+p,record.inverse_exact,true);
 check('derivation_no_subject_evaluation:'+p,record.subject_program_evaluated,false);}
 check('ten_current_program_derivatives',Object.keys(s.derivations).length,10);
 check('current_dispatch_count',J('metadata/named_dispatch_fields.json').bindings.length,27);
 for(const row of J('metadata/named_dispatch_fields.json').bindings)if(row.path!=='source_manifest.json')check('dispatch_pin:'+row.field,row.identity,f[row.path].pin);
 return {schema:'p196.nine_alias.current_static_comparisons.v1',status:checks.every(r=>r.pass)?'PASS':'FAILED',
 comparison_count:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,checks,
 scope:'Current inert metadata and literal consumers only; no source/API theorem replay or subject execution.',
 subject_calls:0,old_validator_replays:0};
}