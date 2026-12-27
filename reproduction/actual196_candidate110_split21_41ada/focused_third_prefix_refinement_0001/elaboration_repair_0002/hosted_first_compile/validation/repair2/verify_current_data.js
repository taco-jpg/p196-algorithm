function verifyRepair2CurrentData(s,d,I,H){
 const f=s.files,P=s.plan,C=s.config,checks=[],coverage=[];const J=x=>JSON.stringify(x),get=p=>JSON.parse(f[p].raw);
 const eq=(id,a,b,evidence)=>{const pass=J(a)===J(b);checks.push({id,status:pass?'PASS':'FAIL',actual:a,expected:b,evidence});return pass;};
 const yes=(id,v,evidence)=>eq(id,!!v,true,evidence);
 const has=(p,span,id)=>yes(id,f[p].raw.includes(span),{program:p,literal:span});
 const pin=p=>f[p].pin;
 const req=get('requirements.json'),inv=get('compile_source/harness/import_inventory.json'),si=get('reference/accepted_source_inventory.json'),ai=get('accepted_imports.json'),ex=get('compile_source/harness/execution_inputs.json'),co=get('acceptance_contracts.json'),dep=get('dependency_binding.json'),ix=get('checkout_payload_index.json'),tr=get('checkout_transport_contract.json'),shape=get('expected_official_protection_shape.json'),par=get('history/parent_source_inventory.json'),con=get('compile_source/first_compile_contract.json'),dec=get('owned_decoder/binding_contract.json'),roles=get('owned_decoder/role_projection.json'),intake=get('original_intake_contract.json'),scope=get('scope_and_acceptance_contract.json'),bound=get('source_only_boundary.json'),api=I.Root_API.data,ops=s.outer_operations_fields,df=s.outer_decoder_fields;
 eq('source_alias',pin('compile_source/'+C.name+'.lean.txt'),I.source.pin,'Current accepted 12036-byte source alias');
 eq('source_size',C.source.bytes,12036,'Current source contract');
 eq('API_alias_1',pin('compile_source/independent_source_API_review.json'),I.Root_API.pin,'Genuine Root record');
 eq('API_alias_2',f['compile_source/independent_source_API_review.json'].raw,f['reference/current_Root_source_API_review.json'].raw,'One authority under two byte-identical aliases');
 eq('API_required_peer',co.source_api.required_fields,api,'Actual current Root schema, all typed fields');
 eq('API_required_Root',co.Root_source_api.required_fields,api,'Same current record, not second authority');
 eq('API_authority',co.single_source_API_authority,{authority_count:1,aliases_one_exact_record:true,second_reviewer_claimed:false},'Strict alias contract retained');
 for(const [name,descriptor]of Object.entries({source:co.source_api.actual_review,Root:co.Root_source_api.actual_review,inventory:co.source_inventory})){eq('exact_descriptor_keys_'+name,Object.keys(descriptor).sort(),['bytes','path','sha256'],'Guard read() requires exactly three keys');eq('exact_descriptor_'+name,{sha256:descriptor.sha256,bytes:descriptor.bytes},{sha256:pin(descriptor.path).sha256,bytes:pin(descriptor.path).bytes},descriptor.path);}
 eq('parent_commit_key',par.commit,C.source_commit,'Coordinator consumes parent_inventory[commit]');
 eq('parent_prefix',par.prefix,P.parent_source_prefix,'Exact source directory consumed');
 eq('parent_8',par.file_count,8,'Current source directory');eq('parent_len',par.files.length,8,'All canonical parent files');
 eq('parent_plan_count',P.parent_source_files,8,'Current plan');
 for(const r of par.files){eq('parent_alias_'+r.path,pin('prepared_source/'+r.path),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},C.source_commit+'/'+C.source_prefix+'/'+r.path);}
 eq('parent_file_set',par.files.map(r=>r.path).sort(),Object.keys(I.source_files).sort(),'No stale active source-directory rows');
 has('workflow.yml.draft','            '+C.source_prefix+'\n','workflow_sparse_current_source');has('workflow.yml.draft','            '+C.package+'\n','workflow_sparse_current_package');
 has('run_first_compile.py',"parent_inventory['commit'] == plan['compile_preparation_commit']", 'parent_consumed_key');
 has('run_first_compile.py',"len(parent_inventory['files']) == 8",'parent_executable_count');
 for(const p of ['download_bootstrap_artifacts.py','restore_runtime_portable.py'])eq('bootstrap_'+p,pin(p),pin('helpers/'+p),'Exact root and helpers aliases');
 eq('current_inventory_modules_preserved',si.modules,d['reference/accepted_source_inventory.json'].data.modules,'Fourteen accepted rows adopted, new target metadata only');
 eq('harness_inventory_modules',inv.modules,si.modules,'Current installed closure supplier');
 eq('direct_imports_inventory',inv.direct_p196_imports,['P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001'],'Exact current target import');
 eq('direct_imports_API',api.direct_imports,inv.direct_p196_imports,'Current source/API schema');
 has('run_first_compile.py',"['P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001']", 'installed_closure_direct_import_literal');
 eq('accepted_receipt_rows_preserved',ai.protected_files,d['accepted_imports.json'].data.protected_files,'All imported physical identities retained');
 eq('accepted_receipt_count',ai.protected_files.length,28,'Fourteen source/object pairs');
 eq('current_counts',[req.accepted_dependencies,req.target_closure,req.required_paths,req.distinct_payloads,ex.protected_files.length,shape.expected_complete_count],[14,15,38,37,38,61],'Current concrete data boundary');
 eq('restoration_pending_API',req.source_api_review_pending,false,'Current genuine source/API');
 eq('strict_status',req.status,'BOUND_EXACT_ACCEPTED_CORE_INPUTS','Retain successful donor exact status with current requirements');
 has('restore_inputs.py',"requirements['status'] == '"+req.status+"' and",'operative_requirements_status');
 has('restore_inputs.py',"requirements['source_api_review_pending'] is False",'operative_pending_API_false');
 eq('restoration_unique_paths',new Set(req.destinations.map(r=>r.path)).size,38,'No duplicate destinations');
 eq('restoration_unique_contents',Object.keys(req.contents).length,37,'Two source/API aliases share one body');
 eq('restoration_byte_total',req.required_bytes,req.destinations.reduce((n,r)=>n+r.bytes,0),'Exact current destination sum');
 eq('restoration_unique_byte_total',req.unique_bytes,Object.values(req.contents).reduce((n,r)=>n+r.bytes,0),'Exact current contents sum');
 for(const row of req.destinations){const x=req.contents[row.content_key];yes('locator_exists_'+row.path,!!x,row.path);if(x)eq('locator_pin_'+row.path,[x.sha256,x.bytes],[row.sha256,row.bytes],row.path);}
 const byPath=Object.fromEntries(req.destinations.map(r=>[r.path,r]));
 for(const row of ai.protected_files)eq('protected_pair_'+row.path,{path:byPath[row.path]?.path,sha256:byPath[row.path]?.sha256,bytes:byPath[row.path]?.bytes},row,'Exact current requirements include imported pair');
 for(const [suffix,p]of s.source_evidence){const row=byPath['/workspace/scratch/41adaf5a294f/'+C.runtime+'/'+suffix];eq('protected_evidence_'+suffix,[row?.sha256,row?.bytes],[pin(p).sha256,pin(p).bytes],p);}
 eq('execution_inputs_exact',ex.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})),'Current compile protected map');
 eq('official_original_shape',shape.original_fixed_files,ex.protected_files,'Same independently fixed original input map');
 eq('official_counts',[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[38,23,61],'23 additional official identities bound at runtime');
 eq('official_path_uniqueness',new Set([...shape.original_fixed_paths,...shape.newly_bound_paths.map(r=>r.path)]).size,61,'Official shape paths');
 eq('compile_protection_count',P.prospective_compile_protection_entries,req.required_paths+1,'Target source added');
 eq('official_protection_count',P.prospective_official_protection_entries,shape.expected_complete_count,'Exact complete official scope');
 for(const key of ['requirements_sha256','import_inventory_sha256'])eq('execution_digest_'+key,ex[key],pin(key==='requirements_sha256'?'requirements.json':'compile_source/harness/import_inventory.json').sha256,'Current execution inputs');
 eq('accepted_inventory_digest',ai.source_inventory_sha256,pin('reference/accepted_source_inventory.json').sha256,'Current import receipt source inventory');
 has('compile_source/harness/compile_new_module.py','if sha(rp)!="'+pin('accepted_imports.json').sha256+'"','operative_import_receipt_SHA');
 has('compile_source/harness/compile_new_module.py','if len(rows)!=28 or len({row["path"] for row in rows})!=28','operative_import_paths_28');
 has('compile_source/harness/compile_new_module.py','if sha(extra_path)!="'+pin('compile_source/harness/execution_inputs.json').sha256+'"','operative_execution_input_SHA');
 has('compile_source/harness/compile_new_module.py','if len(rows)!=38 or len({row["path"] for row in rows})!=38','operative_execution_paths_38');
 const gitRows=Object.values(req.contents).filter(x=>x.kind==='git_blob').map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 eq('checkout_exact_current_entries',ix.entries,gitRows,'Exactly current git-backed contents');
 eq('checkout_22',[ix.entry_count,ix.entries.length,tr.checkout.unique_payloads],[22,22,22],'Current checkout count');
 eq('checkout_bytes',ix.total_payload_bytes,gitRows.reduce((n,r)=>n+r.bytes,0),'Current checksum fixture sum');
 eq('checkout_max',ix.maximum_payload_bytes,800836,'Unchanged maximum body');
 eq('checkout_active_paths',Object.keys(f).filter(p=>p.startsWith('checkout_payloads/')).sort(),ix.entries.map(r=>'checkout_payloads/'+r.sha256).sort(),'No stale active checkout files');
 for(const r of ix.entries)eq('checkout_alias_'+r.sha256,pin('checkout_payloads/'+r.sha256),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},'Exact immutable checkout alias');
 has('restore_inputs.py',"REQUIREMENTS_SHA = '"+pin('requirements.json').sha256+"'",'restorer_requirements_pin');has('restore_inputs.py',"CHECKOUT_INDEX_SHA = '"+pin('checkout_payload_index.json').sha256+"'",'restorer_index_pin');has('restore_inputs.py','CHECKOUT_INDEX_BYTES = '+pin('checkout_payload_index.json').bytes,'restorer_index_size');has('restore_inputs.py',"CHECKOUT_TREE = '"+ix.git_tree+"'",'restorer_tree');has('restore_inputs.py','index[\'total_payload_bytes\'] == '+ix.total_payload_bytes,'restorer_sum');
 for(const p of ['restore_inputs.py','run_first_compile.py']){yes('Git_width_40_'+p, f[p].raw.includes("[0-9a-f]{40}")&&!f[p].raw.includes("[0-9a-f]{14}"),'Git identities stay 40 hexadecimal characters');}
 has('install_new_source.py',pin('compile_source/first_compile_contract.json').sha256,'installer_contract_pin');
 has('install_new_source.py',"contract['source_review_status']=='"+api.status+"'",'installer_API_status');
 has('install_new_source.py',"contract['source_boundary_commit']=='"+C.source_commit+"'",'installer_source_commit');
 for(const[k,p]of Object.entries(s.plan_key_paths))eq('plan_digest_'+k,P[k],pin(p).sha256,p);
 for(const row of P.compile_source_files)eq('plan_compile_file_'+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},pin('compile_source/'+row.path),'Exact current compile subtree descriptor');
 has('run_first_compile.py',"PLAN_SHA = '"+pin('plan.json').sha256+"'",'coordinator_plan_pin');
 for(const p of ['run_first_compile.py','require_actual_dependencies.py','official/run_same_object.py'])yes('no_old_active_size_'+p,!f[p].raw.includes('11988'),p);
 eq('resource_limits',[P.first_timeout_seconds,P.same_object_kernel_timeout_seconds,P.fresh_imported_axiom_audit_timeout_seconds,P.address_space_limit_bytes,P.lean_threads,P.stack_kib,P.warning_as_error],[120,120,60,8589934592,1,262144,true],'Current exact limits');
 eq('official_timeouts',P.official_timeout_by_stage,{official_kernel_replay:120,imported_axiom_audit:60},'Separate genuine receipts');
 eq('contract_limits',[con.compiler_timeout_seconds,con.same_object_kernel_timeout_seconds,con.fresh_imported_axiom_audit_timeout_seconds,con.address_space_limit_bytes,con.lean_threads,con.stack_kib,con.warning_as_error],[120,120,60,8589934592,1,262144,true],'Installer contract');
 eq('endpoint_plan',get('compile_source/harness/endpoint_plan.json').endpoints.map(x=>x.qualified_name),api.endpoints,'Current ordered five endpoints');
 eq('plan_endpoints',P.endpoints,api.endpoints,'Current ordered five endpoints');
 eq('official_counter_keywords',f['official/run_same_object.py'].raw.match(/fresh_endpoint_audits=\d+/g),['fresh_endpoint_audits=5'],'Invocation receipt endpoint keyword');
 has('run_first_compile.py',"official['fresh_endpoint_audits'] == 5",'coordinator_official_endpoint_count');
 has('official/run_same_object.py',"'"+C.operations_status+"'",'official_required_current_status');
 const futureEdges=[['install_new_source.py','run_first_compile.py','EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL'],['restore_inputs.py','run_first_compile.py','EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED'],['require_actual_dependencies.py','run_first_compile.py','PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING'],['compile_source/harness/compile_new_module.py','run_first_compile.py','COMPILER_SUCCESS'],['official/run_same_object.py','run_first_compile.py','PASS_ACTUAL_FIRST_COMPILE_SAME_OBJECT_KERNEL_AND_FRESH_AUDIT_REVIEW_PENDING']];
 for(const[a,b,v]of futureEdges){yes('producer_consumer_'+v,f[a].raw.includes(v)&&f[b].raw.includes(v),{producer:a,consumer:b,value:v});}
 // Read literal discriminator projections only; no Python program, guard or fixture evaluation.
 const roots={plan:P,contract:con,requirements:req,source_review:api,contracts:co,binding:dep,source_inventory:si,inventory:inv,inputs:ex,import_receipt:ai,index:ix,transport:tr,data:ai,extra:ex,review:ops};
 const programs=['restore_inputs.py','install_new_source.py','require_actual_dependencies.py','compile_source/harness/compile_new_module.py','run_first_compile.py','official/run_same_object.py'];
 const pattern=/\b([a-z_]+)((?:\[['"][A-Za-z0-9_]+['"]\])+)\s*(==|!=)\s*('[^'\n]*'|"[^"\n]*"|\d+|True|False|None)(?![A-Za-z0-9_])/g;
 for(const p of programs){for(const m of f[p].raw.matchAll(pattern)){if(!Object.prototype.hasOwnProperty.call(roots,m[1]))continue;const ks=[...m[2].matchAll(/\[['"]([^'"]+)['"]\]/g)].map(x=>x[1]);let actual=roots[m[1]];for(const x of ks)actual=actual?.[x];const token=m[4],expected=token==='True'?true:token==='False'?false:token==='None'?null:/^\d+$/.test(token)?Number(token):token.slice(1,-1);const item={program:p,line:f[p].raw.slice(0,m.index).split('\n').length,selector:m[1]+m[2],comparator:m[3],expected,actual,classification:'STATIC_CURRENT_DATA_TO_CONSUMER_LITERAL'};coverage.push(item);eq('consumer_literal_'+p+'_'+item.line+'_'+item.selector,actual,expected,item);}}
 eq('decoder_contract_protocol',dec.protocol,C.protocol,'Current literal protocol');
 eq('decoder_function',dec.function_name,C.decoder_function,'Current scope-owned decoder');
 eq('decoder_pins',dec.decoder,{path:'owned_decoder/decode_owned_original.js',...pin('owned_decoder/decode_owned_original.js')},'Exact current decoder source');
 eq('producer_pins',dec.producer,{path:'print_retained_diagnostics.py',...pin('print_retained_diagnostics.py')},'Exact current producer source');
 eq('diagnostic_bounds',[dec.role_count,dec.maximum_file_bytes,dec.maximum_total_bytes,dec.maximum_original_utf8_bytes,dec.chunk_bytes],[37,4194304,16777216,67108864,3072],'Unchanged bounds');
 eq('role_projection_37',roles.roles.length,37,'Fixed order, no evaluation');
 for(const r of roles.roles){has('owned_decoder/decode_owned_original.js',"'"+r.role+"'",'decoder_role_'+r.role);has('print_retained_diagnostics.py',"'"+r.role+"'",'producer_role_'+r.role);has('owned_decoder/decode_owned_original.js',r.javascript_expression,'decoder_expression_'+r.role);has('print_retained_diagnostics.py',r.python_expression,'producer_expression_'+r.role);yes('role_current_scope_'+r.role,!r.canonical_expected_path.includes('/elaboration_repair1_compile')&&!r.canonical_expected_path.includes('/elaboration_repair_0001/hosted_first_compile'),r.canonical_expected_path);}
 const bytePrefix=p=>f[p].raw.slice(0,f[p].raw.indexOf('function '+C.decoder_function+'('));
 eq('unchanged_decoder_byte_prefix',bytePrefix('owned_decoder/decode_owned_original.js'),d['owned_decoder/decode_owned_original.js'].raw.slice(0,d['owned_decoder/decode_owned_original.js'].raw.indexOf('function '+s.old_config.decoder_function+'(')),'Accepted byte helper before decoder entry unchanged; remaining unchanged helpers covered by exact literal derivative');
 for(const k of ['actual_source_commit','actual_run_id','actual_job_id','actual_attempt','actual_provider_workspace','actual_log_sha256','actual_log_bytes'])eq('decoder_actual_null_'+k,dec[k],null,'Current original not acquired');
 for(const k of ['original_log_requests','decoder_invocations','archive_reads'])eq('intake_zero_'+k,intake[k],0,'Current scope not activated');
 eq('two_header_contract',[intake.bounded_predecoder_metadata_gate.maximum_headers,intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each,intake.bounded_predecoder_metadata_gate.kind_key_order_independent],[2,8192,true],'Whole raw identity before two metadata headers');
 eq('closed_prior_originals',[C.prior_actual_scope.original_requests,C.prior_actual_scope.decoder_invocations,C.prior_actual_scope.archive_requests,C.prior_actual_scope.permanently_closed],[1,1,0,true],'No old scope reopened');
 eq('old_error_not_accepted',[C.prior_actual_scope.compiler_returncode,C.prior_actual_scope.accepted_object,C.prior_actual_scope.official_helper_invocations],[1,null,0],'Genuine prior failure preserved');
 eq('current_attempts_zero',[P.current_repaired_source_attempts,P.current_target_prior_attempts,scope.current_target_prior_attempts,bound.current_repaired_source_attempts],[0,0,0,0],'Current repaired source remains uncompiled');
 for(const [k,p]of Object.entries(s.plan_key_paths))if(Object.hasOwn(ops,k))eq('ops_required_digest_'+k,ops[k],pin(p).sha256,'Current consumer field');
 for(const r of s.named_bindings)if(r.path!=='source_manifest.json')eq('named_dispatch_'+r.field,r.identity,pin(r.path),'Current named digest, excluded self hash only');
 eq('request_current_status',ops.status,C.operations_status,'Required accepted-review status matches operative guard');
 eq('decoder_request_current_status',df.status,C.decoder_status,'Required decoder source status');
 eq('request_current_parent_files',ops.parent_source_files,8,'Current source inventory');
 eq('request_current_branch',ops.branch,C.branch,'Distinct inert scope');
 eq('request_current_prior_compile_count',ops.prior_target_compile_calls,1,'Accurate genuine historical compile count');
 for(const [p,r]of Object.entries(f).filter(([p,r])=>r.raw&&!r.existing))eq('new_raw_identity_'+p,H.pinText(r.raw),r.pin,'Exact new source-text/data body');
 for(const row of d['source_manifest.json'].data.files){const expect={bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob};const active=f[row.path],history=f['history/repair2_donor_before/'+row.path];yes('retained_donor_identity_'+row.path,(active&&J(active.pin)===J(expect))||(history&&J(history.pin)===J(expect)),'Current composition preserves exact donor bytes under active or history alias');}
 eq('new_derivative_count',Object.keys(s.derivations).length,10,'Nine changed programs and one unchanged generic helper');
 yes('new_derivative_inverses_recorded',Object.values(s.derivations).every(r=>r.inverse_exact&&r.subject_program_evaluated===false),'Adopt construction forward/inverse receipts; no second evaluation');
 return{schema:'p196.focused385.repair2.current_static_comparisons.v1',kind:'NEW_STATIC_CURRENT_SOURCE_AND_DATA_BINDINGS',passed:checks.filter(x=>x.status==='PASS').length,failed:checks.filter(x=>x.status==='FAIL').length,checks,consumer_literal_coverage:coverage,old_source_API_checks_adopted:{peer:102,Root:20,replayed:0},old_operations_reviews_adopted:s.donor,subject_calls:0,old_validators_replayed:0};
}