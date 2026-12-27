function verifyPersistentPrefixRepair1CurrentMetadata(s,d,c,H,save) {
 const rows=[],f=s.files,C=s.config,P=s.plan;
 const stable=x=>Array.isArray(x)?'['+x.map(stable).join(',')+']':x&&typeof x==='object'?'{'+Object.keys(x).sort().map(k=>JSON.stringify(k)+':'+stable(x[k])).join(',')+'}':JSON.stringify(x);
 function check(id,actual,expected,detail){const pass=stable(actual)===stable(expected);const row={id,status:pass?'PASS':'FAIL',actual,expected};if(detail)row.detail=detail;rows.push(row);if(save)save(rows);return pass;}
 const j=path=>JSON.parse(f[path].raw),pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 const desc=path=>({path,...f[path].pin});
 try {
 check('scope/current_source',f['compile_source/'+C.name+'.lean.txt'].pin,C.source);
 check('scope/source_UNCOMPILED',P.source_proof_status,'UNCOMPILED');
 check('scope/module',P.module,C.module);check('scope/source_commit',P.compile_preparation_commit,C.source_commit);
 check('scope/qualified_endpoints',P.endpoints,C.qualified_endpoints);
 check('scope/resource_tuple',[P.first_timeout_seconds,P.same_object_kernel_timeout_seconds,P.fresh_imported_axiom_audit_timeout_seconds,P.address_space_limit_bytes,P.lean_threads,P.stack_kib,P.warning_as_error],[120,120,60,8589934592,1,262144,true]);
 check('scope/planned_stages',[P.planned_new_target_compiles,P.planned_same_object_kernel_replays,P.planned_fresh_imported_axiom_audits,P.planned_fresh_endpoint_count],[1,1,1,5]);
 check('scope/historical_closed',P.prior_target_original_and_decoder,{original:1,decoder:1,archive:0});
 check('scope/old_actual_preserved',P.prior_target_attempt,JSON.parse(c['task_input_reference.json'].raw).old_actual);
 check('scope/current_attempts',P.current_repaired_source_attempts,0);
 check('scope/old_attempts',P.old_target_attempts,1);
 check('scope/source_edits',P.material_source_edit_count,2);
 for(const [path,r]of Object.entries(f))if(r.raw!==undefined&&!r.existing)check('current_raw_identity/'+path,H.pinText(r.raw),r.pin);
 for(const [key,path]of Object.entries(s.plan_key_paths))check('plan_pin/'+key,P[key],f[path].pin.sha256);
 for(const row of P.compile_source_files)check('compile_source/'+row.path,pin(row),f['compile_source/'+row.path].pin);
 const con=j('compile_source/first_compile_contract.json');
 const contractKeys={harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',inventory_sha256:'compile_source/harness/import_inventory.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',requirements_sha256:'requirements.json',accepted_import_receipt_sha256:'accepted_imports.json',source_review_sha256:'compile_source/independent_source_API_review.json',Root_source_API_review_sha256:'reference/current_Root_source_API_review.json'};
 for(const [key,path]of Object.entries(contractKeys))check('compile_contract/'+key,con[key],f[path].pin.sha256);
 check('compile_contract/source_identity',[con.source_bytes,con.source_sha256,con.source_boundary_commit],[C.source.bytes,C.source.sha256,C.source_commit]);
 check('compile_contract/API_status',[con.source_review_status,con.Root_source_API_required_status,con.source_review_target_selector],[C.source_API_status,C.Root_API_status,'$']);
 const peer=j('compile_source/independent_source_API_review.json'),root=j('reference/current_Root_source_API_review.json'),contracts=j('acceptance_contracts.json'),binding=j('dependency_binding.json');
 for(const [key,expected]of Object.entries(contracts.source_api.required_fields))check('peer_selector/'+key,peer[key],expected);
 for(const [key,expected]of Object.entries(contracts.Root_source_api.required_fields))check('Root_selector/'+key,root[key],expected);
 check('peer/linkage',[peer.status,peer.reviewed_commit,peer.canonical_module,peer.source,peer.ordered_endpoints,peer.endpoint_count,peer.accepted_dependencies,peer.complete_target_closure],[C.source_API_status,C.source_commit,C.module,C.source,C.qualified_endpoints,5,13,14]);
 check('Root/linkage',[root.status,root.source_commit,root.canonical_module,root.source,root.ordered_endpoints,root.endpoint_count,root.accepted_dependencies,root.target_closure],[C.Root_API_status,C.source_commit,C.module,C.source,C.qualified_endpoints,5,13,14]);
 check('Root/peer_record',[root.independent_review.commit,root.independent_review.record,root.independent_review.readback],[C.peer_commit,C.peer,C.peer_readback]);
 check('API/direct_selector',[contracts.source_api.target_selector,binding.source_api_target_selector,P.source_API_target_selector],['$','$','$']);
 for(const [kind,path]of [['source_api','compile_source/independent_source_API_review.json'],['Root_source_api','reference/current_Root_source_API_review.json']]) {
  const expected={path,bytes:f[path].pin.bytes,sha256:f[path].pin.sha256};
  check('API/descriptor/'+kind,contracts[kind].actual_review,expected);
  check('API/binding_descriptor/'+kind,binding[kind+'_review'],expected);
 }
 const guard=f['require_actual_dependencies.py'].raw;
 for(const [v,obj]of [['source_review',peer],['root_review',root]]) {
  const re=new RegExp('\\b'+v+"((?:\\['[^']+'\\])+)",'g'),seen=new Set();let m;
  while((m=re.exec(guard))!==null){const keys=[...m[1].matchAll(/\['([^']+)'\]/g)].map(x=>x[1]),name=keys.join('.');if(seen.has(name))continue;seen.add(name);let val=obj,exists=true;for(const key of keys){if(!val||typeof val!=='object'||!Object.prototype.hasOwnProperty.call(val,key)){exists=false;break;}val=val[key];}check('guard_selector_exists/'+v+'/'+name,exists,true);}
 }
 const guardLiterals=[
  "source_review['reviewed_commit'] == plan['compile_preparation_commit']",
  "source_review['canonical_module'] == MODULE",
  "contracts['source_api']['target_selector'] == binding['source_api_target_selector'] == '$'",
  "root_review['canonical_module'] == MODULE",
  "root_review['independent_review']['record']['git_blob'] == source_review_identity['git_blob']",
  "root_review['ordered_endpoints'] == plan['endpoints']",
  "root_review['all_23_declaration_headers_unchanged'] is True",
  "source_inventory['source_bytes'] == 7545",
  "['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']"
 ];
 for(const value of guardLiterals)check('guard_literal/'+value,guard.includes(value),true);
 check('guard/no_aggregate_selector',guard.includes("source_review['generic_donor']"),false);
 const inv=j('compile_source/harness/import_inventory.json'),src=j('reference/accepted_source_inventory.json'),oldInv=JSON.parse(d['compile_source/harness/import_inventory.json'].raw);
 check('imports/current_counts',[inv.accepted_dependency_modules,inv.prospective_total_module_closure,src.accepted_import_module_count,src.target_closure_module_count],[13,14,13,14]);
 check('imports/current_source',[inv.source_sha256,inv.source_bytes,src.source_sha256,src.source_bytes],[C.source.sha256,C.source.bytes,C.source.sha256,C.source.bytes]);
 check('imports/direct',inv.direct_p196_imports,['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']);
 check('imports/source_inventory_pin',inv.source_inventory_sha256,f['reference/accepted_source_inventory.json'].pin.sha256);
 const oldBy=Object.fromEntries(oldInv.modules.map(x=>[x.module,x]));
 for(const row of inv.modules)check('imports/unchanged_row/'+row.module,row,oldBy[row.module]);
 const req=j('requirements.json'),ex=j('compile_source/harness/execution_inputs.json'),shape=j('expected_official_protection_shape.json'),oldReq=JSON.parse(d['requirements.json'].raw);
 check('maps/counts',[req.required_paths,req.distinct_payloads,req.destinations.length,Object.keys(req.contents).length,ex.protected_files.length,shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[35,35,35,35,35,35,23,58]);
 check('maps/current_sources',[req.compile_preparation_commit,ex.source_sha256,ex.source_bytes],[C.source_commit,C.source.sha256,C.source.bytes]);
 check('maps/unique_destinations',new Set(req.destinations.map(r=>r.path)).size,35);
 check('maps/requirements_pin',ex.requirements_sha256,f['requirements.json'].pin.sha256);
 check('maps/execution_inventory_pin',ex.import_inventory_sha256,f['compile_source/harness/import_inventory.json'].pin.sha256);
 const destinationMap=Object.fromEntries(req.destinations.map(r=>[r.path,r]));
 for(const row of req.destinations){const x=req.contents[row.content_key];check('map/content/'+row.path,[x.sha256,x.bytes,row.content_key],[row.sha256,row.bytes,row.sha256]);}
 for(const row of ex.protected_files)check('map/protected/'+row.path,row,{path:row.path,sha256:destinationMap[row.path].sha256,bytes:destinationMap[row.path].bytes});
 for(const row of shape.original_fixed_files)check('map/official_fixed/'+row.path,row,ex.protected_files.find(r=>r.path===row.path));
 for(const row of oldReq.destinations.filter(r=>!r.path.includes('/persistent_prefix_register_0001/first_compile/'))) {
  check('map/unchanged_prior_path/'+row.path,destinationMap[row.path],row);
  check('map/unchanged_locator/'+row.path,req.contents[row.content_key],oldReq.contents[row.content_key]);
 }
 for(const [rel,path]of s.source_evidence){const dest='/workspace/scratch/41adaf5a294f/'+C.runtime+'/'+rel,r=destinationMap[dest];
  check('map/current_evidence/'+rel,[r.sha256,r.bytes,req.contents[r.content_key].blob],[f[path].pin.sha256,f[path].pin.bytes,f[path].pin.git_blob]);}
 check('maps/runtime_unchanged',req.runtime,oldReq.runtime);
 check('maps/artifact_locators_unchanged',req.artifacts,oldReq.artifacts);
 check('maps/official_all_unique',new Set([...shape.original_fixed_files.map(x=>x.path),...shape.newly_bound_paths.map(x=>x.path)]).size,58);
 check('maps/new_targets_unbound',shape.newly_bound_paths.every(r=>r.sha256===null&&r.bytes===null),true);
 const ix=j('checkout_payload_index.json'),transport=j('checkout_transport_contract.json');
 check('checkout/count',[ix.entry_count,ix.entries.length,transport.checkout.unique_payloads],[20,20,20]);
 check('checkout/total',ix.entries.reduce((n,r)=>n+r.bytes,0),C.checkout.bytes);
 check('checkout/current_total',C.checkout.bytes,1242732);
 check('checkout/maximum',Math.max(...ix.entries.map(r=>r.bytes)),800836);
 check('checkout/origin',[ix.origin_requirements.path,ix.origin_requirements.bytes,ix.origin_requirements.sha256],['requirements.json',f['requirements.json'].pin.bytes,f['requirements.json'].pin.sha256]);
 check('checkout/tree_bindings',[ix.git_tree,transport.checkout.git_tree,P.checkout_payload_tree],[C.checkout.tree,C.checkout.tree,C.checkout.tree]);
 const gitRows=Object.values(req.contents).filter(x=>x.kind==='git_blob').map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 check('checkout/exact_content_rows',ix.entries,gitRows);
 for(const row of ix.entries)check('checkout/alias/'+row.sha256,f['checkout_payloads/'+row.sha256].pin,pin(row));
 const rest=f['restore_inputs.py'].raw;
 for(const value of ["REQUIREMENTS_SHA = '"+f['requirements.json'].pin.sha256+"'","CHECKOUT_INDEX_SHA = '"+f['checkout_payload_index.json'].pin.sha256+"'","CHECKOUT_INDEX_BYTES = "+f['checkout_payload_index.json'].pin.bytes,"CHECKOUT_TREE = '"+C.checkout.tree+"'","== 1242732","int('35')"])check('restorer/current_literal/'+value,rest.includes(value),true);
 const parent=j('history/parent_source_inventory.json'),canonical=JSON.parse(c['source_directory_metadata.json'].raw);
 check('parent/identity',[parent.commit,parent.prefix,parent.files.length],[C.source_commit,C.source_prefix,8]);
 for(const row of parent.files){check('parent/raw_alias/'+row.path,f['prepared_source/'+row.path].pin,pin(row));check('parent/source_metadata/'+row.path,pin(row),pin(canonical.files.find(x=>x.path===row.path)));}
 const wf=f['workflow.yml.draft'].raw,coord=f['run_first_compile.py'].raw;
 check('workflow/package',wf.includes('PACKAGE: '+C.package),true);
 check('workflow/branch',wf.includes('branches: ['+C.branch+']'),true);
 const sparse=wf.slice(wf.indexOf('          sparse-checkout: |'),wf.indexOf('      - name: Restore exact bytes'));
 check('workflow/sparse_current_source',sparse.includes(C.source_prefix),true);
 check('workflow/sparse_current_package',sparse.includes(C.package),true);
 check('workflow/no_runner_in_job_env',wf.slice(wf.indexOf('    env:'),wf.indexOf('    steps:')).includes('runner.'),false);
 check('coordinator/parent_count',coord.includes("len(parent_inventory['files']) == 8"),true);
 check('coordinator/plan_pin',coord.includes("PLAN_SHA = '"+f['plan.json'].pin.sha256+"'"),true);
 check('installer/contract_pin',f['install_new_source.py'].raw.includes(f['compile_source/first_compile_contract.json'].pin.sha256),true);
 check('harness/input_pin',f['compile_source/harness/compile_new_module.py'].raw.includes(f['compile_source/harness/execution_inputs.json'].pin.sha256),true);
 for(const path of ['download_bootstrap_artifacts.py','restore_runtime_portable.py']) {
  check('bootstrap/top/'+path,f[path].pin,d[path].pin);check('bootstrap/helper/'+path,f['helpers/'+path].pin,d['helpers/'+path].pin);check('bootstrap/aliases/'+path,f[path].pin,f['helpers/'+path].pin);
 }
 for(const [path,der]of Object.entries(s.derivations)){
  check('derivative/current_pin/'+path,der.current_pin,f[path].pin);
  check('derivative/donor_pin/'+path,der.donor_pin,d[path].pin);
  check('derivative/retained_exact_inverse/'+path,der.inverse_exact,true,'Construction exact inverse result adopted; not replayed here.');
  check('derivative/no_subject_evaluation/'+path,der.subject_program_evaluated,false);
  check('derivative/no_stale_runtime/'+path,f[path].raw.includes('persistent_prefix_register_0001/first_compile'),false);
  check('derivative/no_stale_source_hash/'+path,f[path].raw.includes(JSON.parse(d['plan.json'].raw).source_sha256),false);
 }
 check('helper/unchanged_generic_replay',f['official/replay_owned_module.py'].pin,d['official/replay_owned_module.py'].pin);
 const named=j('metadata/named_dispatch_fields.json');
 check('dispatch/count',[named.field_count,named.bindings.length],[27,27]);
 for(const row of named.bindings)if(row.path==='source_manifest.json')check('dispatch/self_hash_excluded',row.identity,null);else check('dispatch/current_named/'+row.field,row.identity,f[row.path].pin);
 const ac=j('activation_dispatch_contract.json');check('dispatch/future_parent',ac.expected_parent,null);check('dispatch/future_peer',ac.independent_review_sha256,null);
 const role=j('owned_decoder/role_projection.json'),dec=j('owned_decoder/binding_contract.json'),stdout=j('stdout_export_contract.json'),intake=j('original_intake_contract.json');
 check('decoder/current_pin',dec.decoder,desc('owned_decoder/decode_owned_original.js'));check('producer/current_pin',dec.producer,desc('print_retained_diagnostics.py'));
 check('decoder/current_role_pin',dec.current_role_projection,desc('owned_decoder/role_projection.json'));
 check('decoder/current_guard_pin',dec.current_dependency_guard_sha256,f['require_actual_dependencies.py'].pin.sha256);
 check('decoder/protocols',[dec.protocol,stdout.protocol,intake.protocol,role.protocol],[C.protocol,C.protocol,C.protocol,C.protocol]);
 check('decoder/function',dec.function_name,C.decoder_function);
 check('decoder/role_counts',[role.roles.length,dec.roles.length,stdout.roles.length,intake.role_count],[37,37,37,37]);
 const oldRoles=JSON.parse(d['owned_decoder/role_projection.json'].raw).roles;
 for(let k=0;k<role.roles.length;k++){const row=role.roles[k],m=/^([A-Z_]+)\+'([^']*)'$/.exec(row.javascript_expression);
  check('decoder/role_order/'+k,[row.index,row.role,dec.roles[k].role,stdout.roles[k].role],[k,oldRoles[k].role,oldRoles[k].role,oldRoles[k].role]);
  check('decoder/role_expression_unchanged/'+k,[row.javascript_expression,row.python_expression],[oldRoles[k].javascript_expression,oldRoles[k].python_expression]);
  check('decoder/current_canonical_path/'+k,row.canonical_expected_path,m?role.variables[m[1]]+m[2]:'UNSUPPORTED_EXPRESSION');
 }
 for(const [name,obj]of [['binding',dec],['stdout',stdout],['intake',intake]])check('decoder/limits/'+name,[obj.maximum_file_bytes,obj.maximum_total_bytes,obj.maximum_original_utf8_bytes??obj.maximum_original_utf8_bytes,obj.chunk_bytes],[4194304,16777216,67108864,3072]);
 check('decoder/current_code_function',f['owned_decoder/decode_owned_original.js'].raw.includes('function '+C.decoder_function+'(log)'),true);
 for(const path of ['owned_decoder/decode_owned_original.js','print_retained_diagnostics.py'])check('decoder/current_code_protocol/'+path,f[path].raw.includes(C.protocol),true);
 check('intake/budgets',[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget],[1,1,0]);
 check('intake/whole_before_headers',intake.bounded_predecoder_metadata_gate.whole_original_UTF8_bytes_SHA256_Git_before_headers,true);
 check('intake/two_bounded_headers',[intake.bounded_predecoder_metadata_gate.maximum_headers,intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each,intake.bounded_predecoder_metadata_gate.kind_key_order_independent],[2,8192,true]);
 check('intake/closed_prior',intake.closed_prior_attempt,{actual:C.old_actual,counters:C.original_and_decoder_closed,reopen_authorized:false});
 for(const [path,keys]of [
  ['plan.json',['actual_source_commit','actual_run_id','actual_job_id','actual_compile_receipt','actual_object','actual_kernel_receipt','actual_axiom_receipt']],
  ['original_intake_contract.json',['actual_source_commit','actual_run_id','actual_job_id','actual_attempt','actual_workspace','raw_log','artifact']],
  ['owned_decoder/binding_contract.json',['actual_source_commit','actual_run_id','actual_job_id','actual_attempt','actual_log_sha256','actual_log_bytes','actual_provider_workspace','actual_original_binding_review']]
 ]){const x=j(path);for(const key of keys)check('future_null/'+path+'/'+key,x[key],null);}
 const donorManifest=JSON.parse(d['source_manifest.json'].raw);
 for(const row of donorManifest.files)check('retained_donor/'+row.path,f['history/accepted_original_Prefix_operations/'+row.path].pin,pin(row));
 check('source_API_current_schema',peer.schema,'p196.independent.persistent_prefix.two_site_repair1.source_API_review.v1');
 check('Root_API_current_schema',root.schema,'p196.root.persistent_prefix.repair1.source_API_adoption.v1');
 } catch(error){check('CHECKER_EXCEPTION',String(error),null);}
 const failed=rows.filter(r=>r.status==='FAIL');
 return {schema:'p196.persistent_prefix.repair1.current_metadata_checks.v1',status:failed.length?'INCOMPLETE_CURRENT_METADATA_REVIEW':'PASS_CURRENT_METADATA_ONLY',passed:rows.length-failed.length,failed:failed.length,rows,source_program_evaluations:0,old_accepted_comparisons_replayed:0};
}