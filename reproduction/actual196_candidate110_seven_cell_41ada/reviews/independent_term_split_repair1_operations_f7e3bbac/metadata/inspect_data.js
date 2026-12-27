function inspectRepair1CurrentData(input) {
 const records=[], F=input.files, V=p=>F[p].value;
 const canon=v=>JSON.stringify(v===null||typeof v!=='object'?v:Array.isArray(v)?v.map(x=>JSON.parse(canon(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canon(v[k]))])));
 const check=(id,actual,expected)=>{const pass=canon(actual)===canon(expected);records.push({id,pass,actual,expected});return pass;};
 const pick=(o,keys)=>Object.fromEntries(keys.map(k=>[k,o[k]]));
 const p=V('plan.json'),r=V('requirements.json'),old=V('history/prior_requirements.json'),inventory=V('compile_source/harness/import_inventory.json'),sourceInventory=V('reference/accepted_source_inventory.json'),e=V('compile_source/harness/execution_inputs.json'),b=V('dependency_binding.json'),a=V('acceptance_contracts.json'),src=F['compile_source/Candidate110SevenCellObstruction.lean.txt'],sourcePeer=V('compile_source/independent_source_API_review.json'),root=V('reference/current_Root_source_API_review.json'),cr=V('compile_source/first_compile_contract.json'),ep=V('compile_source/harness/endpoint_plan.json'),request=V('review_request.json'),m=V('source_manifest.json'),idx=V('checkout_payload_index.json'),transport=V('checkout_transport_contract.json');
 const scopeLeaves=input.scope_tree.tree.filter(x=>x.type==='blob'), rowMap=Object.fromEntries(m.files.map(x=>[x.path,x]));
 for(const control of ['source_manifest.json','review_request.json','decoder/review_request.json'])rowMap[control]={...F[control].pin,path:control,mode:'100644'};
 check('custody/subject_commit',input.commit.sha,input.cfg.commit);
 check('custody/root_tree',input.commit.tree.sha,input.cfg.root_tree);
 check('custody/sole_parent',input.commit.parents.map(x=>x.sha),[p.Root_source_API_commit]);
 check('custody/owned_tree',input.scope_tree.sha,input.cfg.owned_tree);
 check('custody/not_truncated',input.scope_tree.truncated,false);
 check('custody/all_current_path_identities',Object.fromEntries(scopeLeaves.map(x=>[x.path,{bytes:x.size,git_blob:x.sha,mode:x.mode}])),Object.fromEntries(Object.entries(rowMap).map(([path,row])=>[path,pick(row,['bytes','git_blob','mode'])])));
 check('custody/current_paths',scopeLeaves.length,235);
 check('custody/manifest_outer_exclusions',m.excluded_outer_metadata,['source_manifest.json','review_request.json','decoder/review_request.json']);
 check('source/current_identity',src.pin,sourcePeer.source);
 check('source/current_Root_identity',src.pin,pick(root.source,['bytes','sha256','git_blob']));
 check('source/API_status',sourcePeer.status,a.source_api.required_status);
 check('source/API_subject',sourcePeer.reviewed_commit,p.compile_preparation_commit);
 check('source/Root_subject',root.source_commit,p.compile_preparation_commit);
 check('source/Root_peer_subject',root.independent_review.commit,p.source_api_review_commit);
 check('source/Root_peer_hash',root.independent_review.record.sha256,F['compile_source/independent_source_API_review.json'].pin.sha256);
 for(const [key,value]of Object.entries(a.source_api.required_fields))check('source/API_selector/'+key,sourcePeer[key],value);
 for(const [key,value]of Object.entries(a.Root_source_api.required_fields))check('source/Root_selector/'+key,root[key],value);
 const parentInv=V('history/parent_source_inventory.json'),prepared=V('metadata/current_source_preparation_files.json');
 check('source/preparation_commit',parentInv.commit,p.compile_preparation_commit);
 check('source/preparation_prefix',parentInv.prefix,p.parent_source_prefix);
 check('source/preparation_count',parentInv.files.length,5);
 check('source/preparation_rows',parentInv.files,prepared);
 check('source/external_Root_commit',V('metadata/current_external/root_API_commit.json').sha,p.Root_source_API_commit);
 const prepTree=V('metadata/current_external/source_preparation_tree.json');
 check('source/preparation_tree_not_truncated',prepTree.truncated,false);
 check('source/preparation_git_rows',Object.fromEntries(prepTree.tree.filter(x=>x.type==='blob').map(x=>[x.path,{bytes:x.size,git_blob:x.sha}])),Object.fromEntries(prepared.map(x=>[x.path,pick(x,['bytes','git_blob'])])));
 const sourceAtRoot=V('metadata/current_external/source_at_root_API.json').find(x=>x.name==='Candidate110SevenCellObstruction.lean');
 check('source/actual_Root_source_alias',{bytes:sourceAtRoot.size,git_blob:sourceAtRoot.sha},pick(src.pin,['bytes','git_blob']));
 check('source/Root_uncompiled_and_no_object',[root.source_compiler_calls,root.actual_object,root.full_kernel_acceptance],[0,null,false]);
 check('source/three_endpoint_order',p.endpoints,sourcePeer.ordered_endpoints);
 check('source/Root_endpoint_order',root.endpoints,p.endpoints);
 check('source/endpoint_plan_order',ep.endpoints,p.endpoints);
 check('source/contract_endpoint_order',cr.endpoints,p.endpoints);
 check('source/exact_import_literal',src.raw.split('\n').filter(x=>x.startsWith('import ')),['import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']);
 check('source/current_size_and_hash',[p.source_bytes,p.source_sha256],[src.pin.bytes,src.pin.sha256]);
 check('source/materially_changed',src.pin.sha256!==sourcePeer.prior_failed_source.sha256,true);
 check('imports/unchanged_accepted_rows',inventory.modules,V('history/accepted_parent_packet/compile_source/harness/import_inventory.json').modules);
 check('imports/current_source_projection',sourceInventory.modules,inventory.modules);
 check('imports/direct_current',[inventory.direct_p196_imports,sourceInventory.direct_p196_imports],[['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'],['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']]);
 check('imports/count',[inventory.modules.length,inventory.accepted_dependency_modules,sourceInventory.accepted_import_module_count,p.accepted_dependencies,b.accepted_dependencies],[13,13,13,13,13]);
 check('imports/closure',[inventory.prospective_total_module_closure,sourceInventory.target_closure_module_count,p.target_closure,b.target_closure],[14,14,14,14]);
 const byName=Object.fromEntries(inventory.modules.map(x=>[x.module,x])),reached=new Set(),pending=[...inventory.direct_p196_imports];
 while(pending.length){const name=pending.pop();if(reached.has(name))continue;if(!byName[name])throw Error('Missing current accepted import '+name);reached.add(name);pending.push(...byName[name].direct_p196_imports);}
 check('imports/current_graph_closure',[...reached].sort(),Object.keys(byName).sort());
 check('imports/target_excluded',reached.has(p.module),false);
 const accepted=V('accepted_imports.json'), acceptedFiles={};
 for(const row of inventory.modules){
  check('imports/'+row.module+'/pins',b.accepted_module_pins[row.module],{source:row.source_sha256,object:row.object_sha256});
  for(const role of ['source','object']){
   const path=r.workspace_root+'/'+row[role],entry={path,sha256:row[role+'_sha256'],bytes:row[role+'_bytes']};acceptedFiles[path]=entry;
   check('imports/'+row.module+'/'+role+'/restoration_row',pick(r.destinations.find(x=>x.path===path),['path','sha256','bytes']),entry);
  }
 }
 check('imports/protected_receipt_map',Object.fromEntries(accepted.protected_files.map(x=>[x.path,x])),acceptedFiles);
 check('imports/protected_pair_count',accepted.protected_files.length,26);
 check('imports/receipt_scope',[accepted.accepted_dependency_modules,accepted.target_closure_modules],[13,14]);
 check('restoration/prior_destination_prefix',r.destinations.slice(0,35),old.destinations);
 check('restoration/prior_locator_map',Object.fromEntries(Object.keys(old.contents).map(k=>[k,r.contents[k]])),old.contents);
 check('restoration/prior_counts',[old.required_paths,old.destinations.length,old.distinct_payloads,Object.keys(old.contents).length],[35,35,35,35]);
 check('restoration/current_counts',[r.required_paths,r.destinations.length,new Set(r.destinations.map(x=>x.path)).size,r.distinct_payloads,Object.keys(r.contents).length],[44,44,44,43,43]);
 check('restoration/current_required_sum',r.required_bytes,r.destinations.reduce((s,x)=>s+x.bytes,0));
 check('restoration/current_unique_sum',r.unique_bytes,Object.values(r.contents).reduce((s,x)=>s+x.bytes,0));
 check('restoration/execution_inputs',Object.fromEntries(e.protected_files.map(x=>[x.path,x])),Object.fromEntries(r.destinations.map(x=>[x.path,pick(x,['path','sha256','bytes'])])));
 check('restoration/compile_protections',e.protected_files.length+1,45);
 for(const row of r.destinations){
  const content=r.contents[row.content_key];
  check('restoration/locator/'+row.path,{sha256:content.sha256,bytes:content.bytes,content_key:row.content_key},{sha256:row.sha256,bytes:row.bytes,content_key:row.sha256});
 }
 const D=r.workspace_root+'/candidate110_seven_cell/term_split_repair1_compile';
 const additions=[
 ['accepted_imports.json','accepted_imports.json'],['accepted_dependencies/accepted_source_inventory.json','reference/accepted_source_inventory.json'],['source_api_review.json','compile_source/independent_source_API_review.json'],['source_Root_API_review.json','reference/current_Root_source_API_review.json'],['reviewed_input/Candidate110SevenCellObstruction.lean.txt','compile_source/Candidate110SevenCellObstruction.lean.txt'],['prior_failed_compile/verification.json','reference/prior_failure_verification.json'],['prior_failed_compile/receipt.json','reference/prior_failed_compiler_receipt.json'],['prior_failed_compile/compiler.log','reference/prior_failed_compiler.log'],['reviewed_input/material_derivation.json','reference/current_material_derivation.json']];
 check('restoration/nine_current_additions',r.destinations.slice(35),additions.map(([dest,path])=>({path:D+'/'+dest,sha256:F[path].pin.sha256,bytes:F[path].pin.bytes,content_key:F[path].pin.sha256})));
 const target=r.workspace_root+'/anchored_successor_normalization/native/lean/'+p.module.replaceAll('.','/')+'.lean';
 check('restoration/target_and_object_not_prior_inputs',r.destinations.filter(x=>x.path===target||x.path===target.replace(/\.lean$/,'.olean')),[]);
 check('restoration/artifacts_unchanged',r.artifacts,old.artifacts);
 check('restoration/runtime_unchanged',r.runtime,old.runtime);
 check('restoration/current_runtime_matches_plan',r.runtime,p.runtime);
 const gitRows=Object.values(r.contents).filter(x=>x.kind==='git_blob').map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 check('checkout/current_entries',idx.entries,gitRows);
 check('checkout/current_count',[gitRows.length,idx.entry_count,p.checkout_payload_count,transport.checkout.unique_payloads],[28,28,28,28]);
 check('checkout/current_total',[gitRows.reduce((s,x)=>s+x.bytes,0),idx.total_payload_bytes,p.checkout_payload_bytes,transport.checkout.total_payload_bytes],[1278999,1278999,1278999,1278999]);
 check('checkout/current_maximum',[Math.max(...gitRows.map(x=>x.bytes)),idx.maximum_payload_bytes,p.checkout_maximum_payload_bytes,transport.checkout.maximum_payload_bytes],[800836,800836,800836,800836]);
 check('checkout/origin_requirements',idx.origin_requirements,{path:'requirements.json',bytes:F['requirements.json'].pin.bytes,sha256:F['requirements.json'].pin.sha256});
 check('checkout/exact_tree',[idx.git_tree,p.checkout_payload_tree,transport.checkout.git_tree,input.scope_tree.tree.find(x=>x.path==='checkout_payloads'&&x.type==='tree').sha],Array(4).fill('456f36966f7ff289d9a940b7954a06f1e18d908d'));
 for(const x of idx.entries){
  const row=rowMap['checkout_payloads/'+x.sha256];
  check('checkout/manifest/'+x.sha256,pick(row,['bytes','sha256','git_blob']),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  check('checkout/Git_width/'+x.sha256,/^[0-9a-f]{40}$/.test(x.git_blob),true);
 }
 const failure=V('reference/prior_failure_verification.json'),receipt=V('reference/prior_failed_compiler_receipt.json');
 check('failure/current_adoption',[a.prior_failed_compile.verification_commit,p.prior_failed_original.verification_commit,sourcePeer.failure_verification_commit,root.failure_verification],Array(4).fill('c3f57bf41233406fdcd767313bab3407b0a17095'));
 check('failure/actual_identity',pick(failure.actual,['source_commit','run_id','job_id','run_attempt']),{source_commit:'008df5cb5d0f7ca72c3b9fd9ab9a1e6a6977ffab',run_id:52078474229,job_id:161029332483,run_attempt:1});
 check('failure/closed_counters',[failure.original_requests,failure.decoder_invocations,failure.archive_requests,failure.original_and_decoder_scopes_permanently_closed],[1,1,0,true]);
 check('failure/no_object',[failure.compiler_status,failure.returncode,failure.object,failure.accepted_mathematical_endpoints,failure.full_kernel_acceptance],['COMPILER_ERROR',1,null,0,false]);
 check('failure/receipt_pin',F['reference/prior_failed_compiler_receipt.json'].pin,failure.compiler_receipt);
 check('failure/log_pin',F['reference/prior_failed_compiler.log'].pin,failure.compiler_log);
 check('failure/receipt_current_guard',[receipt.status,receipt.returncode,receipt.source_sha256,receipt.compiler_log_sha256,receipt.protected_inputs_unchanged,receipt.timeout_seconds,receipt.virtual_memory_limit_bytes],['COMPILER_ERROR',1,failure.source.sha256,failure.compiler_log.sha256,true,60,8589934592]);
 check('failure/prior_protections_equal',receipt.protected_inputs_before,receipt.protected_inputs_after);
 check('failure/prior_protection_count',Object.keys(receipt.protected_inputs_before).length,36);
 check('failure/prior_protection_union',receipt.protected_inputs_before,{...Object.fromEntries(old.destinations.map(x=>[x.path,x.sha256])),[target]:failure.source.sha256});
 const material=V('reference/current_material_derivation.json'),oldSource=F['history/accepted_parent_packet/compile_source/Candidate110SevenCellObstruction.lean.txt'];
 check('failure/material_parent_pin',material.parent_source,oldSource?oldSource.pin:sourcePeer.prior_failed_source);
 check('failure/material_current_pin',material.new_source,src.pin);
 check('failure/material_operation_subject',material.observed_failure_commit,a.prior_failed_compile.verification_commit);
 check('failure/material_source_accepted_not_reproved',root.material_derivation_commit,p.compile_preparation_commit);
 const descriptors=[];
 function visit(v,where){if(!v||typeof v!=='object')return;if(!Array.isArray(v)&&typeof v.path==='string'&&typeof v.sha256==='string'&&Number.isSafeInteger(v.bytes))descriptors.push({where,descriptor:v});for(const[k,x]of Object.entries(v))if(k!=='required_fields'&&x&&typeof x==='object')visit(x,where+'/'+k);}
 for(const name of ['acceptance_contracts.json','original_intake_binding_contract.json','decoder/new_source_contract.json','stdout_export_contract.json'])visit(V(name),name);
 for(const {where,descriptor:d}of descriptors){
  const row=rowMap[d.path];check('descriptor/'+where,pick(row,['sha256','bytes']),pick(d,['sha256','bytes']));
 }
 const dispatchMap={
 plan_sha256:'plan.json',coordinator_sha256:'run_first_compile.py',source_manifest_sha256:'source_manifest.json',restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',requirements_sha256:'requirements.json',harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',workflow_sha256:'workflow.yml.draft',dependency_guard_sha256:'require_actual_dependencies.py',dependency_binding_sha256:'dependency_binding.json',compile_contract_sha256:'compile_source/first_compile_contract.json',acceptance_contracts_sha256:'acceptance_contracts.json',source_api_review_sha256:'compile_source/independent_source_API_review.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',inventory_sha256:'compile_source/harness/import_inventory.json',accepted_import_receipt_sha256:'accepted_imports.json',checkout_payload_index_sha256:'checkout_payload_index.json',checkout_transport_contract_sha256:'checkout_transport_contract.json',Root_source_api_review_sha256:'reference/current_Root_source_API_review.json',producer_sha256:'print_retained_diagnostics.py',decoder_sha256:'decoder/decode_owned_original.js',decoder_contract_sha256:'decoder/new_source_contract.json',decoder_role_projection_sha256:'decoder/role_projection.json',stdout_export_contract_sha256:'stdout_export_contract.json',original_intake_binding_contract_sha256:'original_intake_binding_contract.json'};
 const named=V('metadata/named_dispatch_fields.json'),coordinator=F['run_first_compile.py'].raw;
 check('dispatch/exact_field_count',[Object.keys(dispatchMap).length,named.field_count,request.required_named_dispatch_fields.length],[26,26,26]);
 for(const row of request.required_named_dispatch_fields){
  check('dispatch/'+row.key+'/current_digest',row.value,F[dispatchMap[row.key]].pin.sha256);
  check('dispatch/'+row.key+'/source_expression',coordinator.includes("'"+row.key+"': "+row.expression),true);
  const namedRow=named.fields.find(x=>x.key===row.key);
  check('dispatch/'+row.key+'/named_row',namedRow,{...row,value:row.key==='source_manifest_sha256'?'__CURRENT_SOURCE_MANIFEST_SHA256__':row.value});
  check('dispatch/'+row.key+'/consumer_required_value',request.required_review_fields[row.key],row.value);
 }
 check('dispatch/manifest_self_reference_explicit',named.manifest_value_resolved_by_outer_review_request_after_manifest_freeze,true);
 for(const row of p.compile_source_files)check('compile_source/'+row.path,pick(row,['sha256','bytes']),pick(F['compile_source/'+row.path].pin,['sha256','bytes']));
 check('compile_source/exact_count',p.compile_source_files.length,7);
 check('compile_contract/current_resources',[cr.compiler_timeout_seconds,cr.address_space_limit_bytes,cr.lean_threads,cr.stack_kib],[60,8589934592,1,262144]);
 check('compile_plan/current_resources',[p.first_timeout_seconds,p.address_space_limit_bytes,p.lean_threads,p.stack_kib],[60,8589934592,1,262144]);
 check('scope/first_compile_only',[p.hosted_target_compile_limit,p.old_import_compiles,p.old_proof_replays,p.official_replays,p.fresh_imported_axiom_audits,p.full_kernel_acceptance],[1,0,0,0,0,false]);
 check('scope/future_tuple_null',Object.values(request.actual),Array(Object.keys(request.actual).length).fill(null));
 const boundary=V('source_only_boundary.json');
 check('scope/current_boundary_counts',[boundary.current_protected_paths,boundary.current_payload_locators,boundary.prospective_compile_protection_entries,boundary.accepted_dependencies,boundary.complete_target_closure,boundary.endpoint_count],[44,43,45,13,14,3]);
 check('scope/source_freshness',[boundary.current_source_compiler_calls,boundary.current_object,boundary.full_kernel_acceptance,boundary.execution_authorized],[0,null,false,false]);
 return {schema:'p196.independent.seven_cell.repair1.current_data_checks.v1',records,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,old_checks_replayed:0,subject_evaluations:0};
}
