function verifyFocused385CurrentMetadata(s,d,H,I) {
 const f=s.files,C=s.config,P=s.plan,checks=[];
 const norm=x=>x===undefined?{__undefined:true}:x&&typeof x==='object'?Array.isArray(x)?x.map(norm):Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x; const canon=x=>JSON.stringify(norm(x));
 const eq=(a,b)=>canon(a)===canon(b);
 function ck(id,actual,expected){checks.push({id,pass:eq(actual,expected),actual,expected});}
 const get=p=>JSON.parse(f[p].raw),pin=p=>f[p].pin,root='/workspace/scratch/41adaf5a294f/';
 const inv=get('compile_source/harness/import_inventory.json'),si=get('reference/accepted_source_inventory.json'),req=get('requirements.json'),ex=get('compile_source/harness/execution_inputs.json'),ai=get('accepted_imports.json'),shape=get('expected_official_protection_shape.json'),index=get('checkout_payload_index.json'),transport=get('checkout_transport_contract.json'),contract=get('compile_source/first_compile_contract.json'),bind=get('dependency_binding.json'),ac=get('acceptance_contracts.json'),full=get('reference/PersistentPrefix_FULL_acceptance.json'),api=get('compile_source/independent_source_API_review.json');
 ck('target.exact_pin',H.pinText(f['compile_source/'+C.name+'.lean.txt'].raw),C.source);
 ck('target.current_source_API_pin',pin('compile_source/independent_source_API_review.json'),C.Root);
 ck('target.two_roles_one_exact_body',f['compile_source/independent_source_API_review.json'].raw,f['reference/current_Root_source_API_review.json'].raw);
 ck('target.source_API_authority_count',ac.single_source_API_authority,{authority_count:1,aliases_one_exact_record:true,second_reviewer_claimed:false});
 ck('target.API_bound_record',ac.source_api.required_fields,api);ck('target.Root_API_same_record',ac.Root_source_api.required_fields,api);
 ck('target.API_status',api.status,C.source_API_status);ck('target.API_subject',api.reviewed_commit,C.source_commit);ck('target.API_source',api.source,C.source);
 ck('target.API_uncompiled',[api.compiled,api.object,api.full_kernel_acceptance],[false,null,false]);
 ck('target.API_ordered_endpoints',api.ordered_endpoints,C.qualified_endpoints);
 ck('dependency.Prefix_FULL_pin',pin('reference/PersistentPrefix_FULL_acceptance.json'),C.Prefix_dependency.Root_FULL.record);
 ck('dependency.Prefix_FULL_commit',ac.Prefix_FULL.accepted_commit,C.Prefix_dependency.Root_FULL.commit);
 ck('dependency.Prefix_FULL_status',[full.status,full.full_kernel_acceptance],['FULL',true]);
 ck('dependency.Prefix_source',full.source,C.Prefix_dependency.source);ck('dependency.Prefix_object',full.object,C.Prefix_dependency.observed_object);
 ck('dependency.Prefix_FULL_required_fields',ac.Prefix_FULL.required_fields,full);
 ck('dependency.base13_exact',inv.modules.slice(0,13),JSON.parse(d['compile_source/harness/import_inventory.json'].raw).modules);
 ck('dependency.all14_source_and_runtime_rows',si.modules,inv.modules);ck('dependency.additional_row',inv.modules[13],ac.Prefix_FULL.accepted_row);
 ck('dependency.direct_import',inv.direct_p196_imports,[full.module]);ck('dependency.source_direct_import',si.direct_p196_imports,inv.direct_p196_imports);
 ck('dependency.imports_and_closure',[si.accepted_import_module_count,si.pending_import_module_count,si.target_closure_module_count,inv.accepted_dependency_modules,inv.required_dependency_modules,inv.pending_full_dependency_modules,inv.prospective_total_module_closure],[14,0,15,14,14,0,15]);
 const by=new Map(inv.modules.map(x=>[x.module,x])),seen=new Set(),todo=[...inv.direct_p196_imports];while(todo.length){const n=todo.pop();if(seen.has(n))continue;seen.add(n);if(by.has(n))todo.push(...by.get(n).direct_p196_imports);}
 ck('dependency.graph_exact',Array.from(seen).sort(),Array.from(by.keys()).sort());ck('dependency.target_absent',seen.has(C.module),false);
 const pairs=inv.modules.flatMap(r=>['source','object'].map(k=>({path:root+r[k],sha256:r[k+'_sha256'],bytes:r[k+'_bytes']})));
 ck('dependency.all28_pair_files',ai.protected_files,pairs);ck('dependency.import_receipt_counts',[ai.accepted_dependency_modules,ai.target_closure_modules,ai.protected_files.length],[14,15,28]);
 ck('dependency.pins',bind.accepted_module_pins,Object.fromEntries(inv.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}])));
 for(const[k,p]of Object.entries({source_inventory_sha256:'reference/accepted_source_inventory.json'}))ck('inventory.'+k,inv[k],pin(p).sha256);
 ck('requirements.counts',[req.required_paths,req.destinations.length,new Set(req.destinations.map(x=>x.path)).size,req.distinct_payloads,Object.keys(req.contents).length,req.accepted_dependencies,req.target_closure],[38,38,38,37,37,14,15]);
 ck('requirements.required_bytes',req.required_bytes,req.destinations.reduce((n,r)=>n+r.bytes,0));ck('requirements.unique_bytes',req.unique_bytes,Object.values(req.contents).reduce((n,r)=>n+r.bytes,0));
 const projected=req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));
 ck('protection.execution_fixed',ex.protected_files,projected);ck('protection.official_original',shape.original_fixed_files,projected);ck('protection.official_original_paths',shape.original_fixed_paths,projected.map(x=>x.path));
 ck('protection.counts',[shape.original_fixed_count,shape.newly_bound_count,shape.newly_bound_paths.length,shape.expected_complete_count],[38,23,23,61]);
 const requiredBy=new Map(req.destinations.map(r=>[r.path,r])),oldReq=JSON.parse(d['requirements.json'].raw);
 for(const r of oldReq.destinations.slice(0,28))ck('restoration.unchanged_base.'+r.path,requiredBy.get(r.path),r);
 for(const r of pairs){const a=requiredBy.get(r.path);ck('restoration.pair.'+r.path,a&&{path:a.path,sha256:a.sha256,bytes:a.bytes},r);}
 for(const r of req.destinations){const a=req.contents[r.content_key];ck('restoration.locator.'+r.path,a&&[a.sha256,a.bytes],[r.sha256,r.bytes]);if(a&&a.kind==='git_blob')ck('restoration.checkout_alias.'+r.path,pin('checkout_payloads/'+a.sha256),{bytes:a.bytes,sha256:a.sha256,git_blob:a.blob});}
 const runtime=root+C.runtime+'/';
 const epairs=[['accepted_imports.json','accepted_imports.json'],['accepted_dependencies/accepted_source_inventory.json','reference/accepted_source_inventory.json'],['accepted_dependencies/native_cnf_verification.json','reference/native_cnf_verification.json'],['accepted_dependencies/native_cnf_canonical_summary.json','reference/native_cnf_canonical_summary.json'],['source_api_review.json','compile_source/independent_source_API_review.json'],['source_Root_API_review.json','reference/current_Root_source_API_review.json'],['reviewed_input/'+C.name+'.lean.txt','compile_source/'+C.name+'.lean.txt'],['accepted_dependencies/PersistentPrefix_FULL_acceptance.json','reference/PersistentPrefix_FULL_acceptance.json']];
 for(const[rel,p]of epairs){const r=requiredBy.get(runtime+rel);ck('restoration.evidence.'+p,r&&[r.bytes,r.sha256],[pin(p).bytes,pin(p).sha256]);}
 ck('restoration.execution_counts',[ex.dependency_count,ex.complete_closure_count],[14,15]);ck('restoration.execution_requirements_sha',ex.requirements_sha256,pin('requirements.json').sha256);ck('restoration.execution_inventory_sha',ex.import_inventory_sha256,pin('compile_source/harness/import_inventory.json').sha256);
 const erows=Object.values(req.contents).filter(r=>r.kind==='git_blob').map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256)),tb=[];
 for(const r of erows)tb.push(...H.utf8Bytes('100644 '+r.sha256+'\0'),...r.git_blob.match(/../g).map(x=>parseInt(x,16)));
 const tree=H.sha1Bytes([...H.utf8Bytes('tree '+tb.length+'\0'),...tb]);
 ck('checkout.exact_entries',index.entries,erows);ck('checkout.entry_count',index.entry_count,22);ck('checkout.byte_sum',index.total_payload_bytes,erows.reduce((n,r)=>n+r.bytes,0));ck('checkout.maximum',index.maximum_payload_bytes,Math.max(...erows.map(r=>r.bytes)));ck('checkout.tree',index.git_tree,tree);
 ck('checkout.current_plan',[P.checkout_payload_count,P.checkout_payload_bytes,P.checkout_maximum_payload_bytes,P.checkout_payload_tree],[22,index.total_payload_bytes,index.maximum_payload_bytes,tree]);
 ck('checkout.current_transport',[transport.accepted_dependency_modules,transport.complete_target_closure,transport.current_records.paths,transport.current_records.payloads,transport.current_records.prospective_compile_protection_entries,transport.current_records.prospective_official_protection_entries],[14,15,38,37,39,61]);
 ck('checkout.transport_payloads',[transport.checkout.unique_payloads,transport.checkout.total_payload_bytes,transport.checkout.maximum_payload_bytes,transport.checkout.git_tree],[22,index.total_payload_bytes,index.maximum_payload_bytes,tree]);
 ck('source.contract_counts',[contract.accepted_dependencies,contract.target_closure,contract.protected_paths,contract.prospective_compile_protection_entries,contract.prospective_official_protection_entries],[14,15,38,39,61]);
 ck('source.contract_status',contract.status,P.status);
 for(const[k,p]of Object.entries(s.plan_key_paths))ck('plan.hash.'+k,P[k],pin(p).sha256);
 for(const[k,p]of Object.entries({harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',inventory_sha256:'compile_source/harness/import_inventory.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',requirements_sha256:'requirements.json',accepted_import_receipt_sha256:'accepted_imports.json'}))ck('contract.hash.'+k,contract[k],pin(p).sha256);
 ck('plan.counts',[P.accepted_dependencies,P.required_dependencies,P.target_closure,P.physical_import_paths,P.protected_paths,P.distinct_payloads,P.prospective_compile_protection_entries,P.prospective_official_protection_entries],[14,14,15,28,38,37,39,61]);
 ck('plan.no_pending_dependencies',[P.pending_full_dependencies,P.source_api_review_pending,P.direct_full_acceptance_pending],[0,false,false]);ck('plan.namespace',P.namespace,C.namespace);
 ck('plan.source',[P.source_bytes,P.source_sha256,P.source_git_blob],[C.source.bytes,C.source.sha256,C.source.git_blob]);
 ck('plan.single_authority',[P.source_API_unique_authority_count,P.source_API_roles_alias,P.source_api_review_commit,P.Root_source_API_commit],[1,true,C.Root_commit,C.Root_commit]);
 ck('plan.actual_nulls',[P.actual_source_commit,P.actual_run_id,P.actual_job_id,P.actual_object,P.actual_compile_receipt,P.actual_kernel_receipt,P.actual_axiom_receipt],[null,null,null,null,null,null,null]);
 ck('plan.execution_zero',[P.compiler_calls,P.checker_calls,P.decoder_calls,P.original_requests,P.workflow_activations,P.ref_mutations],[0,0,0,0,0,0]);
 ck('limits.plan',[P.first_timeout_seconds,P.same_object_kernel_timeout_seconds,P.fresh_imported_axiom_audit_timeout_seconds,P.address_space_limit_bytes,P.lean_threads,P.stack_kib,P.warning_as_error],[120,120,60,8589934592,1,262144,true]);
 ck('limits.compile_contract',[contract.compiler_timeout_seconds,contract.same_object_kernel_timeout_seconds,contract.fresh_imported_axiom_audit_timeout_seconds,contract.address_space_limit_bytes,contract.lean_threads,contract.stack_kib,contract.warning_as_error],[120,120,60,8589934592,1,262144,true]);
 ck('stages.once',[P.planned_new_target_compiles,P.planned_same_object_kernel_replays,P.planned_fresh_imported_axiom_audits,P.planned_fresh_endpoint_count],[1,1,1,5]);
 const ep=get('compile_source/harness/endpoint_plan.json');ck('endpoints.current_order',ep.endpoints.map(x=>x.qualified_name),C.qualified_endpoints);ck('endpoints.plan',P.endpoints,C.qualified_endpoints);
 const src=f['compile_source/'+C.name+'.lean.txt'].raw,prints=src.split('\n').filter(l=>l.startsWith('#print axioms ')).map(l=>l.slice(14).trim());
 ck('endpoints.unchanged_source_prints',prints,C.endpoints);ck('endpoints.fresh_query',P.fresh_imported_audit_query,'import '+C.module+'\n'+C.qualified_endpoints.map(x=>'#print axioms '+x+'\n').join(''));
 const par=get('history/parent_source_inventory.json'),workflow=f['workflow.yml.draft'].raw;
 ck('parent.identity',[par.commit,par.tree,par.prefix,par.file_count],[C.source_commit,C.source_tree,C.source_prefix,20]);ck('parent.plan',[P.parent_source_prefix,P.parent_source_files],[C.source_prefix,20]);
 ck('parent.sparse_and_upload_exact_twice',workflow.split(C.source_prefix).length-1,2);
 for(const row of par.files)ck('parent.prepared_alias.'+row.path,pin('prepared_source/'+row.path),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
 for(const path of ['download_bootstrap_artifacts.py','restore_runtime_portable.py'])ck('bootstrap.two_aliases.'+path,pin(path),pin('helpers/'+path));
 for(const row of P.compile_source_files)ck('compile_preparation.identity.'+row.path,pin('compile_source/'+row.path),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
 const named=get('metadata/named_dispatch_fields.json'),dispatch=get('activation_dispatch_contract.json');
 ck('dispatch.count',[named.field_count,named.bindings.length,dispatch.bindings.length],[27,27,27]);ck('dispatch.current_source_pin',named.source,pin('run_first_compile.py'));ck('dispatch.same_bindings',dispatch.bindings,named.bindings);
 for(const r of named.bindings){if(r.path==='source_manifest.json')ck('dispatch.manifest_self_excluded',r.identity,null);else ck('dispatch.identity.'+r.field,r.identity,pin(r.path));}
 ck('dispatch.inert',[dispatch.expected_parent,dispatch.independent_review_sha256,dispatch.actual_source_commit,dispatch.actual_run_id,dispatch.actual_job_id,dispatch.execution_authorized],[null,null,null,null,null,false]);
 ck('dispatch.typed_request_counts',[dispatch.required_review_fields_count,dispatch.required_decoder_review_fields_count],[Object.keys(s.outer_operations_fields).length,Object.keys(s.outer_decoder_fields).length]);
 const dec=get('owned_decoder/binding_contract.json'),role=get('owned_decoder/role_projection.json'),out=get('stdout_export_contract.json'),intake=get('original_intake_contract.json');
 ck('decoder.current_scope',[dec.scope.module,dec.scope.source,dec.scope.accepted_dependencies,dec.scope.prospective_target_closure,dec.scope.pending_FULL_dependencies],[C.module,C.source,14,15,0]);
 ck('decoder.current_Full_import_count',out.current_genuine_FULL_dependencies,14);
 ck('decoder.function',dec.function_name,C.decoder_function);ck('decoder.protocol',[dec.protocol,role.protocol,out.protocol,intake.protocol],[C.protocol,C.protocol,C.protocol,C.protocol]);
 ck('decoder.role_counts',[dec.role_count,dec.roles.length,role.role_count,role.roles.length,out.role_count,out.roles.length,intake.role_count],[37,37,37,37,37,37,37]);
 ck('decoder.role_order',dec.roles.map(x=>x.role),role.roles.map(x=>x.role));ck('producer.role_order',out.roles.map(x=>x.role),role.roles.map(x=>x.role));
 const js=f['owned_decoder/decode_owned_original.js'].raw,py=f['print_retained_diagnostics.py'].raw,oldJS=d['owned_decoder/decode_owned_original.js'].raw;
 let lastJS=-1,lastPY=-1;
 for(const r of role.roles){const jline="['"+r.role+"',"+r.javascript_expression+"]",pline="('"+r.role+"', "+r.python_expression+", "+r.python_root+")",ji=js.indexOf(jline),pi=py.indexOf(pline);
 ck('roles.JS_literal.'+r.role,ji>=0,true);ck('roles.Python_literal.'+r.role,pi>=0,true);ck('roles.ordered.'+r.role,ji>lastJS&&pi>lastPY,true);lastJS=ji;lastPY=pi;
 const mt=r.javascript_expression.match(/^([A-Z]+)\+'([^']*)'$/);ck('roles.path.'+r.role,mt?role.variables[mt[1]]+mt[2]:null,r.canonical_expected_path);
 }
 const descs=[
 [dec.decoder,'owned_decoder/decode_owned_original.js'],[dec.producer,'print_retained_diagnostics.py'],[role.decoder,'owned_decoder/decode_owned_original.js'],[role.producer,'print_retained_diagnostics.py'],[out.producer,'print_retained_diagnostics.py'],[intake.decoder,'owned_decoder/decode_owned_original.js'],[intake.producer,'print_retained_diagnostics.py'],[intake.fixed_role_projection,'owned_decoder/role_projection.json'],[dec.current_role_projection,'owned_decoder/role_projection.json'],[transport.checkout.index,'checkout_payload_index.json'],[transport.requirements,'requirements.json'],[ac.source_inventory,'reference/accepted_source_inventory.json'],[ac.source_api.actual_review,'compile_source/independent_source_API_review.json'],[ac.Root_source_api.actual_review,'reference/current_Root_source_API_review.json'],[ac.Prefix_FULL.actual_review,'reference/PersistentPrefix_FULL_acceptance.json']];
 for(const[r,p]of descs)ck('descriptors.'+p+'.'+descs.indexOf(descs.find(x=>x[0]===r)),[r.path,r.bytes,r.sha256],[p,pin(p).bytes,pin(p).sha256]);
 ck('decoder.current_guard',dec.current_dependency_guard_sha256,pin('require_actual_dependencies.py').sha256);
 ck('decoder.bounds',[dec.maximum_file_bytes,dec.maximum_total_bytes,dec.maximum_original_utf8_bytes,dec.chunk_bytes],[4194304,16777216,67108864,3072]);
 ck('producer.bounds',[out.maximum_file_bytes,out.maximum_total_bytes,out.maximum_original_utf8_bytes,out.chunk_bytes],[4194304,16777216,67108864,3072]);
 function span(raw,a,b){const i=raw.indexOf(a),j=raw.indexOf(b,i+a.length);return i>=0&&j>i?raw.slice(i,j):null;}
 const spans=[['sha256Bytes','function sha256Bytes','function decode'],['encode','  function encode','  function decode'],['decode','  function decode','  const ROOT='],['sameObject','  function sameObject','  function header'],['header','  function header','  const files=']];
 for(const[name,a,b]of spans)ck('decoder.helper_exact.'+name,span(js,a,b),span(oldJS,a,b));
 const whole=span(js,'  const MAX_ORIGINAL_LOG_UTF8_BYTES=','  const alphabet='),oldWhole=span(oldJS,'  const MAX_ORIGINAL_LOG_UTF8_BYTES=','  const alphabet=');
 ck('decoder.whole_UTF8_gate_exact',whole,oldWhole);ck('decoder.whole_gate_precedes_JSON',js.indexOf('const MAX_ORIGINAL_LOG_UTF8_BYTES')<js.indexOf('JSON.parse'),true);
 ck('decoder.original_bindings_null',[dec.actual_provider_workspace,dec.actual_source_commit,dec.actual_run_id,dec.actual_job_id,dec.actual_attempt,dec.actual_log_sha256,dec.actual_log_bytes,dec.actual_original_binding_review],[null,null,null,null,null,null,null,null]);
 ck('decoder.calls_zero',[dec.original_log_requests,dec.decoder_invocations,dec.artifact_reads,intake.original_log_requests,intake.decoder_invocations,intake.archive_reads],[0,0,0,0,0,0]);
 ck('intake.frozen_budgets',[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget],[1,1,0]);
 ck('intake.future_workspace',intake.actual_workspace,null);ck('intake.workspace_expected_only',role.expected_workspace_is_not_actual_binding,true);
 const sourceFragments={
 'require_actual_dependencies.py':[
 ["binding['source_bytes'] == plan['source_bytes'] == 11988",'target size'],
 ["source_review['schema'] == 'p196.independent.focused385.two_site_repair1.source_API.v1'",'actual source API schema'],
 ["source_review['compiled'] is False and source_review['object'] is None",'uncompiled target'],
 ["root_review == source_review and root_review_raw == source_review_raw",'exact aliases'],
 ["'authority_count': 1, 'aliases_one_exact_record': True, 'second_reviewer_claimed': False",'one review authority'],
 ["prefix_full['status'] == 'FULL' and prefix_full['full_kernel_acceptance'] is True",'actual Prefix FULL gate'],
 ["len(source_rows) == len(original_by_name) == len(rows) == len(by_name) == 14",'fourteen import rows'],
 ["inventory['prospective_total_module_closure'] == 15",'fifteen closure'],
 ["binding['distinct_payloads'] == len(contents) == 37",'37 payloads'],
 ["len(import_receipt['protected_files']) == 28",'28 protected pair files'],
 ["transport['checkout']['unique_payloads'] == 22",'22 checkout blobs']],
 'restore_inputs.py':[
 ["CHECKOUT_TREE = '"+index.git_tree+"'",'exact checkout tree'],
 ['CHECKOUT_INDEX_BYTES = '+pin('checkout_payload_index.json').bytes,'exact index length'],
 ["index['total_payload_bytes'] == "+index.total_payload_bytes,'exact total'],
 ["index['maximum_payload_bytes'] == "+index.maximum_payload_bytes,'exact maximum'],
 ["len(contents) == int('37')",'37 payloads'],
 ["requirements['required_paths'] == int('38')",'38 restoration paths']],
 'compile_source/harness/compile_new_module.py':[
 ['data["accepted_dependency_modules"]!=14 or data["target_closure_modules"]!=15','import receipt closure'],
 ['extra["dependency_count"]!=14 or extra["complete_closure_count"]!=15','execution input closure'],
 ['len(rows)!=38 or len({row["path"] for row in rows})!=38','38 original protections'],
 [pin('compile_source/harness/execution_inputs.json').sha256,'execution-input literal']],
 'install_new_source.py':[
 [pin('compile_source/first_compile_contract.json').sha256,'compile-contract literal'],
 ["contract['protected_paths']==38",'38 installed protections'],[C.status,'compile status']],
 'run_first_compile.py':[
 ["PLAN_SHA = '"+pin('plan.json').sha256+"'",'exact plan literal'],
 ["PROTECTED_COUNT = int('38')",'38 original protections'],
 ["len(parent_inventory['files']) == 20",'20 source files'],
 ["len(new_closure) == 15",'15 target closure'],
 ["'accepted_dependencies': 14",'compiled report dependency count'],
 [C.status,'exact plan status']],
 'official/run_same_object.py':[
 ['SOURCE_BYTES = 11988','source size'],
 ["inventory['prospective_total_module_closure'] == 15 and len(inventory['modules']) == 14",'same fourteen accepted imports'],
 ["len(inputs['protected_files']) == int('38')",'original 38'],
 ["len(original) == int('39')",'compile 39'],
 ["len(before) == int('61')",'official 61'],
 ['fresh_endpoint_audits=5','five keyword-form endpoint audits'],
 ["'fresh_endpoint_audits': 5",'five report endpoint audits']]
 };
 for(const[p,rows]of Object.entries(sourceFragments))for(const[fragment,label]of rows)ck('program.current_literal.'+p+'.'+label,f[p].raw.includes(fragment),true);
 for(const p of ['restore_inputs.py','install_new_source.py','compile_source/harness/compile_new_module.py','run_first_compile.py','official/run_same_object.py'])ck('program.current_identity.'+p,H.pinText(f[p].raw),pin(p));
 ck('program.generic_official_helper_unchanged',pin('official/replay_owned_module.py'),d['official/replay_owned_module.py'].pin);
 ck('program.derived_count',Object.keys(s.derivations).length,10);
 for(const[p,r]of Object.entries(s.derivations)){ck('derivative.current_pin.'+p,r.current_pin,pin(p));ck('derivative.donor_pin.'+p,r.donor_pin,d[p].pin);ck('derivative.inverse_retained.'+p,r.inverse_exact,true);ck('derivative.not_evaluated.'+p,r.subject_program_evaluated,false);}
 ck('metadata.single_authority_legacy_flag',P.source_API_roles_alias_one_exact_Root_record,true);
 ck('metadata.finding01_scope_counts',[transport.accepted_dependency_modules,transport.complete_target_closure,transport.current_records.paths,transport.current_records.payloads,transport.current_records.prospective_compile_protection_entries,transport.current_records.prospective_official_protection_entries,dec.scope.accepted_dependencies,dec.scope.prospective_target_closure,out.current_genuine_FULL_dependencies],[14,15,38,37,39,61,14,15,14]);
 ck('metadata.target_source_never_changed',pin('compile_source/'+C.name+'.lean.txt'),I.source.pin);
 ck('metadata.execution_unapproved',[P.execution_authorized,dec.execution_authorized,intake.execution_authorized,contract.execution_authorized],[false,false,false,false]);
 const passed=checks.filter(x=>x.pass).length;
 return{schema:'p196.focused385.current_metadata_review.v1',status:passed===checks.length?'PASS_NEW_CURRENT_SOURCE_DATA_BINDINGS':'CURRENT_FINDINGS_RETAINED',passed,failed:checks.length-passed,checks,source:s.config.source,source_API:s.config.Root,Prefix_FULL:s.config.Prefix_dependency.Root_FULL,programs_evaluated:0,accepted_validator_replays:0,proof_or_physical_calls:0,scope:'New current source/data bindings only. Existing donor semantic proofs, prior source/API comparisons and old execution outcomes are adopted without replay.'};
}
