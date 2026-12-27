return function validateFiniteLabelPreparation(input,H) {
  const records=[];
  const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
  const same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
  function eq(name,got,want){records.push({name,pass:same(got,want),got,want});}
  function yes(name,value){eq(name,Boolean(value),true);}
  const F=input.files,A=input.aliases,C=input.config;
  const raw=p=>{if(!F[p]||typeof F[p].raw!=='string')throw Error('Missing source text '+p);return F[p].raw;};
  const j=p=>JSON.parse(raw(p));
  const pin=p=>H.pinText(raw(p));
  const plan=j('plan.json'),requirements=j('requirements.json'),oldRequirements=j('reference/accepted_pool_compile/requirements.json');
  const inventory=j('compile_source/harness/import_inventory.json'),oldInventory=j('reference/accepted_pool_compile/compile_source/harness/import_inventory.json');
  const endpoint=j('compile_source/harness/endpoint_plan.json'),api=j('compile_source/independent_source_API_review.json');
  const full=j('reference/pool_full_acceptance.json'),inputs=j('compile_source/harness/execution_inputs.json'),accepted=j('accepted_imports.json');
  const index=j('checkout_payload_index.json'),oldIndex=j('reference/accepted_pool_compile/checkout_payload_index.json');
  const shape=j('expected_official_protection_shape.json'),dispatch=j('activation_dispatch_contract.json');
  for(const [path,f]of Object.entries(F)){eq('raw identity '+path,pin(path),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob});}
  for(const [path,a]of Object.entries(A)){
    eq('alias canonical path '+path,a.path,path);
    yes('alias complete exact identity '+path,/^[0-9a-f]{40}$/.test(a.git_blob)&&/^[0-9a-f]{64}$/.test(a.sha256)&&Number.isInteger(a.bytes)&&a.bytes>=0);
    if(F[path])eq('retained text versus alias '+path,pin(path),{bytes:a.bytes,sha256:a.sha256,git_blob:a.git_blob});
  }
  eq('unchanged mathematical source',pin('compile_source/NativeFiniteLabelAgreement.lean.txt'),C.source);
  eq('target has no print-axiom additions',raw('compile_source/NativeFiniteLabelAgreement.lean.txt').includes('#print axioms'),false);
  eq('direct P196 import',raw('compile_source/NativeFiniteLabelAgreement.lean.txt').split('\n').filter(l=>l.startsWith('import P196.')),['import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport']);
  eq('source API status',api.status,'PASS_NATIVE_FINITE_LABEL_AGREEMENT_SOURCE_API');
  for(const [key,value]of Object.entries({reviewed_commit:C.source_commit,module:C.module,source_sha256:C.source.sha256,source_bytes:9623,source_git_blob:C.source.git_blob,endpoint_count:2,endpoints:C.endpoints,accepted_dependency_modules:33,accepted_import_module_count:33,pending_dependency_modules:0,complete_target_closure:34,prospective_total_module_closure:34,source_only:true,execution_authorized:false,target_compiled:false}))eq('current source API '+key,api[key],value);
  eq('Pool FULL status',full.status,'PASS_NATIVE_LOOKUP_POOL_TRANSPORT_ORIGINAL_FULL_ACCEPTANCE');
  eq('Pool FULL actual schema',full.schema,'p196.root.native_lookup_pool_transport.original_full_acceptance.v1');
  eq('Pool genuine Root FULL',full.root_full_adoption,true);
  eq('Pool FULL exact pin',pin('reference/pool_full_acceptance.json'),{bytes:C.pool_full.bytes,sha256:C.pool_full.sha256,git_blob:C.pool_full.git_blob});
  eq('Pool original source',full.source,{git_blob:'32884fc9115771c4785d0ca0ecc64678369396e0',sha256:'bbc2646384a63fa6433809b657691551a3b56ae4129c95e294178b0d5dc59959',bytes:6763});
  eq('Pool original object',full.object,{git_blob:'30f29d6fb2fec250dbd48f5a78946305536ccbc7',sha256:'4a02d14ad7d4ba74058727fc88ee9137b5ff53bdeb6bfbf97da23bd03689e4f4',bytes:241712});
  for(const [key,value]of Object.entries({accepted_imports:32,total_closure:33,official_kernel_returncode:0,imported_axiom_returncode:0,source_commit:'fc27e0512d87868278a9c71c9e7e983b637a3177',run_id:52005736406,job_id:160796161820,attempt:1}))eq('Pool actual selector '+key,full[key],value);
  eq('Pool old closed log',full.actual_intake_closed.log_requests,1);eq('Pool old closed decoder',full.actual_intake_closed.decoder_invocations,1);eq('Pool archive unread',full.actual_intake_closed.artifact_reads,0);
  const oldPlan=j('reference/accepted_pool_compile/plan.json');
  eq('Pool ordered endpoints unchanged',full.ordered_endpoints,oldPlan.endpoints);
  eq('Pool ordered-axiom object keys',Object.keys(full.ordered_axioms).sort(),[...oldPlan.endpoints].sort());
  for(const [ep,values]of Object.entries(full.ordered_axioms))yes('Pool accepted axioms '+ep,values.every(v=>['propext','Classical.choice','Quot.sound'].includes(v)));
  const oldRows=Object.fromEntries(oldInventory.modules.map(r=>[r.module,r])),rows=Object.fromEntries(inventory.modules.map(r=>[r.module,r]));
  eq('current accepted dependency count',inventory.modules.length,33);eq('old accepted dependency count',oldInventory.modules.length,32);
  eq('current closure',inventory.prospective_total_module_closure,34);eq('current pending count',inventory.pending_full_dependency_modules,0);
  eq('current direct imports',inventory.direct_p196_imports,['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport']);
  eq('current standard imports',inventory.direct_standard_imports,['Init.Data.List.OfFn']);
  for(const [name,row]of Object.entries(oldRows))eq('retained old dependency row '+name,rows[name],row);
  eq('sole new dependency',[...Object.keys(rows)].filter(k=>!oldRows[k]),['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport']);
  const pool=rows['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport'];
  eq('new source pair hash',pool.source_sha256,full.source.sha256);eq('new source pair bytes',pool.source_bytes,6763);
  eq('new object pair hash',pool.object_sha256,full.object.sha256);eq('new object pair bytes',pool.object_bytes,241712);
  eq('new pair imports',pool.direct_p196_imports,oldInventory.direct_p196_imports);
  const reached=new Set(),todo=[...inventory.direct_p196_imports];while(todo.length){const name=todo.pop();if(reached.has(name))continue;yes('reachable import exists '+name,!!rows[name]);if(!rows[name])continue;reached.add(name);todo.push(...rows[name].direct_p196_imports);}
  eq('exact transitive closure',[...reached].sort(),Object.keys(rows).sort());
  const expectedFiles=[];
  for(const [name,row]of Object.entries(rows))for(const [kind,ext]of [['source','.lean'],['object','.olean']]){
    eq('canonical pair path '+name+' '+kind,row[kind],'anchored_successor_normalization/native/lean/'+name.replaceAll('.','/')+ext);
    expectedFiles.push({path:C.workspace_root+'/'+row[kind],sha256:row[kind+'_sha256'],bytes:row[kind+'_bytes']});
  }expectedFiles.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  eq('exact 66 accepted physical paths',accepted.protected_files,expectedFiles);
  eq('accepted scope',[accepted.accepted_dependency_modules,accepted.required_dependency_modules,accepted.pending_full_dependency_modules,accepted.target_closure_modules],[33,33,0,34]);
  const oldDest=Object.fromEntries(oldRequirements.destinations.map(r=>[r.path,r])),dest=Object.fromEntries(requirements.destinations.map(r=>[r.path,r]));
  eq('old 86 destination count',Object.keys(oldDest).length,86);eq('current 94 destination count',Object.keys(dest).length,94);
  eq('unique current destinations',requirements.destinations.length,94);
  for(const [path,row]of Object.entries(oldDest))eq('preserved old destination '+path,dest[path],row);
  for(const [key,value]of Object.entries(oldRequirements.contents))eq('preserved old content locator '+key,requirements.contents[key],value);
  eq('all 85 old payloads',Object.keys(oldRequirements.contents).length,85);eq('current 93 payloads',Object.keys(requirements.contents).length,93);
  eq('same runtime artifacts',requirements.artifacts,oldRequirements.artifacts);eq('same runtime descriptor',requirements.runtime,oldRequirements.runtime);
  const additions=j('restoration_additions.json').additions;
  eq('eight additive rows',additions.length,8);
  for(const add of additions){eq('explicit new destination '+add.destination,dest[add.destination],add.row);eq('explicit new locator '+add.destination,requirements.contents[add.row.content_key],add.content);eq('new destination was absent '+add.destination,Object.hasOwn(oldDest,add.destination),false);const entry=A[add.package_path]||F[add.package_path];yes('new alias is present '+add.package_path,!!entry);if(entry)eq('new alias identity '+add.package_path,{git_blob:entry.git_blob,sha256:entry.sha256,bytes:entry.bytes},{git_blob:add.content.blob,sha256:add.content.sha256,bytes:add.content.bytes});}
  const expected=Object.values(dest).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0).map(({path,sha256,bytes})=>({path,sha256,bytes}));
  eq('new protected input list',inputs.protected_files,expected);
  eq('new input scope',[inputs.dependency_count,inputs.complete_closure_count],[33,34]);
  for(const row of expectedFiles)eq('each imported pair protected '+row.path,dest[row.path]&&{path:dest[row.path].path,sha256:dest[row.path].sha256,bytes:dest[row.path].bytes},row);
  const checkout=Object.fromEntries(index.entries.map(r=>[r.sha256,r]));
  eq('unique checkout count',Object.keys(checkout).length,63);eq('listed checkout count',index.entries.length,63);
  for(const row of oldIndex.entries)eq('old checkout retained '+row.sha256,checkout[row.sha256],row);
  eq('old checkout count',oldIndex.entries.length,55);
  for(const row of index.entries){const alias=A['checkout_payloads/'+row.sha256];eq('checkout published alias identity '+row.sha256,alias&&{bytes:alias.bytes,git_blob:alias.git_blob,sha256:alias.sha256},row);}
  eq('checkout byte total',index.entries.reduce((s,r)=>s+r.bytes,0),6970644);
  eq('checkout declared byte total',index.total_payload_bytes,6970644);eq('checkout tree pin',index.git_tree,'6b9db8b91b5a7262635fdf31b8bd536640f7a219');
  const treeBytes=[];for(const row of [...index.entries].sort((a,b)=>a.sha256<b.sha256?-1:1)){treeBytes.push(...H.utf8Bytes('100644 '+row.sha256+'\0'));for(let i=0;i<40;i+=2)treeBytes.push(parseInt(row.git_blob.slice(i,i+2),16));}
  eq('exact flat checkout Git tree',H.sha1Bytes([...H.utf8Bytes('tree '+treeBytes.length+'\0'),...treeBytes]),index.git_tree);
  eq('checkout requirement binding',index.origin_requirements.sha256,pin('requirements.json').sha256);
  const targets={'restorer_sha256':'restore_inputs.py','installer_sha256':'install_new_source.py','requirements_sha256':'requirements.json','harness_sha256':'compile_source/harness/compile_new_module.py','execution_inputs_sha256':'compile_source/harness/execution_inputs.json','workflow_sha256':'workflow.yml.draft','dependency_guard_sha256':'require_actual_dependencies.py','compile_contract_sha256':'compile_source/first_compile_contract.json','endpoint_plan_sha256':'compile_source/harness/endpoint_plan.json','inventory_sha256':'compile_source/harness/import_inventory.json','accepted_import_receipt_sha256':'accepted_imports.json','checkout_payload_index_sha256':'checkout_payload_index.json','checkout_transport_contract_sha256':'checkout_transport_contract.json','restoration_additions_sha256':'restoration_additions.json','official_wrapper_sha256':'official/run_same_object.py','official_helper_sha256':'official/replay_owned_module.py','stdout_producer_sha256':'print_retained_diagnostics.py','owned_decoder_source_sha256':'owned_decoder/decode_owned_original.js','owned_decoder_contract_sha256':'owned_decoder/binding_contract.json','expected_official_protection_shape_sha256':'expected_official_protection_shape.json'};
  for(const [key,path]of Object.entries(targets))eq('current plan pin '+key,plan[key],pin(path).sha256);
  for(const [key,value]of Object.entries({accepted_dependencies:33,required_dependencies:33,pending_full_dependencies:0,target_closure:34,protected_paths:94,distinct_payloads:93,prospective_compile_protection_entries:95,prospective_official_protection_entries:117,checkout_payload_count:63,first_timeout_seconds:60,official_timeout_per_step:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:2,target_axiom_print_commands:0,target_source_modified_for_audit:false,full_kernel_acceptance:false,source_only:true,execution_authorized:false}))eq('plan scope '+key,plan[key],value);
  for(const [key,value]of Object.entries(plan))if(key.startsWith('actual_')||['independent_hosted_review','independent_decoder_review'].includes(key))eq('future plan binding null '+key,value,null);
  for(const key of ['compiler_calls','official_replays','fresh_imported_axiom_audits','original_log_requests','decoder_invocations','artifact_reads','old_import_compiles','old_proof_replays'])eq('no preparation invocation '+key,plan[key],0);
  eq('two exact endpoints',endpoint.endpoints.map(r=>r.qualified_name),C.endpoints);eq('two endpoint count',endpoint.endpoint_count,2);
  eq('exact imported query',plan.fresh_imported_audit_query,'import '+C.module+'\n'+C.endpoints.map(ep=>'#print axioms '+ep).join('\n')+'\n');
  eq('expected original verification shape',shape.original_fixed_files,expected);
  eq('exact new original verification names',new Set(shape.newly_bound_paths.map(r=>r.path)).size,23);
  eq('complete original verification shape',new Set([...shape.original_fixed_files.map(r=>r.path),...shape.newly_bound_paths.map(r=>r.path)]).size,117);
  const coord=raw('run_first_compile.py'),wrapper=raw('official/run_same_object.py'),helper=raw('official/replay_owned_module.py'),restore=raw('restore_inputs.py'),harness=raw('compile_source/harness/compile_new_module.py');
  yes('coordinator exact current PLAN_SHA',coord.includes("PLAN_SHA = '"+pin('plan.json').sha256+"'"));
  yes('coordinator exact status consumed',coord.includes("plan['status'] == '"+plan.status+"'"));
  yes('restorer exact 94 and 93',restore.includes("len(rows) == len({x['path'] for x in rows}) == int('94') and len(contents) == int('93')"));
  yes('restorer actual 33 pairs',restore.includes("'source_object_import_pairs': 33"));
  yes('restorer exact requirements',restore.includes("REQUIREMENTS_SHA = '"+pin('requirements.json').sha256+"'"));
  yes('restorer exact checkout tree',restore.includes("CHECKOUT_TREE = '"+index.git_tree+"'"));
  yes('harness exact new map count',harness.includes('if len(rows)!=94 or len({row["path"] for row in rows})!=94'));
  yes('harness exact 33-pair receipt',harness.includes('data["accepted_dependency_modules"]!=33'));
  yes('harness target-only module',harness.includes('if args.module not in {"'+C.module+'"}'));
  yes('helper two 60-second settings',helper.includes("'timeout_per_step':60")&&helper.includes('timeout=60,preexec_fn=limits'));
  yes('helper exact fresh audit limits',helper.includes("'-j1','-s262144','-DwarningAsError=true'"));
  yes('wrapper exact source length',wrapper.includes('SOURCE_BYTES = 9623'));
  yes('wrapper exact 117 shape',wrapper.includes("len(before) == 117 and plan['prospective_official_protection_entries'] == 117"));
  yes('wrapper exact required status',wrapper.includes(plan.required_review_status));
  yes('new decoder source gate',coord.includes("review['decoder_source_reviewed'] is True")&&coord.includes("review['decoder_status'] == plan['required_decoder_status']"));
  yes('wrapper independent actual acceptance pending',wrapper.includes("'independent_actual_acceptance_pending': True, 'root_full_acceptance': False"));
  yes('wrapper separate stage receipts',wrapper.includes("G / (kind + '_receipt.json')")&&wrapper.includes("'original_compile_receipt_sha256': binding['compile_receipt_sha256']"));
  yes('original prior map retained through all stages',coord.includes("old_snapshot(inputs) == old, 'All historical inputs remain unchanged after all three stages'"));
  yes('one main compiler child call',coord.split("child(plan['compiler_command']").length===2);
  yes('one owned official wrapper child command',coord.split("'FIRST_SAME_OBJECT_KERNEL_AND_FRESH_IMPORTED_AXIOM_AUDIT'").length===2);
  yes('failed stage stops without retry',coord.includes("'no_automatic_retry': True"));
  for(const name of ['download_bootstrap_artifacts.py','restore_runtime_portable.py'])eq('top-level bootstrap helper exact '+name,pin('helpers/'+name),pin('reference/accepted_pool_compile/helpers/'+name));
  eq('all seven current compile files',plan.compile_source_files.length,7);
  for(const row of plan.compile_source_files)eq('compile file literal '+row.path,{bytes:row.bytes,sha256:row.sha256},{bytes:pin('compile_source/'+row.path).bytes,sha256:pin('compile_source/'+row.path).sha256});
  eq('24 actual dispatch digest keys',Object.keys(dispatch.digest_bindings).length,24);
  for(const [key,value]of Object.entries(dispatch.digest_bindings)){
    if(key==='source_manifest_sha256')eq('manifest dispatch is explicitly late-bound',value,{derive:'sha256(exact current source_manifest.json raw bytes)',bound_by:'review_request.json'});
    else eq('dispatch exact '+key,value,key==='plan_sha256'?pin('plan.json').sha256:key==='coordinator_sha256'?pin('run_first_compile.py').sha256:plan[key]);
    yes('dispatch source selector '+key,coord.includes("'"+key+"':"));
  }
  const parentByKey=input.parent_raw;
  for(const [path,f]of Object.entries(F)){
    if(!path.startsWith('derivations/')||!path.endsWith('.json'))continue;
    const d=JSON.parse(f.raw);
    if(d.schema==='p196-exact-source-derivative-v1'){
      let value=parentByKey[d.parent.key];yes('derivation parent exists '+path,typeof value==='string');if(typeof value!=='string')continue;
      eq('derivation parent identity '+path,H.pinText(value),{bytes:d.parent.bytes,sha256:d.parent.sha256,git_blob:d.parent.git_blob});
      for(const [i,op]of d.operations.entries()){eq('forward exact occurrence '+path+' '+i,value.split(op.from).length-1,op.count);value=value.split(op.from).join(op.to);}
      eq('forward final source identity '+path,H.pinText(value),d.derived);
      const target=path.slice('derivations/'.length,-'.json'.length);eq('forward current source '+target,value,raw(target));
      for(const [i,op]of [...d.operations].reverse().entries()){eq('inverse exact occurrence '+path+' '+i,value.split(op.to).length-1,op.count);value=value.split(op.to).join(op.from);}
      eq('inverse parent identity '+path,H.pinText(value),{bytes:d.parent.bytes,sha256:d.parent.sha256,git_blob:d.parent.git_blob});
    }
  }
  for(const [path,parentPath,currentPath]of [['derivations/coordinator_source_spans.json','reference/parent_compile_coordinator.py','run_first_compile.py'],['derivations/official_wrapper_source_spans.json','reference/parent_official_wrapper.py','official/run_same_object.py']]){
    const d=j(path);let forward=raw(parentPath),reverse=raw(currentPath);
    eq('source-span parent '+path,H.pinText(forward),d.parent);eq('source-span current '+path,H.pinText(reverse),d.derived);
    for(const [i,p]of [...d.patches].reverse().entries()){eq('exact old source span '+path+' '+i,forward.slice(p.old_start,p.old_end),p.old);forward=forward.slice(0,p.old_start)+p.new+forward.slice(p.old_end);eq('exact new source span '+path+' '+i,reverse.slice(p.new_start,p.new_end),p.new);reverse=reverse.slice(0,p.new_start)+p.old+reverse.slice(p.new_end);}
    eq('source-span forward '+path,forward,raw(currentPath));eq('source-span inverse '+path,reverse,raw(parentPath));
  }
  for(const row of j('derivations/retained_function_spans.json').functions){
    const parent=parentByKey[row.parent_key],current=raw(row.path);
    eq('retained function bytes '+row.path+' '+row.name,current.slice(row.current_start,row.current_start+row.bytes),parent.slice(row.parent_start,row.parent_start+row.bytes));
  }
  const decoder=raw('owned_decoder/decode_owned_original.js'),parentDecoder=raw('reference/accepted_pool_compile/owned_decoder/decode_owned_original.js');
  const retained=j('derivations/decoder_retained_bytes.json');
  eq('exact five decoder byte helpers',retained.helpers.length,5);
  for(const row of retained.helpers)eq('decoder helper bytes '+row.name,decoder.slice(row.current_start,row.current_start+row.bytes),parentDecoder.slice(row.parent_start,row.parent_start+row.bytes));
  const g=retained.whole_utf8_gate;eq('566-byte whole UTF8 gate',g.bytes,566);eq('whole UTF8 exact bytes',decoder.slice(g.current_start,g.current_start+g.bytes),parentDecoder.slice(g.parent_start,g.parent_start+g.bytes));
  const roots={ROOT:C.workspace_root,D:C.workspace_root+'/'+C.work_relative,STATE:C.workspace_root+'/'+C.work_relative+'/hosted_first_compile',STAGING:C.staging+'/'+C.name+'/attempt_0001',ATTEMPT:C.workspace_root+'/'+C.work_relative+'/compile_history/'+C.name+'/attempt_0001',PACKAGE:'$GITHUB_WORKSPACE/'+C.package,GATE:C.workspace_root+'/'+C.work_relative+'/official_gate',OFFICIAL:C.workspace_root+'/'+C.work_relative+'/official_gate/transport_kernel_verification/'+C.name+'/attempt_0001'};
  const roles=input.diagnostic_projection.roles,decoderRoles=input.diagnostic_projection.decodeRoles;
  eq('37 producer roles',roles.length,37);eq('37 decoder roles',decoderRoles.length,37);
  eq('role order',roles.map(r=>r.role),decoderRoles.map(r=>r.role));
  for(let i=0;i<roles.length;i++){
    const a=/^([A-Za-z_]+) \/ '([^']+)'$/.exec(roles[i].python_path_expression),b=/^([A-Z]+)\+'([^']+)'$/.exec(decoderRoles[i].javascript_path_expression);
    yes('literal-only role expression '+roles[i].role,!!a&&!!b);if(!a||!b)continue;
    const left=roots[a[1]==='package'?'PACKAGE':a[1]]+'/'+a[2],right=roots[b[1]]+b[2];
    eq('canonical role path '+roles[i].role,left,right);
    yes('role present in producer source '+roles[i].role,raw('print_retained_diagnostics.py').includes(roles[i].python_path_expression));
    yes('role present in decoder source '+roles[i].role,decoder.includes(decoderRoles[i].javascript_path_expression));
  }
  const contract=j('owned_decoder/binding_contract.json'),stdout=j('stdout_export_contract.json'),intake=j('original_intake_contract.json'),budget=j('stdout_budget.json');
  eq('37 decoder contract roles',contract.role_count,37);
  eq('stdout limit tuple',[stdout.maximum_file_bytes,stdout.maximum_total_bytes,stdout.chunk_bytes,stdout.maximum_original_utf8_bytes],[4194304,16777216,3072,67108864]);
  eq('conservative independent padding bound',budget.maximum_base64_payload_bytes_upper_bound,4*(Math.ceil(16777216/3)+36));
  eq('intake original budgets',[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget],[1,1,0]);
  for(const key of ['actual_source_commit','actual_run_id','actual_job_id','actual_attempt','actual_workspace','raw_log','artifact'])eq('intake future field null '+key,intake[key],null);
  eq('new prepublication history retained',j('history/preparation_notes.json').records.length,5);
  const failed=records.filter(r=>!r.pass);
  return {schema:'p196-finite-label-new-source-data-comparisons-v1',source_only:true,old_validator_invocations:0,subject_calls:0,decoder_evaluations:0,fixture_calls:0,compiler_calls:0,proof_calls:0,original_calls:0,records,total:records.length,passed:records.length-failed.length,failed:failed.length,all_checks_pass:failed.length===0};
};
