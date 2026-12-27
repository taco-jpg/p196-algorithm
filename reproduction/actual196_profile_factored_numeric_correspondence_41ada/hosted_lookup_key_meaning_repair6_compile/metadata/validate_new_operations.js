function validateRepair2Metadata(data, H) {
  const records=[], unchanged=[], helpers=[], selectors=[];
  const C=data.config, raw=data.raw, old=data.donor, rows=data.rows;
  const json=p=>JSON.parse(raw[p]);
  const oldjson=p=>JSON.parse(old[p]);
  const canon=v=>v===null||typeof v!=='object'?JSON.stringify(v):Array.isArray(v)?'['+v.map(canon).join(',')+']':'{'+Object.keys(v).sort().map(k=>JSON.stringify(k)+':'+canon(v[k])).join(',')+'}';
  const equal=(a,b)=>canon(a)===canon(b);
  function check(id,pass,detail=null){records.push({id,pass:!!pass,...(detail===null?{}:{detail})});}
  const pin=r=>H.identifyRaw(r);
  for(const [path,text] of Object.entries(raw))check('raw_identity:'+path,equal(pin(text),{sha256:rows[path].sha256,bytes:rows[path].bytes,git_blob:rows[path].git_blob}));
  const req=json('requirements.json'),prev=oldjson('requirements.json'),inputs=json('compile_source/harness/execution_inputs.json');
  const dest=new Map(req.destinations.map(r=>[r.path,r]));
  check('current_destination_count',dest.size===2420&&req.destinations.length===2420&&req.required_paths===2420);
  check('current_content_count',Object.keys(req.contents).length===1444&&req.distinct_payloads===1444);
  check('old_destination_boundary',prev.destinations.length===2398&&prev.required_paths===2398);
  check('old_payload_boundary',Object.keys(prev.contents).length===1422&&prev.distinct_payloads===1422);
  for(const r of prev.destinations)check('previous_destination:'+r.path,equal(dest.get(r.path),r));
  for(const [key,v] of Object.entries(prev.contents))check('previous_content:'+key,equal(req.contents[key],v));
  check('runtime_descriptor_retained',equal(req.runtime,prev.runtime));
  check('artifact_descriptors_retained',equal(req.artifacts,prev.artifacts));
  check('destination_bytes_sum',req.required_bytes===req.destinations.reduce((n,r)=>n+r.bytes,0));
  check('payload_bytes_sum',req.unique_bytes===Object.values(req.contents).reduce((n,r)=>n+r.bytes,0));
  for(const r of req.destinations){const c=req.contents[r.content_key];check('current_content_binding:'+r.path,!!c&&c.sha256===r.sha256&&r.content_key===r.sha256&&c.bytes===r.bytes);}
  check('current_execution_map',equal(inputs.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))));
  check('new_alias_count',data.aliases.length===22);
  for(const a of data.aliases){
    const p=rows[a.package.path],r=dest.get(a.destination),c=req.contents[p.sha256];
    check('new_alias:'+a.package.path,!!r&&r.sha256===p.sha256&&r.bytes===p.bytes&&equal(c,a.origin)&&p.sha256===a.package.sha256&&p.bytes===a.package.bytes);
  }
  const inv=json('compile_source/harness/import_inventory.json'),prevInv=oldjson('compile_source/harness/import_inventory.json');
  check('current_import_count',inv.modules.length===87&&inv.accepted_dependency_modules===87&&inv.prospective_total_module_closure===88);
  for(let i=0;i<inv.modules.length;i++)check('accepted_import_pair:'+i,equal(inv.modules[i],prevInv.modules[i]));
  const index=json('checkout_payload_index.json'),before=oldjson('checkout_payload_index.json');
  const afterMap=new Map(index.entries.map(r=>[r.sha256,r]));
  check('checkout_boundary',index.entries.length===1331&&afterMap.size===1331&&index.entry_count===1331);
  for(const r of before.entries)check('checkout_retained:'+r.sha256,equal(afterMap.get(r.sha256),r));
  for(const [key,v] of Object.entries(req.contents).filter(([,v])=>v.kind==='git_blob'))check('checkout_locator:'+key,equal(afterMap.get(key),{sha256:v.sha256,git_blob:v.blob,bytes:v.bytes}));
  const requiredCheckout = new Map();
  for (const v of Object.values(req.contents)) {
    const p = v.kind === 'git_blob' ? v : ['gzip_decode','zip_member','base64_zip_member'].includes(v.kind) ? v.carrier : null;
    if (p) requiredCheckout.set(p.sha256,{sha256:p.sha256,git_blob:p.blob,bytes:p.bytes});
  }
  check('checkout_exact_set',equal(Object.fromEntries(afterMap),Object.fromEntries(requiredCheckout)));
  check('checkout_size_totals',index.total_payload_bytes===index.entries.reduce((n,r)=>n+r.bytes,0)&&index.maximum_payload_bytes===Math.max(...index.entries.map(r=>r.bytes)));
  check('checkout_requirements_binding',equal(index.origin_requirements,pin(raw['requirements.json'])));
  const plan=json('plan.json'),contract=json('compile_source/first_compile_contract.json'),repair=json('material_source_repair_contract.json');
  const mappings={harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',inventory_sha256:'compile_source/harness/import_inventory.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',compile_contract_sha256:'compile_source/first_compile_contract.json',dependency_guard_sha256:'require_actual_dependencies.py',dependency_binding_sha256:'dependency_binding.json',acceptance_contracts_sha256:'acceptance_contracts.json',requirements_sha256:'requirements.json',restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',workflow_sha256:'workflow.yml.draft',source_api_review_sha256:'compile_source/independent_lookup_repair_source_API_review.json',checkout_payload_index_sha256:'checkout_payload_index.json',checkout_transport_contract_sha256:'checkout_transport_contract.json',transport_failure_contract_sha256:'transport_failure_contract.json',material_source_repair_contract_sha256:'material_source_repair_contract.json',stdout_export_contract_sha256:'stdout_export_contract.json'};
  for(const [field,path] of Object.entries(mappings))check('plan_digest:'+field,plan[field]===rows[path].sha256);
  check('plan_source_identity',plan.source_sha256===data.source.sha256&&plan.source_bytes===22937&&plan.compile_preparation_commit===C.source_commit);
  check('genuine_source_API_alias',rows['elaboration_repair_evidence/source_API_review.json'].sha256===data.source_review.sha256&&data.source_review.git_blob==='788537d69585b28cad707269cc4323966bbb3f5c');
  check('genuine_source_API_propagation',repair.source_API_commit===C.source_review_commit&&plan.root_source_adoption_commit===C.source_review_commit&&plan.root_source_adoption_sha256===data.source_review.sha256);
  check('source_API_proof_checks_not_replayed',data.no_accepted_proof_or_validator_calls===true);
  check('four_endpoint_order',equal(plan.endpoints,oldjson('plan.json').endpoints)&&equal(plan.endpoints,contract.endpoints)&&equal(plan.endpoints,repair.endpoints));
  check('current_counts_consistent',plan.protected_paths===2420&&contract.protected_paths===2420&&repair.protected_paths===2420&&repair.payload_locators===1444&&plan.distinct_payloads===1444&&plan.prospective_compile_protection_entries===2421);
  for(const row of plan.compile_source_files)check('compile_file:'+row.path,rows['compile_source/'+row.path]?.sha256===row.sha256&&rows['compile_source/'+row.path]?.bytes===row.bytes);
  check('exact_seven_compile_files',plan.compile_source_files.length===7);
  check('unchanged_strict_limits',plan.first_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144&&contract.first_timeout_seconds===60&&contract.address_space_limit_bytes===8589934592);
  check('one_future_new_compile',plan.hosted_target_compile_limit===1&&plan.new_changed_source_compile_limit===1&&plan.original_failed_target_compilations===4&&plan.current_source_compiler_invocations_before_new_job===0);
  check('no_accepted_import_recompile',plan.old_import_compiles===0&&plan.old_proof_replays===0&&plan.old_source_reruns===0&&plan.official_replays===0);
  const dervs=data.derivations.map(p=>JSON.parse(raw[p]));
  for(let i=0;i<dervs.length;i++){
    const d=dervs[i],parent=d.parent_path.slice(C.donor_prefix.length+1),path=data.derivations[i].slice('derivations/'.length,-'.json'.length).replaceAll('_not_a_path_','/');
    let f=old[parent];
    check('program_input:'+parent,equal(pin(f),d.input));
    for(const [j,op] of d.operations.entries()){check('program_occurrences:'+parent+':'+j,f.split(op.from).length-1===op.count);f=f.split(op.from).join(op.to);}
    const outputPath=parent;
    check('program_forward:'+parent,f===raw[outputPath]&&equal(pin(f),d.output));
    let inv=raw[outputPath];for(const op of [...d.operations].reverse())inv=inv.split(op.to).join(op.from);
    check('program_inverse:'+parent,inv===old[parent]);
  }
  check('exact_eight_program_derivatives',dervs.length===8);
  for(const path of data.json_derivations){
    const d=JSON.parse(raw[path]),parent=d.parent_path.slice(C.donor_prefix.length+1);let v=JSON.parse(old[parent]);
    for(const op of d.operations)if(op.op==='delete')delete v[op.key];else v[op.key]=op.after;
    v=Object.fromEntries(d.output_key_order.map(k=>[k,v[k]]));
    const output=H.jsonRaw(v);
    check('JSON_forward:'+parent,output===raw[parent]&&equal(pin(output),d.output));
    for(const op of [...d.operations].reverse())if(op.op==='delete'||op.had_previous)v[op.key]=op.before;else delete v[op.key];
    v=Object.fromEntries(d.input_key_order.map(k=>[k,v[k]]));
    check('JSON_inverse:'+parent,H.jsonRaw(v)===old[parent]&&equal(pin(old[parent]),d.input));
  }
  function pyFunctions(text){const lines=text.split('\n'),out={};for(let i=0;i<lines.length;i++){const m=/^def ([A-Za-z_][A-Za-z_0-9]*)\(/.exec(lines[i]);if(!m)continue;let j=i+1;while(j<lines.length&&(!lines[j]||/^\s/.test(lines[j])))j++;out[m[1]]=lines.slice(i,j).join('\n');}return out;}
  for(const path of dervs.map(d=>d.parent_path.slice(C.donor_prefix.length+1)).filter(p=>p.endsWith('.py'))){
    const a=pyFunctions(old[path]),b=pyFunctions(raw[path]);
    for(const [name,value] of Object.entries(a))if(b[name]===value){unchanged.push({path,name,...pin(value)});check('unchanged_function:'+path+':'+name,true);}
  }
  const a=pyFunctions(old['run_first_compile.py']),b=pyFunctions(raw['run_first_compile.py']);
  check('provider_HTTP_helper_exact',a.api===b.api);
  check('provider_context_exact_modulo_source_count',a.context.replace("len(parent_inventory['files']) == 149","len(parent_inventory['files']) == 177").replace('All 149 reviewed material lookup-repair source-preparation files','All 177 reviewed material lookup-repair source-preparation files')===b.context);
  check('historical_gate_body_retained',raw['require_actual_dependencies.py'].startsWith(old['require_actual_dependencies.py'].replace('def require_dependencies(package, plan):','def require_previous_dependencies(package, plan):')));
  const producer=raw['print_retained_diagnostics.py'],decoder=raw['decoder/decode_owned_compile_stdout.js'],parentDecoder=old['decoder/decode_owned_compile_stdout.js'];
  const endAfter=(text,start,end)=>text.slice(text.indexOf(start),text.indexOf(end,text.indexOf(start)));
  for(const [name,start,end] of [
   ['sha256Bytes','function sha256Bytes(input) {','function decodeFactoredNumericCorrespondence'],
   ['encode','  function encode(bytes) {','  function decode(value) {'],
   ['decode','  function decode(value) {','  const ROOT='],
   ['sameObject','  function sameObject(a,b) {','  function header(v)'],
   ['header','  function header(v)','  const files=']
  ]){const x=endAfter(decoder,start,end),y=endAfter(parentDecoder,start,end);check('decoder_helper:'+name,x.length>0&&x===y);helpers.push({name,...pin(x)});}
  const bound=endAfter(decoder,'  const MAX_ORIGINAL_LOG_UTF8_BYTES','  const alphabet=');
  check('whole_UTF8_bound_unchanged',bound===endAfter(parentDecoder,'  const MAX_ORIGINAL_LOG_UTF8_BYTES','  const alphabet='));
  check('whole_UTF8_bound_before_parse',decoder.indexOf('MAX_ORIGINAL_LOG_UTF8_BYTES')<decoder.indexOf("log.split(")&&decoder.indexOf('MAX_ORIGINAL_LOG_UTF8_BYTES')<decoder.indexOf('JSON.parse('));
  check('surrogate_refusal',bound.includes('code>=0xD800&&code<=0xDFFF'));
  const vars={ROOT:C.root,D:C.root+'/'+C.relative_d,STATE:C.root+'/'+C.relative_d+'/hosted_first_compile',STAGING:'/tmp/p196_profile_factored_numeric_correspondence_lookup_key_meaning_repair2_compile_staging/ProfileFactoredNumericCorrespondence/attempt_0001',ATTEMPT:C.root+'/'+C.relative_d+'/compile_history/ProfileFactoredNumericCorrespondence/attempt_0001',PACKAGE:'/home/runner/work/p196-algorithm/p196-algorithm/'+C.prefix,package:'/home/runner/work/p196-algorithm/p196-algorithm/'+C.prefix};
  const jsBlock=endAfter(decoder,'  const selections=[','  ];');
  const jsRoles=[...jsBlock.matchAll(/\['([^']+)',([A-Za-z_]+)\+'([^']+)'\]/g)].map(m=>({role:m[1],path:vars[m[2]]+m[3]}));
  const pyBlock=endAfter(producer,'    selections = [','    emit(');
  const pyRoles=[...pyBlock.matchAll(/\('([^']+)', ([A-Za-z_]+) \/ '([^']+)', [A-Za-z_]+\)/g)].map(m=>({role:m[1],path:vars[m[2]]+'/'+m[3]}));
  const ex=json('stdout_export_contract.json');
  const expected=ex.fixed_roles.map(r=>({role:r.role,path:r.path.replace('{GITHUB_WORKSPACE}','/home/runner/work/p196-algorithm/p196-algorithm')}));
  check('all23_roles_enumerated',jsRoles.length===23&&pyRoles.length===23&&expected.length===23);
  for(let i=0;i<23;i++)check('exact_role_path:'+i,equal(jsRoles[i],pyRoles[i])&&equal(jsRoles[i],expected[i]));
  check('export_bounds',ex.maximum_file_bytes===2097152&&ex.maximum_total_bytes===8388608&&ex.chunk_bytes===3072&&ex.maximum_original_log_utf8_bytes===67108864);
  check('producer_bounds',producer.includes('MAX_FILE_BYTES = 2 * 1024 * 1024')&&producer.includes('MAX_TOTAL_BYTES = 8 * 1024 * 1024')&&producer.includes('CHUNK_BYTES = 3072'));
  check('decoder_bounds',decoder.includes('v.maximum_file_bytes===2097152')&&decoder.includes('v.maximum_total_bytes===8388608')&&decoder.includes('v.chunk_bytes===3072'));
  check('protocol_binding',producer.includes(ex.protocol_schema)&&decoder.includes(ex.protocol_schema));
  check('producer_decoder_raw_binding',ex.producer_sha256===pin(producer).sha256&&ex.matching_decoder_source_sha256===pin(decoder).sha256);
  const newContract=json('decoder/new_source_contract.json'),intake=json('original_intake_binding_contract.json');
  for(const [name,v] of Object.entries(newContract).filter(([k])=>k.startsWith('actual_')))check('decoder_actual_null:'+name,v===null);
  for(const [name,v] of Object.entries(intake).filter(([k])=>k.startsWith('actual_')))check('intake_actual_null:'+name,v===null);
  check('one_original_tuple_only',equal(newContract.required_actual_tuple,intake.required_actual_tuple)&&intake.required_actual_tuple.length===7);
  check('original_closed_after_request',intake.original_log_acquisition_limit===1&&intake.decoder_invocation_limit===1&&intake.original_intake_permanently_closed_after_reserved_request===true&&intake.old_original_intakes_permanently_closed===true);
  check('current_decoder_unexecuted',newContract.source_evaluations===0&&newContract.decoder_invocations===0&&newContract.original_log_requests===0&&newContract.execution_authorized===false);
  const selectorSources={contract:repair,plan,review:JSON.parse(data.source_review_raw),request:JSON.parse(data.source_raw['review_request.json']),inventory:inv,inputs,requirements:req,contracts:json('acceptance_contracts.json'),binding:json('dependency_binding.json'),old_inventory:prevInv,old_requirements:prev,old_inputs:oldjson('compile_source/harness/execution_inputs.json'),historical_plan:oldjson('plan.json'),record:JSON.parse(data.source_raw['source_record.json']),source_inventory:JSON.parse(data.source_raw['dependency_inventory.json']),progress:JSON.parse(data.source_raw['declaration_progress_contract.json']),prior:JSON.parse(data.evidence['compiler_receipt.json']),failure:JSON.parse(data.evidence['root_failure_verification.json']),intake:JSON.parse(data.evidence['actual_binding.json'])};
  const rx=/\b([A-Za-z_][A-Za-z_0-9]*)((?:\['[^']+'\])+)/g,seen=new Set();
  for(const m of data.guard_append.matchAll(rx)){if(!(m[1] in selectorSources))continue;const key=m[0];if(seen.has(key))continue;seen.add(key);const path=[...m[2].matchAll(/\['([^']+)'\]/g)].map(r=>r[1]);let v=selectorSources[m[1]],ok=true;for(const k of path){if(v===null||typeof v!=='object'||!(k in v)){ok=false;break;}v=v[k];}selectors.push({expression:key,exists:ok,type:ok?(Array.isArray(v)?'array':typeof v):'missing'});check('actual_current_selector:'+key,ok);}
  const literalCounts=[["int('2420')",raw['restore_inputs.py']],["int('1444')",raw['restore_inputs.py']],["CHECKOUT_TREE = '"+index.git_tree+"'",raw['restore_inputs.py']],["CHECKOUT_INDEX_BYTES = "+rows['checkout_payload_index.json'].bytes,raw['restore_inputs.py']],["== "+index.entry_count,raw['restore_inputs.py']],["== "+index.total_payload_bytes,raw['restore_inputs.py']],["PROTECTED_COUNT = int('2420')",raw['run_first_compile.py']],[", 22937)",raw['run_first_compile.py']],["contract['protected_paths']==2420",raw['install_new_source.py']]];
  literalCounts.forEach(([literal,text],i)=>check('current_literal_guard:'+i,text.includes(literal)));
  check('current_restorer_requirements_twice',raw['restore_inputs.py'].split(rows['requirements.json'].sha256).length-1===2);
  check('current_installer_contract',raw['install_new_source.py'].includes(rows['compile_source/first_compile_contract.json'].sha256));
  check('current_harness_inputs',raw['compile_source/harness/compile_new_module.py'].includes(rows['compile_source/harness/execution_inputs.json'].sha256));
  check('current_coordinator_plan',raw['run_first_compile.py'].includes(rows['plan.json'].sha256));
  check('strict_warning_error',raw['compile_source/harness/compile_new_module.py'].includes('warningAsError=true'));
  check('workflow_current_source',raw['workflow.yml.draft'].includes(C.source_prefix)&&!raw['workflow.yml.draft'].includes('source_lookup_key_meaning_repair_0001'));
  check('workflow_permissions',raw['workflow.yml.draft'].includes('permissions:\n  contents: read\n  actions: read'));
  check('dispatch_count',data.dispatch_fields.length===21&&new Set(data.dispatch_fields).size===21);
  const dispatch=Object.fromEntries(data.dispatch_fields.map(k=>[k,k==='plan_sha256'?rows['plan.json'].sha256:k==='coordinator_sha256'?rows['run_first_compile.py'].sha256:k==='source_manifest_sha256'?null:plan[k]]));
  for(const [k,v] of Object.entries(dispatch))check('dispatch_selector:'+k,k==='source_manifest_sha256'||/^[0-9a-f]{64}$/.test(v));
  const failed=records.filter(r=>!r.pass);
  return {schema:'p196-factored-elaboration-repair2-new-source-metadata-validation-v1',status:failed.length?'FAIL_NEW_SOURCE_METADATA':'PASS_NEW_SOURCE_METADATA',checks:records.length,passed:records.length-failed.length,failed:failed.length,records,failed_checks:failed,unchanged_Python_functions:unchanged,unchanged_decoder_helpers:helpers,current_json_selectors:selectors,dispatch_sha256_fields:data.dispatch_fields,source_only:true,subject_evaluations:0,producer_calls:0,decoder_calls:0,fixtures:0,accepted_validator_replays:0,original_calls:0,proof_calls:0,compiler_calls:0};
}
return validateRepair2Metadata;
