return function validateNewFactoredLookupRepair(I,H) {
 const records=[], checkedRaw=new Set(), parsed={};
 const canon=x=>JSON.stringify(H.canonical(x));
 const eq=(a,b)=>canon(a)===canon(b);
 function check(name,ok,detail=null){records.push({name,pass:!!ok,...(detail===null?{}:{detail})});}
 function raw(path){const r=I.files[path];if(!r||typeof r.raw!=='string')throw Error('Missing retained raw body: '+path);if(!checkedRaw.has(path)){const p=H.identity(r.raw);check('raw:'+path,p.sha256===r.sha256&&p.git_blob===r.git_blob&&p.bytes===r.bytes);checkedRaw.add(path);}return r.raw;}
 function json(path){return parsed[path]??(parsed[path]=JSON.parse(raw(path)));}
 function desc(path){const r=I.files[path];return r?{path,sha256:r.sha256,bytes:r.bytes,git_blob:r.git_blob}:null;}
 function exactDescriptor(d,strict=false){if(!d||typeof d!=='object')return false;const r=I.files[d.path];return !!r&&r.sha256===d.sha256&&r.bytes===d.bytes&&(!d.git_blob||r.git_blob===d.git_blob)&&(!strict||Object.keys(d).sort().join(',')==='bytes,path,sha256');}
 const C=I.config,oldReq=json('history/accepted_checkout_repair1_operations/requirements.json'),req=json('requirements.json');
 const oldInputs=json('history/accepted_checkout_repair1_operations/compile_source/harness/execution_inputs.json'),inputs=json('compile_source/harness/execution_inputs.json');
 const oldPlan=json('history/accepted_checkout_repair1_operations/plan.json'),plan=json('plan.json'),material=json('material_source_repair_contract.json');
 const oldInv=json('history/accepted_checkout_repair1_operations/compile_source/harness/import_inventory.json'),inv=json('compile_source/harness/import_inventory.json');
 const mathInv=json('lookup_repair_evidence/dependency_inventory.json'),peer=json('lookup_repair_evidence/source_API_review.json'),root=json('lookup_repair_evidence/root_source_adoption.json');
 const sourceRequest=json('lookup_repair_evidence/source_review_request.json'),limits=json('lookup_repair_evidence/next_compile_operations_constraints.json');
 check('previous destination count',oldReq.destinations.length===2378&&oldReq.required_paths===2378);
 check('previous payload count',Object.keys(oldReq.contents).length===1402&&oldReq.distinct_payloads===1402);
 check('current destination count',req.destinations.length===2398&&req.required_paths===2398&&inputs.protected_files.length===2398);
 check('current payload count',Object.keys(req.contents).length===1422&&req.distinct_payloads===1422);
 const currentDest=new Map(req.destinations.map(r=>[r.path,r]));
 check('unique current paths',currentDest.size===2398);
 for(const row of oldReq.destinations)check('preserved destination:'+row.path,eq(currentDest.get(row.path),row));
 for(const [key,value]of Object.entries(oldReq.contents))check('preserved locator:'+key,eq(req.contents[key],value));
 check('unchanged runtime',eq(req.runtime,oldReq.runtime));
 check('unchanged artifact descriptors',eq(req.artifacts,oldReq.artifacts));
 check('new runtime directory',req.new_runtime_destination===C.root+'/'+C.relative+'/hosted_runtime');
 check('byte totals',req.required_bytes===req.destinations.reduce((n,r)=>n+r.bytes,0)&&req.unique_bytes===Object.values(req.contents).reduce((n,r)=>n+r.bytes,0));
 const currentInput=new Map(inputs.protected_files.map(r=>[r.path,r]));
 check('unique compiler inputs',currentInput.size===2398);
 for(const row of req.destinations){const content=req.contents[row.content_key],pin=currentInput.get(row.path);check('content input binding:'+row.path,!!content&&content.sha256===row.sha256&&content.bytes===row.bytes&&row.content_key===row.sha256&&pin?.sha256===row.sha256&&pin?.bytes===row.bytes);}
 check('new aliases exactly20',material.added_protections.length===20&&material.added_protections.every(r=>!oldReq.destinations.some(o=>o.path===r.destination)));
 for(const row of material.added_protections)check('added alias:'+row.destination,exactDescriptor(row.package,true)&&currentDest.get(row.destination)?.sha256===row.package.sha256);
 check('all imported rows unchanged',eq(inv.modules,oldInv.modules)&&eq(inv.modules,mathInv.modules)&&inv.modules.length===87);
 const names=new Map(inv.modules.map(r=>[r.module,r]));
 const closure=new Set(),todo=inv.direct_p196_imports.slice();
 while(todo.length){const name=todo.pop();if(closure.has(name))continue;const row=names.get(name);check('closure row:'+name,!!row);if(!row)continue;closure.add(name);todo.push(...row.direct_p196_imports);}
 check('exact closure',closure.size===87&&names.size===87&&!closure.has(C.target_module)&&inv.prospective_total_module_closure===88);
 for(const row of inv.modules){for(const k of ['source','object']){const path=C.root+'/'+row[k];check('accepted pair protected:'+row.module+':'+k,currentInput.get(path)?.sha256===row[k+'_sha256']&&currentInput.get(path)?.bytes===row[k+'_bytes']);}}
 check('new source bytes',H.identity(raw('compile_source/ProfileFactoredNumericCorrespondence.lean.txt')).sha256===C.source.sha256&&C.source.bytes===22687&&plan.source_sha256===C.source.sha256&&plan.source_bytes===22687);
 check('target not restored',!req.destinations.some(r=>r.path===C.root+'/anchored_successor_normalization/native/lean/'+C.target_module.replaceAll('.','/')+'.lean'||r.path===C.root+'/anchored_successor_normalization/native/lean/'+C.target_module.replaceAll('.','/')+'.olean'));
 check('source review fields retained',eq(material.required_source_API_fields,sourceRequest.required_review_fields)&&Object.keys(material.required_source_API_fields).length===62);
 for(const [key,value] of Object.entries(material.required_source_API_fields))check('current source API:'+key,eq(peer[key],value));
 check('Root source adoption',root.status==='ACCEPTED_SOURCE_API_ONLY_FIRST_NEW_COMPILATION_PENDING'&&root.source_preparation_commit===C.source_commit&&root.source.sha===C.source.sha256&&root.source.bytes===22687&&root.independent_review.sha===I.files['lookup_repair_evidence/source_API_review.json'].sha256&&root.independent_commit===C.source_API_commit);
 check('Root exact source scope',root.accepted_imports===87&&root.target_closure===88&&eq(root.ordered_endpoints,C.endpoints)&&root.new_source_compiler_calls===0&&root.full_kernel_acceptance===false);
 const expectedLimits={wall_seconds:60,address_space_bytes:8589934592,jobs:1,stack_kib:262144,max_rec_depth:10000,max_heartbeats:4000000,warning_as_error:true,limits_increased:false};
 check('all strict limits',eq(material.limits,expectedLimits)&&eq(root.limits,expectedLimits)&&eq(peer.limits,expectedLimits)&&eq(limits.limits,expectedLimits));
 check('one new source call only',plan.hosted_target_compile_limit===1&&plan.new_changed_source_compile_limit===1&&material.new_target_compiler_limit===1&&material.current_source_compiler_calls===0);
 check('old compiler call accounting',material.original_failed_target_compiler_calls===3&&material.original_transport_failure_compiler_calls===0&&plan.original_failed_target_compilations===3);
 const receipt=json('lookup_repair_evidence/failed_checkout/compile_receipt.json'),failure=json('lookup_repair_evidence/failed_checkout/verification.json'),custody=json('lookup_repair_evidence/failed_checkout/custody_manifest.json');
 const expectedOld=Object.fromEntries(oldInputs.protected_files.map(r=>[r.path,r.sha256]));
 expectedOld[C.root+'/anchored_successor_normalization/native/lean/'+C.target_module.replaceAll('.','/')+'.lean']=C.previous_source;
 check('previous complete failed protection map',Object.keys(expectedOld).length===2379&&eq(expectedOld,receipt.protected_inputs_before)&&eq(expectedOld,receipt.protected_inputs_after)&&receipt.protected_inputs_unchanged===true);
 check('previous failed command and limits',eq(receipt.command,material.original_command)&&receipt.harness_sha256===oldPlan.harness_sha256&&receipt.timeout_seconds===60&&receipt.virtual_memory_limit_bytes===8589934592&&receipt.official_replay===false&&receipt.old_import_build===false);
 check('previous genuine failure',receipt.status==='TIMEOUT'&&receipt.returncode===null&&!('object_sha256' in receipt)&&failure.status==='VERIFIED_ORIGINAL_COMPILER_TIMEOUT_WITH_BAD_ALLOC_DIAGNOSTIC'&&failure.object_exported===false&&failure.compiled_report_exported===false&&failure.accepted_endpoints===0);
 check('previous exact source/run/job',receipt.source_sha256===C.previous_source&&failure.source_sha256===C.previous_source&&failure.source_commit===material.original_source_commit&&failure.run_id===51970067249&&failure.job_id===160682694701&&failure.attempt===1&&custody.source_commit===failure.source_commit&&custody.run_id===failure.run_id&&custody.job_id===failure.job_id);
 check('previous log pin',H.identity(raw('lookup_repair_evidence/failed_checkout/compiler.log')).sha256===receipt.compiler_log_sha256&&failure.compiler_log_sha256===receipt.compiler_log_sha256);
 check('previous closed original',failure.original_log_requests===1&&failure.decoder_invocations===1&&failure.original_intake_closed===true&&failure.original_artifact_reads===0&&custody.original_intake.original_intake_closed===true&&custody.original_intake.artifact.read===false&&custody.original_archive_read===false);
 const strictFields=['source_API','root_source_adoption','source_record','source_inventory','source_derivation','source_preparation_manifest','source_review_request','progress','Root_constraints','previous_checkout_plan','previous_checkout_requirements','previous_checkout_inputs','previous_checkout_contracts','previous_checkout_source_peer','original_failure_verification','original_failure_custody','original_failure_receipt','original_failure_log','original_failure_source'];
 for(const k of strictFields)check('strict evidence descriptor:'+k,exactDescriptor(material[k],true));
 check('material contract current identities',material.current_requirements_sha256===desc('requirements.json').sha256&&material.current_execution_inputs_sha256===desc('compile_source/harness/execution_inputs.json').sha256);
 const index=json('checkout_payload_index.json'),expectedPayloads=new Map();
 for(const row of Object.values(req.contents)){const x=row.kind==='git_blob'?row:['gzip_decode','zip_member','base64_zip_member'].includes(row.kind)?row.carrier:null;if(x){const d={sha256:x.sha256,git_blob:x.blob,bytes:x.bytes};check('same repository payload:'+x.sha256,x.repository==='taco-jpg/p196-algorithm'&&/^[0-9a-f]{40}$/.test(x.blob));if(expectedPayloads.has(x.sha256))check('repeated carrier consistent:'+x.sha256,eq(expectedPayloads.get(x.sha256),d));expectedPayloads.set(x.sha256,d);}}
 check('exact checkout counts',index.entries.length===1309&&index.entry_count===1309&&expectedPayloads.size===1309&&index.git_tree===I.checkout_tree);
 for(const row of index.entries)check('checkout payload:'+row.sha256,eq(expectedPayloads.get(row.sha256),row)&&I.files['checkout_payloads/'+row.sha256]?.git_blob===row.git_blob&&I.files['checkout_payloads/'+row.sha256]?.bytes===row.bytes);
 check('checkout byte totals',index.total_payload_bytes===97512876&&index.maximum_payload_bytes===5361593&&index.entries.reduce((n,r)=>n+r.bytes,0)===index.total_payload_bytes&&Math.max(...index.entries.map(r=>r.bytes))===index.maximum_payload_bytes);
 check('checkout requirements pin',index.origin_requirements.sha256===desc('requirements.json').sha256&&index.origin_requirements.bytes===desc('requirements.json').bytes);
 const sourceInventory=json('history/parent_source_inventory.json');
 check('149 source paths',sourceInventory.commit===C.source_commit&&sourceInventory.prefix===C.source_prefix&&sourceInventory.files.length===149&&new Set(sourceInventory.files.map(r=>r.path)).size===149&&sourceInventory.source_manifest_sha256===I.files['lookup_repair_evidence/source_manifest.json'].sha256);
 const fieldMap={harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',inventory_sha256:'compile_source/harness/import_inventory.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',compile_contract_sha256:'compile_source/first_compile_contract.json',dependency_guard_sha256:'require_actual_dependencies.py',dependency_binding_sha256:'dependency_binding.json',acceptance_contracts_sha256:'acceptance_contracts.json',requirements_sha256:'requirements.json',restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',checkout_payload_index_sha256:'checkout_payload_index.json',checkout_transport_contract_sha256:'checkout_transport_contract.json',transport_failure_contract_sha256:'transport_failure_contract.json',material_source_repair_contract_sha256:'material_source_repair_contract.json',stdout_export_contract_sha256:'stdout_export_contract.json',workflow_sha256:'workflow.yml.draft'};
 for(const [key,path] of Object.entries(fieldMap))check('plan digest:'+key,plan[key]===desc(path).sha256);
 check('plan source/API hashes',plan.source_api_review_sha256===desc('compile_source/independent_lookup_repair_source_API_review.json').sha256&&plan.parent_source_inventory_sha256===desc('history/parent_source_inventory.json').sha256);
 check('producer nested digest',plan.stdout_diagnostic.sha256===desc('print_retained_diagnostics.py').sha256&&plan.stdout_diagnostic.producer_sha256===desc('print_retained_diagnostics.py').sha256);
 for(const row of plan.compile_source_files)check('installed compile source:'+row.path,exactDescriptor({...row,path:'compile_source/'+row.path}));
 check('seven installed source files',plan.compile_source_files.length===7&&plan.compile_source_files.some(r=>r.path==='independent_lookup_repair_source_API_review.json'));
 for(const [path,d]of Object.entries(I.program_derivations)){
  const parent=I.parent_raw[path];let value=parent;
  check('program parent identity:'+path,eq(H.identity(parent),d.input));
  for(const op of d.operations){check('program edit multiplicity:'+path+':'+op.label,value.split(op.from).length-1===op.count);value=value.split(op.from).join(op.to);}
  check('program forward exact:'+path,value===raw(path)&&eq(H.identity(value),d.output));
  for(const op of d.operations.slice().reverse()){check('program inverse multiplicity:'+path+':'+op.label,value.split(op.to).length-1===op.count);value=value.split(op.to).join(op.from);}
  check('program inverse exact:'+path,value===parent);
 }
 function get(root,path){let value=root;for(const k of path)value=value[k];return value;}
 function edit(root,op,inverse){
  const p=op.path,kind=op.op;
  if(kind==='reorder'){const value=get(root,p),keys=inverse?op.before:op.after,out=Object.fromEntries(keys.map(k=>[k,value[k]]));if(!p.length)return out;get(root,p.slice(0,-1))[p.at(-1)]=out;return root;}
  if(!p.length)return inverse?op.before:op.after;
  const parent=get(root,p.slice(0,-1)),key=p.at(-1);
  if((kind==='add'&&inverse)||(kind==='delete'&&!inverse)){if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
  else parent[key]=inverse?op.before:op.after;
  return root;
 }
 for(const [path,d]of Object.entries(I.metadata_derivations)){
  const parent=I.metadata_parent_raw[d.parent_key];let value=JSON.parse(parent);
  for(const op of d.operations)value=edit(value,op,false);
  check('ordered JSON forward:'+path,JSON.stringify(value,null,2)+'\n'===raw(path));
  for(const op of d.operations.slice().reverse())value=edit(value,op,true);
  for(const o of d.inverse_key_order_restorations){const before=get(value,o.path),ordered=Object.fromEntries(o.keys.map(k=>[k,before[k]]));if(!o.path.length)value=ordered;else get(value,o.path.slice(0,-1))[o.path.at(-1)]=ordered;}
  check('ordered JSON inverse:'+path,JSON.stringify(value,null,2)+'\n'===parent);
 }
 const coordinator=raw('run_first_compile.py'),restorer=raw('restore_inputs.py'),installer=raw('install_new_source.py'),harness=raw('compile_source/harness/compile_new_module.py');
 const named=json('named_dispatch_fields.json'),span=coordinator.slice(coordinator.indexOf('    bindings = {'),coordinator.indexOf('    for key, value in bindings.items():'));
 const dispatchNames=[...span.matchAll(/'([a-z_0-9]+_sha256)'\s*:/g)].map(m=>m[1]);
 check('21 actual dispatch digest fields',dispatchNames.length===21&&new Set(dispatchNames).size===21&&eq(dispatchNames,named.fields)&&named.source_sha256===desc('run_first_compile.py').sha256&&named.source_span_sha256===H.identity(span).sha256);
 check('coordinator plan guard',coordinator.includes("PLAN_SHA = '"+desc('plan.json').sha256+"'")&&coordinator.includes("PROTECTED_COUNT = int('2398')")&&coordinator.split("plan['source_sha256'], 22687").length-1===2);
 check('current restorer literals',restorer.includes("REQUIREMENTS_SHA = '"+desc('requirements.json').sha256+"'")&&restorer.includes("CHECKOUT_INDEX_SHA = '"+desc('checkout_payload_index.json').sha256+"'")&&restorer.includes("CHECKOUT_TREE = '"+I.checkout_tree+"'")&&restorer.includes("len(contents) == int('1422')")&&restorer.split("int('2398')").length-1===2);
 check('installer contract and review',installer.includes(desc('compile_source/first_compile_contract.json').sha256)&&installer.includes("contract['protected_paths']==2398")&&installer.includes(C.source.sha256)&&installer.includes('independent_lookup_repair_source_API_review.json'));
 check('harness exact input pin',harness.includes(desc('compile_source/harness/execution_inputs.json').sha256)&&harness.includes(C.staging)&&harness.includes(C.relative+'/harness/execution_inputs.json'));
 check('strict compile command',eq(plan.compiler_command,['python3','-B',C.relative+'/harness/compile_new_module.py',C.target_module,'--group','ProfileFactoredNumericCorrespondence','--seconds','60','--stack-kib','262144'])&&coordinator.includes("'-j1', '-s262144', '-DwarningAsError=true'"));
 const future=json('original_intake_binding_contract.json');
 check('future original tuple null',future.required_actual_tuple.length===7&&['actual_source_commit','actual_run_id','actual_job_id','actual_run_attempt','actual_workspace','actual_original_log_sha256','actual_original_log_bytes','actual_artifact_id','independent_actual_binding_review'].every(k=>future[k]===null));
 check('one reserved original and decoder',future.original_log_acquisition_limit===1&&future.decoder_invocation_limit===1&&future.original_log_requests===0&&future.decoder_invocations===0&&future.reservation_before_original_log_request_required===true&&future.raw_UTF8_hash_before_protocol_parsing_required===true);
 check('decoder and producer exact current role bindings',I.role_projection.decoder.length===23&&eq(I.role_projection.decoder,I.role_projection.producer)&&eq(I.role_projection.decoder,I.role_projection.export_contract.map(r=>({role:r.role,path:r.path.replace('{GITHUB_WORKSPACE}',future.expected_workspace)}))));
 const dec=raw('decoder/decode_owned_compile_stdout.js'),exp=json('stdout_export_contract.json');
 check('preserved bounded parser source',dec.includes('const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864;')&&dec.indexOf('const MAX_ORIGINAL_LOG_UTF8_BYTES')<dec.indexOf("log.split('\\n')")&&dec.indexOf('const MAX_ORIGINAL_LOG_UTF8_BYTES')<dec.indexOf('JSON.parse(')&&dec.includes('code>=0xD800&&code<=0xDFFF')&&dec.includes('v.maximum_file_bytes===2097152&&v.maximum_total_bytes===8388608&&v.chunk_bytes===3072'));
 check('export caps unchanged',exp.maximum_original_log_utf8_bytes===67108864&&exp.maximum_file_bytes===2097152&&exp.maximum_total_bytes===8388608&&exp.chunk_bytes===3072&&exp.files_planned===23&&exp.producer_sha256===desc('print_retained_diagnostics.py').sha256);
 for(const h of I.decoder_helpers)check('unchanged byte helper:'+h.name,desc('decoder/unchanged_helpers/'+h.name+'.js.inc').sha256===h.sha256&&h.parent_exact&&h.current_exact);
 check('whole UTF8 guard exact',desc('decoder/unchanged_helpers/whole_input_utf8_guard.js.inc').sha256==='aaccc2e5c72a225b2760cc139c5af216fcb9060e39ea2a923d4370514274b3ce');
 const variableValues={contract:material,plan,review:peer,request:sourceRequest,adoption:root,record:json('lookup_repair_evidence/source_record.json'),source_inventory:mathInv,progress:json('lookup_repair_evidence/declaration_progress_contract.json'),constraints:limits,historical_plan:oldPlan,requirements:req,inputs,inventory:inv,contracts:json('acceptance_contracts.json'),old_requirements:oldReq,old_inputs:oldInputs,prior:receipt,failure,custody,intake:custody.original_intake};
 const selectors=[];
 for(const m of I.material_guard_source.matchAll(/\b([A-Za-z_][A-Za-z0-9_]*)\s*((?:\['[^']+'\])+)/g)){if(!(m[1] in variableValues))continue;const path=[...m[2].matchAll(/\['([^']+)'\]/g)].map(x=>x[1]),key=m[1]+':'+path.join('.');if(selectors.some(r=>r.key===key))continue;let value=variableValues[m[1]],ok=true;for(const k of path){if(!value||!Object.prototype.hasOwnProperty.call(value,k)){ok=false;break;}value=value[k];}selectors.push({key,exists:ok,type:ok?(value===null?'null':Array.isArray(value)?'array':typeof value):'missing'});check('new literal selector:'+key,ok);}
 const failures=records.filter(r=>!r.pass);
 return {schema:'p196-factored-material-lookup-repair-new-source-metadata-result-v1',status:failures.length?'FAIL_CURRENT_SOURCE_METADATA':'PASS_CURRENT_SOURCE_METADATA_ONLY',all_checks_pass:failures.length===0,checks:records.length,failed_checks:failures.length,failures,records,raw_bodies_checked:checkedRaw.size,new_guard_selectors:selectors,old_validator_replays:0,subject_evaluations:0,compiler_calls:0,proof_calls:0,decoder_invocations:0,original_calls:0,source_only:true};
};