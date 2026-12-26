function validateRepair1(I,H,gitTree) {
 const records=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const c=(name,pass)=>records.push({name,pass:!!pass});
 const cur=I.current,old=I.parent,j=p=>JSON.parse(cur[p]),o=p=>JSON.parse(old[p]),pin=p=>H.identity(cur[p]);
 const plan=j('plan.json'),req=j('requirements.json'),prev=o('requirements.json'),inv=j('compile_source/harness/import_inventory.json'),prevInv=o('compile_source/harness/import_inventory.json');
 const inp=j('compile_source/harness/execution_inputs.json'),prevInp=o('compile_source/harness/execution_inputs.json'),cc=j('compile_source/first_compile_contract.json');
 const api=j('compile_source/independent_repair_source_API_review.json'),contracts=j('acceptance_contracts.json'),binding=j('dependency_binding.json'),gate=j('source_api_gate.json');
 const index=j('checkout_payload_index.json'),transport=j('checkout_transport_contract.json'),fc=j('original_failure_contract.json');
 const failure=j('original_failure/failure_review.json'),receipt=j('original_failure/compile_receipt.json'),source=pin('compile_source/NativeLookupClauseCapture.lean.txt');
 c('source.identity',eq(source,I.source));c('source.changed',source.bytes===22119&&source.sha256!==fc.original_source_sha256);
 c('source.plan_contract',plan.source_sha256===source.sha256&&plan.source_bytes===22119&&cc.source_sha256===source.sha256&&cc.source_bytes===22119);
 for(const[k,v]of Object.entries(I.API_fields))c('source_API.'+k,eq(api[k],v));
 c('source_API.actual_subject',api.reviewed_commit===I.source_commit&&plan.compile_preparation_commit===I.source_commit);
 c('source_API.bound_consumers',[plan.source_api_review_sha256,plan.source_preparation_review_sha256,cc.source_review_sha256,gate.review.sha256].every(x=>x===pin('compile_source/independent_repair_source_API_review.json').sha256));
 c('source_API.repair_status',cc.source_review_status===api.status&&contracts.source_api.required_status===api.status&&api.status==='PASS_NATIVE_LOOKUP_CLAUSE_CAPTURE_ELABORATION_REPAIR1_SOURCE_API');
 c('source_API.required_fields',eq(contracts.source_api.required_fields,I.API_fields)&&eq(gate.required_fields,I.API_fields));
 c('source_API.original_alias_retained',plan.original_source_api_review_sha256===H.identity(old['reference/root_source_api_adoption.json']).sha256&&plan.original_source_api_review_sha256!==plan.source_api_review_sha256);
 const repaired=j('reference/repaired_source_inventory.json'),original=o('reference/accepted_source_inventory.json');
 c('imports.repaired_header',repaired.source.sha256===source.sha256&&repaired.source.bytes===22119&&repaired.source_repair_index===1);
 c('imports.all_runtime_rows',eq(inv.modules,prevInv.modules));c('imports.all_canonical_rows',eq(repaired.modules,original.modules));
 c('imports.counts',inv.accepted_dependency_modules===31&&inv.required_dependency_modules===31&&inv.pending_full_dependency_modules===0&&inv.prospective_total_module_closure===32);
 c('imports.scalar_base',typeof original.accepted_base_rows==='number'&&original.accepted_base_rows===30);
 const names=new Set();
 for(const r of inv.modules){c('imports.unique.'+r.module,!names.has(r.module));names.add(r.module);
  for(const role of ['source','object']){const x=req.destinations.find(d=>d.path===req.workspace_root+'/'+r[role]);c('imports.protection.'+r.module+'.'+role,!!x&&x.sha256===r[role+'_sha256']&&x.bytes===r[role+'_bytes']);}}
 c('imports.graph',inv.modules.every(r=>r.direct_p196_imports.every(n=>names.has(n)))&&!names.has(plan.module));
 c('imports.direct',eq(inv.direct_p196_imports,prevInv.direct_p196_imports)&&eq(inv.direct_p196_imports,['P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation']));
 c('inputs.counts',req.destinations.length===81&&req.required_paths===81&&Object.keys(req.contents).length===80&&req.distinct_payloads===80);
 c('inputs.original75',eq(req.destinations.slice(0,75),prev.destinations));
 for(const[k,v]of Object.entries(prev.contents))c('inputs.original_content.'+k,eq(req.contents[k],v));
 c('inputs.total_bytes',req.required_bytes===req.destinations.reduce((a,r)=>a+r.bytes,0)&&req.unique_bytes===Object.values(req.contents).reduce((a,r)=>a+r.bytes,0));
 c('inputs.map',eq(inp.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))));
 c('inputs.original_map',eq(inp.protected_files.slice(0,75),prevInp.protected_files));
 c('inputs.runtime_artifacts',eq(req.runtime,prev.runtime)&&eq(req.artifacts,prev.artifacts));
 for(const[dest,path]of I.evidence_pairs){const p=pin(path),x=req.destinations.find(r=>r.path===req.workspace_root+'/native_lookup_clause_capture/first_compile/'+dest);c('inputs.added.'+dest,!!x&&x.sha256===p.sha256&&x.bytes===p.bytes&&req.contents[x.content_key].blob===p.git_blob);}
 c('inputs.consumer_counts',binding.distinct_payloads===80&&plan.distinct_payloads===80&&transport.current_records.distinct_payload_locators===80&&binding.protected_paths===81&&plan.protected_paths===81&&cc.protected_paths===81&&plan.prospective_compile_protection_entries===82);
 const gitRows=Object.values(req.contents).filter(r=>r.kind==='git_blob').map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 c('checkout.contents',eq(gitRows,index.entries)&&index.entry_count===50);
 c('checkout.bounds',index.total_payload_bytes===index.entries.reduce((a,r)=>a+r.bytes,0)&&index.maximum_payload_bytes===Math.max(...index.entries.map(r=>r.bytes))&&index.maximum_payload_bytes===3154488);
 c('checkout.tree_computed',gitTree(index.entries.map(r=>({path:r.sha256,git_blob:r.git_blob})),H.digest1,H.utf8)===index.git_tree);
 c('checkout.tree_consumers',index.git_tree===plan.checkout_payload_tree&&index.git_tree===transport.checkout.git_tree&&cur['restore_inputs.py'].includes("CHECKOUT_TREE = '"+index.git_tree+"'"));
 c('checkout.requirements',index.origin_requirements.sha256===pin('requirements.json').sha256&&cur['restore_inputs.py'].includes("ORIGINAL_REQUIREMENTS_SHA = '"+index.origin_requirements.sha256+"'"));
 c('checkout.index',plan.checkout_payload_index_sha256===pin('checkout_payload_index.json').sha256&&transport.checkout.index.sha256===plan.checkout_payload_index_sha256);
 c('checkout.restorer',cur['restore_inputs.py'].includes('CHECKOUT_INDEX_BYTES = '+pin('checkout_payload_index.json').bytes)&&cur['restore_inputs.py'].includes("index['total_payload_bytes'] == "+index.total_payload_bytes));
 c('count_guard.scalar',cur['require_actual_dependencies.py'].includes("source_inventory['accepted_base_rows'] == 30")&&!cur['require_actual_dependencies.py'].includes("len(source_inventory['accepted_base_rows'])"));
 c('count_guard.destinations',(cur['restore_inputs.py'].match(/int\('81'\)/g)||[]).length===2);
 c('count_guard.contents',(cur['restore_inputs.py'].match(/int\('80'\)/g)||[]).length===1);
 c('count_guard.source_sizes',(cur['run_first_compile.py'].match(/, 22119\)/g)||[]).length===2);

 c('failure.closed',failure.original_intake_closed===true&&failure.original_log_requests===1&&failure.decoder_invocations===1&&failure.original_artifact.reads===0);
 c('failure.rejection',failure.status==='REJECTED_LEAN_ELABORATION_FAILURE_SOURCE_REPAIR_REQUIRED'&&failure.compiler_calls===1&&failure.compiler_returncode===1&&failure.actual_object===null&&failure.failed_diagnostic_sorryAx_rejected===true&&eq(failure.error_lines,[133,175,182,202,356]));
 c('failure.actual_source_run',failure.source_commit===I.failed_activation&&failure.run_id===51947167684&&failure.job_id===160610625690&&failure.attempt===1&&fc.original_source_commit===I.failed_activation);
 c('failure.changed_only',fc.changed_source_commit===I.source_commit&&fc.changed_source_sha256===source.sha256&&fc.changed_source_bytes===22119&&fc.same_source_retry_authorized===false&&fc.new_source_compile_limit===1);
 for(const[role,d]of Object.entries(fc.files))c('failure.alias.'+role,pin(d.path).sha256===d.sha256&&pin(d.path).bytes===d.bytes);
 const expected=Object.fromEntries(prevInp.protected_files.map(r=>[r.path,r.sha256]));
 expected[req.workspace_root+'/anchored_successor_normalization/native/lean/'+plan.module.replaceAll('.','/')+'.lean']=fc.original_source_sha256;
 const mapEq=(a,b)=>eq(Object.entries(a).sort(),Object.entries(b).sort());
 c('failure.protection_map',Object.keys(expected).length===76&&mapEq(receipt.protected_inputs_before,expected)&&mapEq(receipt.protected_inputs_after,expected)&&receipt.protected_inputs_unchanged===true);
 c('failure.command',eq(receipt.command,fc.original_command));
 c('failure.log',receipt.compiler_log_sha256===pin('original_failure/compiler.log').sha256&&failure.compiler_log_sha256===receipt.compiler_log_sha256);
 c('failure.harness',receipt.harness_sha256===o('plan.json').harness_sha256&&receipt.harness_sha256===fc.original_harness_sha256);
 c('failure.limits',receipt.timeout_seconds===60&&receipt.virtual_memory_limit_bytes===8589934592&&fc.lean_threads===1&&fc.stack_kib===262144);
 const ff=cur['metadata/derived_original_failure_function.py.txt'];
 for(const[name,obj]of Object.entries({contract:fc,failure,receipt,prior_inputs:prevInp,prior_requirements:prev,prior_inventory:prevInv,prior_plan:o('plan.json')})){
  const re=new RegExp("(?<![A-Za-z_])"+name+"\\['([A-Za-z_0-9]+)'\\]","g");
  for(const field of new Set([...ff.matchAll(re)].map(x=>x[1])))c('failure.selector.'+name+'.'+field,Object.prototype.hasOwnProperty.call(obj,field));}
 c('failure.before_provider',cur['run_first_compile.py'].indexOf('original_failure = require_original_failure')<cur['run_first_compile.py'].indexOf('workspace, parent_inventory, provenance = context'));
 c('failure.dispatch',I.dispatch_fields.includes('original_failure_contract_sha256')&&plan.original_failure_contract_sha256===pin('original_failure_contract.json').sha256);
 for(const[path,d]of Object.entries(I.derivations)){
  let s=old[path];c('derivative.input.'+path,eq(H.identity(s),d.input));
  for(const e of d.operations){c('derivative.forward.'+path+'.'+e.label,s.split(e.from).length-1===e.count);s=s.split(e.from).join(e.to);}
  c('derivative.output.'+path,s===cur[path]&&eq(H.identity(s),d.output));
  for(const e of [...d.operations].reverse()){c('derivative.inverse.'+path+'.'+e.label,s.split(e.to).length-1===e.count);s=s.split(e.to).join(e.from);}
  c('derivative.restored.'+path,s===old[path]);}
 for(const[field,path]of Object.entries(I.plan_bindings))c('plan.digest.'+field,plan[field]===pin(path).sha256);
 for(const r of plan.compile_source_files)c('compile.file.'+r.path,pin('compile_source/'+r.path).sha256===r.sha256&&pin('compile_source/'+r.path).bytes===r.bytes);
 c('compile.files',plan.compile_source_files.length===7&&new Set(plan.compile_source_files.map(x=>x.path)).size===7);
 c('compile.review_path',cur['install_new_source.py'].includes("D/'source_api_review_repair1.json'")&&cur['run_first_compile.py'].includes("'independent_repair_source_API_review.json'"));
 c('compile.limits',plan.first_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144&&plan.hosted_target_compile_limit===1);
 c('compile.command',eq(plan.compiler_command,o('plan.json').compiler_command));
 c('compile.no_old_proof',plan.old_import_compiles===0&&plan.old_proof_replays===0&&plan.official_replays===0&&plan.fresh_imported_axiom_audits===0);
 for(const p of ['print_retained_diagnostics.py','stdout_export_contract.json','workflow.yml.draft'])c('protocol.unchanged.'+p,cur[p]===old[p]);
 c('protocol.bounds',plan.stdout_diagnostic.fixed_paths===23&&plan.stdout_diagnostic.maximum_file_bytes===4194304&&plan.stdout_diagnostic.maximum_total_bytes===16777216&&plan.stdout_diagnostic.chunk_bytes===3072&&plan.stdout_diagnostic.maximum_original_utf8_bytes===67108864);
 c('protocol.new_binding_required',plan.unchanged_decoder_source_requires_new_operational_binding===true&&plan.owned_stdout_decoder===null);
 const cs=cur['run_first_compile.py'],bs=cs.slice(cs.indexOf('    bindings = {'),cs.indexOf('\n    for key, value in bindings.items():'));
 const dfs=[...bs.matchAll(/'([a-z_0-9]+)':\s*(PLAN_SHA|digest\([^\n]*?\)|plan\['([a-z_0-9]+)'\])/g)].map(m=>m[1]);
 c('dispatch.source_extraction',dfs.length===21&&eq(dfs,I.dispatch_fields));
 for(const key of new Set([...cs.matchAll(/(?<![A-Za-z_])plan\['([A-Za-z_0-9]+)'\]/g)].map(x=>x[1])))c('coordinator.plan_selector.'+key,Object.prototype.hasOwnProperty.call(plan,key));
 c('ancestry.failure_parent',I.failure_commit.sha===I.failed_custody&&eq(I.failure_commit.parents.map(x=>x.sha),[I.failed_activation]));
 c('ancestry.operations_parent',plan.operations_history_parent===I.failed_custody&&plan.prior_activation_commit===I.failed_activation);
 c('future.actual_slots',["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"].every(k=>plan[k]===null));
 const failed=records.filter(r=>!r.pass);
 return {schema:'p196-native-lookup-elaboration-repair1-source-metadata-checks-v1',status:failed.length?'FAIL_SOURCE_METADATA':'PASS_SOURCE_METADATA_ONLY',check_count:records.length,passed_checks:records.length-failed.length,failed_checks:failed.length,all_checks_pass:failed.length===0,records,subject_calls:0,source_evaluations:0,compiler_calls:0,proof_calls:0,decoder_calls:0,original_calls:0};
}
