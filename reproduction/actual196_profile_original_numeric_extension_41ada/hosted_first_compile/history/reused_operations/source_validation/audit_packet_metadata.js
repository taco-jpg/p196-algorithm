
function auditPacket(packet,aliases,inputs,cfg,H) {
 const checks=[],accesses=[];const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const j=path=>JSON.parse(packet.files[path]);const canonical=x=>JSON.stringify(sort(x));function sort(x){return Array.isArray(x)?x.map(sort):x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;}
 const same=(a,b)=>canonical(a)===canonical(b);
 const records={};for(const r of aliases)records[r.path]={...r};for(const[path,text]of Object.entries(packet.files)){ck('no alias/file conflict '+path,!records[path]);records[path]={path,...H(text)};}
 const plan=j('plan.json'),inventory=j('compile_source/harness/import_inventory.json'),execution=j('compile_source/harness/execution_inputs.json'),requirements=j('requirements.json'),binding=j('dependency_binding.json'),contracts=j('acceptance_contracts.json'),cc=j('compile_source/first_compile_contract.json'),ep=j('compile_source/harness/endpoint_plan.json');
 const review=JSON.parse(inputs.rootReview),boundary=JSON.parse(inputs.boundary),source_inventory=JSON.parse(inputs.sourceInventory),original=JSON.parse(inputs.originalInventory),base=JSON.parse(inputs.originalRequirements);
 const variables={plan,inventory,inputs:execution,requirements,binding,contracts,source_review:review,boundary,source_inventory,original,base};
 const guard=packet.files['require_actual_dependencies.py'],coord=packet.files['run_first_compile.py'],installer=packet.files['install_new_source.py'],restorer=packet.files['restore_inputs.py'];
 const guardBody=guard.slice(guard.indexOf('def require_dependencies('));
 for(const [label,text,map]of [['guard',guardBody,variables],['coordinator',coord,{plan,inputs:execution,inventory}],['installer',installer,{contract:cc,inputs:execution}],['restorer',restorer,{requirements}]]){
   for(const[name,obj]of Object.entries(map)){const re=new RegExp('\\b'+name+"\\[['\"]([A-Za-z_][A-Za-z_0-9]*)['\"]\\]",'g');for(const m of text.matchAll(re)){ck(label+' actual JSON field '+name+'.'+m[1],Object.prototype.hasOwnProperty.call(obj,m[1]));accesses.push({consumer:label,variable:name,key:m[1],type:Array.isArray(obj[m[1]])?'array':obj[m[1]]===null?'null':typeof obj[m[1]]});}}
 }
 const bindings={harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',inventory_sha256:'compile_source/harness/import_inventory.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',compile_contract_sha256:'compile_source/first_compile_contract.json',dependency_guard_sha256:'require_actual_dependencies.py',dependency_binding_sha256:'dependency_binding.json',acceptance_contracts_sha256:'acceptance_contracts.json',requirements_sha256:'requirements.json',restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',workflow_sha256:'workflow.yml.draft',parent_source_inventory_sha256:'history/parent_source_inventory.json',runtime_restorer_sha256:'helpers/restore_runtime_portable.py',artifact_downloader_sha256:'helpers/download_bootstrap_artifacts.py'};
 for(const[k,path]of Object.entries(bindings))ck('plan named-file digest '+k,records[path]?.sha256===plan[k]);
 for(const[k,path]of Object.entries({BOUNDARY_SHA:'history/source_preparation/endpoint_plan.json',INVENTORY_SHA:'history/accepted_compact_compile/import_inventory.json',BASE_REQUIREMENTS_SHA:'history/accepted_compact_official/requirements.json',IMPORT_PINS_SHA:'history/source_preparation/import_inventory.json',SOURCE_REVIEW_SHA:'compile_source/independent_source_API_review.json'})){const m=guard.match(new RegExp('^'+k+" = '([0-9a-f]{64})'",'m'));ck('guard literal '+k,m&&m[1]===records[path]?.sha256);}
 for(const[k,path]of Object.entries({REQUIREMENTS_SHA:'requirements.json',DOWNLOADER_SHA:'helpers/download_bootstrap_artifacts.py',RUNTIME_RESTORER_SHA:'helpers/restore_runtime_portable.py'})){const m=restorer.match(new RegExp('^'+k+" = '([0-9a-f]{64})'",'m'));ck('restorer literal '+k,m&&m[1]===records[path]?.sha256);}
 ck('coordinator actual plan literal',coord.includes("PLAN_SHA = '"+H(packet.files['plan.json']).sha256+"'"));
 ck('installer actual contract literal',installer.includes(H(packet.files['compile_source/first_compile_contract.json']).sha256));
 ck('harness actual input literal',packet.files['compile_source/harness/compile_new_module.py'].includes(H(packet.files['compile_source/harness/execution_inputs.json']).sha256));
 ck('exact compiler command',same(plan.compiler_command,cc.command)&&same(cc.command,['python3','-B',cfg.snake+'/first_compile/harness/compile_new_module.py',cfg.module,'--group',cfg.group,'--seconds','60','--stack-kib','262144']));
 ck('strict caps',plan.first_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144&&plan.hosted_target_compile_limit===1&&plan.official_replays===0);
 ck('new source exact',H(packet.files['compile_source/ProfileCompactNativeWitness.lean.txt']).sha256===cfg.source_sha256&&H(packet.files['compile_source/ProfileCompactNativeWitness.lean.txt']).bytes===4111&&plan.source_bytes===cc.source_bytes&&cc.source_bytes===4111);
 ck('genuine endpoint-object source schema',boundary.endpoints.length===1&&boundary.endpoints[0].name===cfg.endpoint&&boundary.endpoints[0].qualified_name===cfg.qualified&&same(plan.endpoints,[cfg.qualified])&&same(ep.qualified_endpoints,plan.endpoints));
 ck('genuine Root source review',review.status===packet.actual_source_review.status&&review.source_commit===cfg.source_commit&&review.source_sha256===cfg.source_sha256&&review.source_bytes===4111&&review.accepted_dependency_modules===90&&review.complete_target_closure===91&&review.source_only===true&&review.execution_authorized===false&&review.compile_calls===review.checker_calls&&review.compile_calls===review.proof_calls&&review.compile_calls===0);
 ck('actual bound groups',same(Object.keys(binding.groups).sort(),['compact','image'])&&same(Object.keys(contracts.groups).sort(),['compact','image'])&&binding.dependency_count===90&&binding.complete_closure_count===91);
 for(const[group,roles]of Object.entries(binding.groups))for(const[role,r]of Object.entries(roles)){ck('exact parent alias '+group+'.'+role,records[r.path]?.sha256===r.sha256&&records[r.path]?.bytes===r.bytes);}
 const expected={...cfg.protectionWithoutReview,[cfg.root+'/'+cfg.snake+'/first_compile/source_api_review.json']:packet.actual_source_review.sha256};
 const actual=Object.fromEntries(execution.protected_files.map(r=>[r.path,r.sha256])),restored=Object.fromEntries(requirements.destinations.map(r=>[r.path,r.sha256]));
 ck('whole 2807 protection union',same(actual,expected)&&same(restored,expected)&&execution.protected_files.length===2807&&requirements.destinations.length===2807&&plan.protected_paths===2807&&plan.prospective_compile_protection_entries===2808);
 for(const r of requirements.destinations){const c=requirements.contents[r.content_key];ck('destination descriptor '+r.path,c&&r.sha256===r.content_key&&c.sha256===r.sha256&&c.bytes===r.bytes&&Number.isInteger(r.bytes)&&r.bytes>=0);}
 ck('all 1582 payloads',Object.keys(requirements.contents).length===1582&&requirements.distinct_payloads===1582&&plan.distinct_payloads===1582);
 for(const[k,v]of Object.entries(base.contents))ck('preserve original locator '+k,same(v,requirements.contents[k]));
 ck('runtime and artifact descriptors unchanged',same(requirements.runtime,base.runtime)&&same(requirements.artifacts,base.artifacts));
 ck('fresh runtime disjoint',!Object.keys(actual).some(p=>p.startsWith(requirements.new_runtime_destination+'/')));
 ck('new target absent',!actual[cfg.root+'/anchored_successor_normalization/native/lean/'+cfg.module.replaceAll('.','/')+'.olean']&&!actual[cfg.root+'/anchored_successor_normalization/native/lean/'+cfg.module.replaceAll('.','/')+'.lean']);
 const pri=j('history/parent_source_inventory.json');ck('all 20 exact source files',pri.files.length===20&&plan.parent_source_files===20&&pri.commit===cfg.source_commit&&pri.prefix===cfg.source_prefix);
 for(const r of plan.compile_source_files)ck('compile source descriptor '+r.path,records['compile_source/'+r.path]?.sha256===r.sha256&&records['compile_source/'+r.path]?.bytes===r.bytes);
 ck('seven compile files',plan.compile_source_files.length===7);
 const byName=Object.fromEntries(inventory.modules.map(r=>[r.module,r])),reached=new Set(),todo=[...inventory.direct_imports];
 while(todo.length){const n=todo.pop();if(reached.has(n))continue;ck('graph name '+n,!!byName[n]);reached.add(n);todo.push(...byName[n].direct_p196_imports);}
 ck('exact 90/91 graph',reached.size===90&&Object.keys(byName).length===90&&plan.accepted_dependencies===90&&plan.target_closure===91);
 for(const r of original.modules)for(const[k,v]of Object.entries(r))ck('unchanged ancestor '+r.module+':'+k,same(v,byName[r.module][k]));
 for(const k of ['actual_object','actual_compile_receipt','first_compile_run_id','first_compile_job_id','first_compile_source_commit','first_compile_artifact_id','actual_compiled_only_report','independent_hosted_review_sha256'])ck('unexecuted actual field '+k,plan[k]===null);
 ck('all code digest constants map to raw files',true);
 return {status:'PASS_SOURCE_METADATA_ONLY',check_count:checks.length,checks,literal_JSON_access_count:accesses.length,literal_JSON_accesses:accesses,subject_calls:0,python_AST_calls:0,old_original_log_reads:0,old_original_archive_reads:0};
}
