
function auditParents(fixtures,binding,contracts,inventory,protection,H){
 const checks=[],reads=[];const ck=(n,v)=>{checks.push({name:n,pass:!!v});if(!v)throw Error(n);};
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));function sort(x){return Array.isArray(x)?x.map(sort):x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;}
 function fields(label,obj,keys){for(const key of keys.split(' ')){ck(label+' field '+key,Object.prototype.hasOwnProperty.call(obj,key));reads.push({fixture:label,key,type:Array.isArray(obj[key])?'array':typeof obj[key]});}}
 const pairs={};
 for(const group of ['image','compact']){
  const raws=fixtures[group],d=binding.groups[group],c=contracts.groups[group];
  const p=JSON.parse(raws.primary),a=JSON.parse(raws.independent_review),o=JSON.parse(raws.official),i=JSON.parse(raws.invocation),cc=JSON.parse(raws.compile),r={...p.modules[0]},v={...p};
  for(const key of Object.keys(raws))ck(group+' raw '+key,H(raws[key]).sha256===d[key].sha256&&H(raws[key]).bytes===d[key].bytes);
  fields(group+' primary',p,'schema status module_count fresh_kernel_replays fresh_endpoint_audits compiler_sha256 checker_sha256 helper_sha256 modules accepted_module_pins protected_inputs');
  fields(group+' review',a,'status primary_sha256 source_sha256 object_sha256 official_receipt_sha256 invocation_receipt_sha256');
  fields(group+' official',o,'status module before after source_recompile address_space_limit_bytes timeout_per_step endpoints steps');
  fields(group+' invocation',i,'status module source_recompile expected_closure protected_before protected_after accepted_import_replays official_replays fresh_endpoint_audits official_receipt_sha256 plan_sha256 wrapper_sha256 helper_sha256 ordered_axiom_audit');
  fields(group+' compile',cc,'status returncode module source_sha256 object_sha256 object_bytes virtual_memory_limit_bytes timeout_seconds compiler_sha256 compiler_log_sha256 official_replay old_import_build protected_inputs_unchanged protected_inputs_before protected_inputs_after');
  fields(group+' module',r,'module source_sha256 object_sha256 object_bytes endpoints official_receipt_sha256 compile_receipt_sha256 ordered_axiom_audit');
  ck(group+' schema',p.schema===c.primary_schema&&p.status===c.primary_status&&p.modules.length===1);
  if(group==='image'){
   fields(group+' primary',p,'plan_sha256 wrapper_sha256 incomplete_modules accepted_dependency_modules accepted_dependency_compiles accepted_dependency_replays source_recompiles_during_official_gate protected_file_count');
   fields(group+' review',a,'official_plan_sha256 wrapper_sha256');
   ck(group+' exact top-level schema',a.status==='PASS_PROFILE_TRANSITION_IMAGE_ORIGINAL_FULL_ACCEPTANCE'&&p.plan_sha256===a.official_plan_sha256&&p.wrapper_sha256===a.wrapper_sha256);
  }else{
   fields(group+' primary',p,'full_kernel_acceptance source_recompile incomplete_official_modules complete_recovery_protected_key_count complete_recovery_protected_inputs original_official_protected_key_count accepted_import_module_count old_import_compiles old_proof_replays');
   fields(group+' module',r,'status namespace official_invocation_sha256');
   fields(group+' review',a,'recovery_protected_paths original_official_protection_entries original_plan_sha256 recovery_wrapper_sha256');
   ck(group+' existing adapter',a.status==='PASS_PROFILE_COMPACT_TRANSITION_SEPARATOR_ORIGINAL_FULL_ACCEPTANCE'&&r.status==='FULL_KERNEL_PASS'&&p.full_kernel_acceptance===true&&p.source_recompile===false&&p.incomplete_official_modules.length===0);
   ck(group+' recovery counts',p.complete_recovery_protected_key_count===Object.keys(p.complete_recovery_protected_inputs).length&&p.complete_recovery_protected_key_count===a.recovery_protected_paths&&p.original_official_protected_key_count===Object.keys(p.protected_inputs).length&&p.original_official_protected_key_count===a.original_official_protection_entries);
   Object.assign(v,{status:'PASS',accepted_dependency_modules:p.accepted_import_module_count,accepted_dependency_compiles:p.old_import_compiles,accepted_dependency_replays:p.old_proof_replays,source_recompiles_during_official_gate:0,incomplete_modules:0,protected_file_count:p.original_official_protected_key_count,plan_sha256:a.original_plan_sha256,wrapper_sha256:a.recovery_wrapper_sha256});
   r.endpoints=r.endpoints.map(e=>r.namespace+'.'+e);r.invocation_receipt_sha256=r.official_invocation_sha256;
  }
  fields(group+' normalized module',r,'invocation_receipt_sha256');
  for(const[k,n]of Object.entries({module_count:1,fresh_kernel_replays:1,fresh_endpoint_audits:c.endpoints.length,incomplete_modules:0,accepted_dependency_modules:c.accepted_dependencies,accepted_dependency_compiles:0,accepted_dependency_replays:0,source_recompiles_during_official_gate:0}))ck(group+' count '+k,Number.isInteger(v[k])&&v[k]===n);
  ck(group+' review chain',a.primary_sha256===d.primary.sha256&&a.source_sha256===c.source_sha256&&a.object_sha256===c.object_sha256&&a.official_receipt_sha256===d.official.sha256&&a.invocation_receipt_sha256===d.invocation.sha256);
  for(const k of ['module','source_sha256','object_sha256','object_bytes','endpoints'])ck(group+' target '+k,eq(r[k],c[k]));
  const closure={...p.accepted_module_pins,[r.module]:{source:r.source_sha256,object:r.object_sha256}};
  ck(group+' closure',Object.keys(p.accepted_module_pins).length===c.accepted_dependencies&&eq(o.before,closure)&&eq(o.after,closure)&&eq(i.expected_closure,closure));
  ck(group+' original tools',v.compiler_sha256==='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'&&v.checker_sha256==='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'&&v.helper_sha256==='6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c');
  ck(group+' original stage identity',o.status===i.status&&o.status==='PASS'&&o.module===r.module&&i.module===r.module&&o.source_recompile===false&&i.source_recompile===false&&i.accepted_import_replays===0&&i.official_replays===1&&i.fresh_endpoint_audits===c.endpoints.length);
  ck(group+' original limits',o.address_space_limit_bytes===8589934592&&o.timeout_per_step===1200&&eq(o.endpoints,c.endpoints));
  ck(group+' plan/wrapper/receipt',v.plan_sha256===i.plan_sha256&&i.plan_sha256===c.plan_sha256&&v.wrapper_sha256===i.wrapper_sha256&&i.wrapper_sha256===c.wrapper_sha256&&i.helper_sha256===v.helper_sha256&&r.official_receipt_sha256===d.official.sha256&&i.official_receipt_sha256===d.official.sha256&&r.invocation_receipt_sha256===d.invocation.sha256);
  ck(group+' stage log descriptors only',eq(o.steps.map(s=>s.stage),['official_kernel_replay','imported_axiom_audit'])&&o.steps.every(s=>s.returncode===0)&&o.steps[0].log_sha256===d.kernel_log.sha256&&o.steps[1].log_sha256===d.audit_log.sha256);
  ck(group+' original audit metadata',eq(r.ordered_axiom_audit,i.ordered_axiom_audit)&&eq(Object.keys(r.ordered_axiom_audit),c.endpoints)&&Object.values(r.ordered_axiom_audit).every(xs=>Array.isArray(xs)&&xs.every(x=>['propext','Classical.choice','Quot.sound'].includes(x))));
  ck(group+' original compiler receipt',cc.status==='COMPILER_SUCCESS'&&cc.returncode===0&&cc.module===r.module&&cc.source_sha256===r.source_sha256&&cc.object_sha256===r.object_sha256&&cc.object_bytes===r.object_bytes&&cc.virtual_memory_limit_bytes===8589934592&&cc.timeout_seconds>=1&&cc.timeout_seconds<=1200&&cc.compiler_sha256===v.compiler_sha256&&cc.compiler_log_sha256===d.compiler_log.sha256&&r.compile_receipt_sha256===d.compile.sha256&&cc.official_replay===false&&cc.old_import_build===false&&cc.protected_inputs_unchanged===true);
  ck(group+' original protection equality',eq(i.protected_before,i.protected_after)&&eq(cc.protected_inputs_before,cc.protected_inputs_after)&&v.protected_file_count===Object.keys(p.protected_inputs).length);
  for(const map of [p.protected_inputs,i.protected_before,cc.protected_inputs_before,p.complete_recovery_protected_inputs||{}])for(const[n,h]of Object.entries(map)){const path=n.startsWith('/')?n:'/workspace/scratch/41adaf5a294f/'+n;ck(group+' retained '+path,protection[path]===h);}
  for(const[n,pair]of Object.entries(closure)){ck(group+' common pair '+n,!pairs[n]||eq(pairs[n],pair));pairs[n]=pair;}
 }
 ck('90 actual accepted imports',Object.keys(pairs).length===90&&inventory.modules.length===90);
 for(const r of inventory.modules)ck('actual union pair '+r.module,eq(pairs[r.module],{source:r.source_sha256,object:r.object_sha256}));
 return {status:'PASS_SOURCE_METADATA_ONLY',checks,check_count:checks.length,json_fields:reads,json_field_count:reads.length,old_original_log_body_reads:0,original_archive_reads:0,subject_calls:0};
}
