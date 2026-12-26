function validateExtensionOfficialSource(files,H){
 const counts={};let checks=0;const need=(v,k)=>{checks++;counts[k]=(counts[k]||0)+1;if(!v)throw Error(k);};
 const stable=v=>Array.isArray(v)?v.map(stable):(v&&typeof v==='object'?Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])])):v);
 const obj=p=>JSON.parse(files[p]), equal=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const scope=files['source_scope.py.inc'],wrapper=files['run_first_replay.py.template'],parentScope=files['history/accepted_native_official/source_scope.py.inc'],parentWrapper=files['history/accepted_native_official/run_first_replay.py.template'],guard=files['reference/require_actual_dependencies.py'];
 for(const [key,parent,actual] of [['scope',parentScope,scope],['wrapper',parentWrapper,wrapper]]){
  const d=obj(key+'_derivation.json');let x=parent;
  need(d.parent_sha256===H(parent).sha256&&d.parent_bytes===H(parent).bytes,'derivative parent');
  need(d.operation_count===d.operations.length&&d.replacement_count===d.operations.reduce((n,r)=>n+r.count,0),'derivative counters');
  for(const e of d.operations){need(H(x).sha256===e.input_sha256,'operation input hash');const at=[];for(let a=0;;){const i=x.indexOf(e.from,a);if(i<0)break;at.push(i);a=i+e.from.length;}
   need(at.length===e.count&&equal(at,e.positions_in_input),'exact operation occurrences');x=x.split(e.from).join(e.to);need(H(x).sha256===e.output_sha256,'operation output hash');}
  need(x===actual&&H(actual).sha256===d.output_sha256&&H(actual).bytes===d.output_bytes,'full forward inverse target');
  for(const e of d.operations.slice().reverse())for(const at of e.positions_in_output.slice().reverse()){need(x.slice(at,at+e.to.length)===e.to,'inverse anchor');x=x.slice(0,at)+e.from+x.slice(at+e.to.length);}
  need(x===parent,'full inverse parent');
 }
 const block=(s,name)=>{const i=s.indexOf('def '+name+'(');need(i>=0,'function exists');const next=s.indexOf('\ndef ',i+1);return s.slice(i,next<0?s.length:next);};
 for(const name of ['need','sha','write','_audit','protected'])need(block(wrapper,name)===block(parentWrapper,name),'unchanged accepted wrapper function');
 const adapter=guard.slice(guard.indexOf('def accepted_primary_view('),guard.indexOf('\ndef require_dependencies(')).trimEnd()+'\n';
 const canonical=guard.slice(guard.indexOf('def canonical('),guard.indexOf('\ndef relative(')).trimEnd()+'\n';
 need(scope.startsWith(canonical+'\n'+adapter+'\n'),'exact accepted two-schema adapter');
 need(wrapper.includes(scope)&&wrapper.indexOf(scope)===wrapper.lastIndexOf(scope),'exact scope included once');
 const ancestry=s=>s.slice(s.indexOf("    inherited = dict(accepted['accepted_module_pins'])"),s.indexOf("    ancestor_pairs = dict(inherited)")+"    ancestor_pairs = dict(inherited)".length);
 need(ancestry(scope)===ancestry(parentScope),'all accepted79 ancestor gates unchanged');
 need(H(files['replay_owned_module.py']).sha256==='6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c','unchanged official helper');
 const plan=obj('reference/endpoint_plan.json'),inv=obj('reference/import_inventory.json'),inputs=obj('reference/original_compile_execution_inputs.json'),req=obj('reference/original_compile_requirements.json'),compilePlan=obj('reference/original_compile_plan.json'),contracts=obj('accepted_dependency_contracts.json'),binding=obj('official_binding.unbound.json'),depBinding=obj('reference/dependency_binding.json');
 const source=files['reference/ProfileOriginalNumericExtension.lean.txt'];
 need(H(source).bytes===6994&&H(source).sha256===plan.source_sha256&&plan.source_sha256===binding.source_sha256,'exact namespace-repaired source');
 need(plan.module_count===1&&plan.endpoint_count===1&&equal(plan.endpoints,['original_invariant_has_checked_numeric_extension'])&&plan.namespace===binding.namespace,'one original endpoint');
 need(equal(plan.qualified_endpoints,[binding.namespace+'.'+plan.endpoints[0]]),'qualified endpoint');
 const direct=source.split('\n').filter(s=>s.startsWith('import ')).map(s=>s.slice(7).trim());
 need(equal(direct,inv.direct_imports)&&equal(direct,inv.direct_p196_imports)&&equal(direct,plan.direct_imports)&&direct.length===2,'exact original direct imports');
 need(inv.schema==='p196-original-numeric-extension-actual-accepted-import-inventory-v1'&&inv.accepted_dependency_modules===92&&inv.prospective_total_module_closure===93&&inv.modules.length===92,'actual inventory schema counts');
 const inventoryPairs={},rows={};
 for(const r of inv.modules){need(!rows[r.module]&&r.source_bytes>0&&r.object_bytes>=64&&/^[0-9a-f]{64}$/.test(r.source_sha256)&&/^[0-9a-f]{64}$/.test(r.object_sha256),'actual unique import descriptors');rows[r.module]=r;inventoryPairs[r.module]={source:r.source_sha256,object:r.object_sha256};}
 const visited=new Set(),stack=new Set();
 function walk(name){need(Object.prototype.hasOwnProperty.call(rows,name),'import graph node');need(!stack.has(name),'import graph acyclic');if(visited.has(name))return;stack.add(name);for(const child of rows[name].direct_p196_imports)walk(child);stack.delete(name);visited.add(name);}
 direct.forEach(walk);need(visited.size===92,'all imports reachable');
 const closure={},views={},adapterReadPaths=[];
 const nativeAt=adapter.indexOf("    if group == 'native':"),elseAt=adapter.indexOf("    else:",nativeAt),endAt=adapter.indexOf("    primary['modules']");
 for(const group of ['native','numeric']){
  const raw=files['reference/actual_parent/'+group+'/primary.json'],original=JSON.parse(raw),acceptance=obj('reference/actual_parent/'+group+'/independent_review.json'),invocation=obj('reference/actual_parent/'+group+'/invocation.json'),c=contracts.groups[group];
  need(H(raw).sha256===c.primary_sha256&&H(files['reference/actual_parent/'+group+'/independent_review.json']).sha256===c.independent_review_sha256,'exact original parent raw hashes');
  need(original.schema===c.primary_schema&&original.status===c.primary_status&&acceptance.schema===c.independent_review_schema&&acceptance.status===c.independent_review_status,'genuine parent schema/status');
  need(Array.isArray(original.incomplete_modules)&&original.incomplete_modules.length===0&&original.modules.length===1,'genuine empty-list incomplete schema');
  const row=JSON.parse(JSON.stringify(original.modules[0])),primary=JSON.parse(JSON.stringify(original)),accepted=JSON.parse(JSON.stringify(acceptance));
  const fixture={original,acceptance,invocation,contract:c,row:original.modules[0]};
  const active=adapter.slice(0,nativeAt)+(group==='native'?adapter.slice(nativeAt,elseAt):adapter.slice(elseAt,endAt))+adapter.slice(endAt);
  const pattern=/\b(original|acceptance|invocation|contract|row)((?:\['[^'\n]+'\]|\[\d+\])+)/g;let m;
  while((m=pattern.exec(active))){const keys=[...m[2].matchAll(/\['([^'\n]+)'\]|\[(\d+)\]/g)].map(x=>x[1]===undefined?Number(x[2]):x[1]);let val=fixture[m[1]];for(const k of keys){need(val!==null&&val!==undefined&&Object.prototype.hasOwnProperty.call(val,k),'actual adapter JSON selector exists');val=val[k];}adapterReadPaths.push({group,root:m[1],keys});}
  primary.incomplete_modules=0;
  if(group==='native'){
   need(acceptance.root_final_adoption===true&&acceptance.independent_actual_result_acceptance===true&&acceptance.fresh_kernel_replays===1&&acceptance.fresh_imported_endpoint_audits===1,'Native actual FULL adoption');
   need(original.raw_official_protection_keys===acceptance.raw_protection_keys&&original.raw_official_protection_keys===Object.keys(invocation.protected_before).length&&original.raw_official_protection_keys===c.protected_original_keys,'Native original protection map');
   need(original.plan_sha256===acceptance.official_plan_sha256&&original.wrapper_sha256===acceptance.wrapper_sha256,'Native actual original plan/wrapper');
   primary.status='PASS';primary.protected_file_count=original.raw_official_protection_keys;primary.protected_inputs=invocation.protected_before;
   row.endpoints=row.endpoints.map(x=>row.namespace+'.'+x);row.invocation_receipt_sha256=original.invocation.sha256;row.official_receipt_sha256=original.official_receipt.sha256;row.ordered_axiom_audit=original.fresh_ordered_axioms;
   need(!Object.prototype.hasOwnProperty.call(row,'source_bytes')&&acceptance.source.bytes===c.source_bytes,'Native missing row size bound to actual acceptance source bytes');
   accepted.primary_sha256=acceptance.primary.sha256;accepted.source_sha256=acceptance.source.sha256;accepted.object_sha256=acceptance.object.sha256;accepted.invocation_receipt_sha256=acceptance.invocation.sha256;
  }else{
   need(acceptance.all_checks_pass===true&&acceptance.source_recompiles===0&&acceptance.accepted_import_replays===0&&acceptance.module.module===row.module,'Numeric actual FULL adoption');
   need(acceptance.official_protected_entries===original.protected_file_count&&original.protected_file_count===Object.keys(original.protected_inputs).length&&original.protected_file_count===c.protected_original_keys,'Numeric original protection map');
   for(const key of ['source_sha256','object_sha256','official_receipt_sha256','invocation_receipt_sha256'])accepted[key]=acceptance.module[key];
   need(row.source_bytes===c.source_bytes,'Numeric original row source size');
  }
  need(accepted.primary_sha256===c.primary_sha256&&accepted.source_sha256===c.source_sha256&&accepted.object_sha256===c.object_sha256,'accepted original normalized identity');
  need(accepted.invocation_receipt_sha256===H(files['reference/actual_parent/'+group+'/invocation.json']).sha256&&row.invocation_receipt_sha256===accepted.invocation_receipt_sha256,'exact original parent invocation hash');
  need(invocation.status==='PASS'&&equal(invocation.protected_before,invocation.protected_after),'parent invocation unchanged original maps');
  for(const [k,val] of Object.entries({module_count:1,fresh_kernel_replays:1,fresh_endpoint_audits:c.endpoints.length,incomplete_modules:0,accepted_dependency_modules:c.accepted_dependencies,accepted_dependency_compiles:0,accepted_dependency_replays:0,source_recompiles_during_official_gate:0}))need(primary[k]===val&&Number.isInteger(primary[k]),'normalized actual parent count');
  need(primary.status==='PASS'&&primary.plan_sha256===c.plan_sha256&&primary.wrapper_sha256===c.wrapper_sha256&&primary.compiler_sha256===compilePlan.runtime.compiler_sha256&&primary.checker_sha256===compilePlan.runtime.checker_sha256,'normalized actual original tools/plan');
  need(row.module===c.module&&row.source_sha256===c.source_sha256&&row.object_sha256===c.object_sha256&&row.object_bytes===c.object_bytes&&row.compile_receipt_sha256===c.compile_receipt_sha256&&equal(row.endpoints,c.endpoints),'original direct parent source/object/endpoints');
  need(rows[row.module].source_bytes===c.source_bytes&&rows[row.module].object_bytes===c.object_bytes&&rows[row.module].source_sha256===c.source_sha256&&rows[row.module].object_sha256===c.object_sha256,'direct parent actual inventory');
  views[group]={...primary,modules:[row]};
  const pairs={...primary.accepted_module_pins,[row.module]:{source:row.source_sha256,object:row.object_sha256}};
  need(Object.keys(primary.accepted_module_pins).length===c.accepted_dependencies&&Object.keys(pairs).length===c.accepted_dependencies+1,'each complete accepted closure');
  closure[group]=pairs;
 }
 const common=Object.keys(closure.native).filter(k=>Object.prototype.hasOwnProperty.call(closure.numeric,k));need(Object.keys(closure.native).length===91&&Object.keys(closure.numeric).length===86&&common.length===85,'actual 91/86 shared85 union');
 const merged={};for(const pairs of Object.values(closure))for(const [k,v] of Object.entries(pairs)){need(!merged[k]||equal(merged[k],v),'all shared object pairs exact');merged[k]=v;}
 need(Object.keys(merged).length===92,'actual accepted92 union');
 for(const [k,pin] of Object.entries(inventoryPairs))need(equal(pin,merged[k]),'all original imported source/object pairs');
 need(inputs.protected_files.length===3968&&req.required_paths===3968&&req.destinations.length===3968&&Object.keys(req.contents).length===2071,'original input restoration counts');
 const destinations=Object.fromEntries(req.destinations.map(r=>[r.path,r]));const seen=new Set();
 for(const r of inputs.protected_files){need(r.path.startsWith('/workspace/scratch/41adaf5a294f/')&&!r.path.includes('/../')&&!seen.has(r.path),'canonical unique old input');seen.add(r.path);const d=destinations[r.path];need(d&&d.sha256===r.sha256&&d.bytes===r.bytes,'unchanged original restoration descriptor');}
 need(inputs.dependency_count===92&&inputs.complete_closure_count===93&&inputs.import_inventory_sha256===H(files['reference/import_inventory.json']).sha256&&inputs.new_target_compile_executed===false,'unchanged input boundary schema');
 for(const [raw,pin] of [[files['reference/endpoint_plan.json'],compilePlan.endpoint_plan_sha256],[files['reference/import_inventory.json'],compilePlan.inventory_sha256],[files['reference/original_compile_execution_inputs.json'],compilePlan.execution_inputs_sha256],[files['reference/compile_harness.py.txt'],compilePlan.harness_sha256],[files['accepted_dependency_contracts.json'],compilePlan.acceptance_contracts_sha256]])need(H(raw).sha256===pin,'actual immutable named compile pin');
 need(scope.includes("'b4e343b50efc5f5aebb46c6f604985a1163100ca'")&&scope.includes("'reproduction/actual196_profile_original_numeric_extension_41ada/hosted_checkout_repair1_compile'"),'exact source packet directory guard');
 need(wrapper.includes("D = ROOT / 'profile_original_numeric_extension/checkout_repair1_compile'")&&wrapper.includes("PLAN_SHA = '__ACTUAL_PLAN_SHA__'"),'same original compile root and inert plan token');
 need(!scope.includes('hosted_compile_repair_0001')&&!scope.includes('BOUND_ACTUAL_IMAGE_COMPACT_ACCEPTANCE'),'no obsolete target boundary literals');
 need(Object.values(binding).filter(x=>x===null).length===30&&binding.actual_object===null&&binding.independent_compiled_evidence_acceptance===null,'all thirty actual future fields null');
 need(binding.observed_original_provider.compiler_receipt_not_yet_read===true&&binding.observed_original_provider.original_raw_log_received===false&&binding.observed_original_provider.original_log_request_closed===true,'provider-only observation distinct from compile acceptance');
 need(binding.isolated_runtime_destination!==binding.original_runtime_destination&&!seen.has('/workspace/scratch/41adaf5a294f/'+binding.isolated_runtime_destination+'/NATIVE_RUNTIME_READY.json'),'fresh runtime destination disjoint');
 need(binding.future_official_calls===1&&binding.future_fresh_audit_count===1&&binding.per_step_seconds===1200&&binding.address_space_limit_bytes===8589934592&&binding.source_recompile===false&&binding.accepted_import_replays===0,'bounded one replay one audit no target compilation');
 return {schema:'p196-extension-first-official-inert-source-metadata-checks-v1',status:'PASS_SOURCE_METADATA_ONLY',checks,counts,actual_adapter_selectors:adapterReadPaths,scope_operations:29,scope_substitutions:32,wrapper_operations:10,wrapper_substitutions:11,unchanged_wrapper_functions:5,exact_accepted_adapter:true,accepted_dependencies:92,target_closure:93,original_protected_inputs:3968,original_payloads:2071,future_actual_nulls:30,scope_calls:0,wrapper_calls:0,helper_calls:0,compiler_calls:0,checker_calls:0,original_log_reads:0,archive_reads:0,decoder_calls:0,proof_calls:0};
}
