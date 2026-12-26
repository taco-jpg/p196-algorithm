return function validateBridgeIdentityDerivationGraph(input,H) {
 const checks=[],f=input.files,programs=input.programs;
 const need=(name,value,actual=null,expected=null)=>checks.push({name,pass:!!value,actual,expected});
 const canonical=x=>Array.isArray(x)?x.map(canonical):(x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x);const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b)), pin=raw=>H.identity(raw), read=p=>JSON.parse(f[p]),c=input.config;
 need('exact Bridge source bytes',same(pin(f['compile_source/NativeEdgeAdmissionBridge.lean.txt']),{sha256:c.source.sha256,bytes:6224,git_blob:c.source.git_blob}),pin(f['compile_source/NativeEdgeAdmissionBridge.lean.txt']));
 for(const [name,d]of Object.entries(input.derivations)){
   const parent=input.parents[name],out=programs[name];
   need(name+': actual parent identity',same(pin(parent),d.parent));need(name+': actual output identity',same(pin(out),d.output));
   let forward=parent;
   for(let i=0;i<d.operations.length;i++){const e=d.operations[i],count=forward.split(e.before).length-1;need(name+': forward occurrence '+i,count===e.occurrences,count,e.occurrences);forward=forward.split(e.before).join(e.after);}
   need(name+': exact forward bytes',forward===out);let inverse=out;
   for(let i=d.operations.length-1;i>=0;i--){const e=d.operations[i],count=inverse.split(e.after).length-1;need(name+': inverse occurrence '+i,count===e.occurrences,count,e.occurrences);inverse=inverse.split(e.after).join(e.before);}
   need(name+': exact inverse bytes',inverse===parent);
 }
 const source=read('source_preparation/import_inventory.json'),inv=read('compile_source/harness/import_inventory.json'),binding=read('dependency_binding.json');
 const srcBy=Object.fromEntries(source.modules.map(r=>[r.module,r])),aliases=Object.fromEntries(inv.source_path_aliases.map(r=>[r.module,r])),added=Object.fromEntries(binding.added_import_records.map(r=>[r.module,r])),by=Object.fromEntries(inv.modules.map(r=>[r.module,r]));
 need('historical accepted30/pending3',source.modules.length===30&&source.pending_modules.length===3&&source.accepted_import_module_count===30&&source.pending_import_module_count===3);
 need('current unique33 accepted',inv.modules.length===33&&Object.keys(by).length===33&&inv.accepted_dependency_modules===33&&inv.required_dependency_modules===33&&inv.pending_full_dependency_modules===0&&inv.prospective_total_module_closure===34);
 const custody=read('history/corrected_edge_operations/reference/current_custody_inventory.json'),custodyBy=Object.fromEntries(custody.modules.map(r=>[r.module,r]));
 const verification=read('history/corrected_edge_operations/reference/native_cnf_verification.json');
 for(const row of inv.modules){
   const base=added[row.module]||srcBy[row.module];need(row.module+': original or added row exists',!!base);if(!base)continue;
   const projected=JSON.parse(JSON.stringify(base));
   if(aliases[row.module]){const a=aliases[row.module];need(row.module+': alias preserves hashes',a.source_sha256===base.source_sha256&&a.object_sha256===base.object_sha256&&a.source_from===base.source&&a.object_from===base.object);Object.assign(projected,{original_accepted_source_path:base.source,original_accepted_object_path:base.object,source:a.source_to,object:a.object_to});}
   need(row.module+': exact full projected row',same(row,projected));
   if(srcBy[row.module]){need(row.module+': exact original custody row',same(srcBy[row.module],custodyBy[row.module]));need(row.module+': accepted verification source',verification.source_modules_sha256[row.module]===row.source_sha256);}
   for(const role of ['source','object'])need(row.module+': '+role+' whole descriptor',typeof row[role]==='string'&&!row[role].startsWith('/')&&!row[role].includes('..')&&/^[0-9a-f]{64}$/.test(row[role+'_sha256'])&&(role==='object'||/^[0-9a-f]{40}$/.test(row[role+'_git_blob']))&&Number.isInteger(row[role+'_bytes'])&&row[role+'_bytes']>0);
   need(row.module+': explicit direct import list',Array.isArray(row.direct_p196_imports)&&row.direct_p196_imports.every(x=>typeof x==='string'&&by[x]));
 }
 const reached=new Set(),todo=[...inv.direct_p196_imports];while(todo.length){const n=todo.pop();if(reached.has(n))continue;reached.add(n);if(by[n])todo.push(...by[n].direct_p196_imports);}
 need('exact reachable33 union without new target',reached.size===33&&Object.keys(by).every(n=>reached.has(n))&&!reached.has(c.module));
 need('binding exact33 hash pairs',same(binding.accepted_module_pins,Object.fromEntries(inv.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]))));
 const api=read('compile_source/independent_source_API_review.json'),contracts=read('acceptance_contracts.json');
 for(const [k,v]of Object.entries(contracts.source_api.required_fields))need('historical source/API required '+k,same(api[k],v),api[k],v);
 need('same API aliases',f['compile_source/independent_source_API_review.json']===f['reference/root_source_api_review.json']);
 const sourceInventory=read('history/parent_source_inventory.json');
 need('exact source preparation28 inventory',sourceInventory.commit===c.source_commit&&sourceInventory.prefix===c.source_prefix&&sourceInventory.files.length===28);
 const byTree=Object.fromEntries(input.inertTree.filter(r=>r.type==='blob').map(r=>[r.path,r]));
 for(const row of sourceInventory.files){const old=byTree['source_preparation/'+row.path];need('original source path '+row.path,!!old&&old.sha===row.git_blob&&old.size===row.bytes);}
 const ep=read('compile_source/harness/endpoint_plan.json');
 need('all three exact qualified endpoints',same(ep.qualified_endpoints,c.endpoints)&&same(read('plan.json').endpoints,c.endpoints)&&ep.endpoint_count===3&&ep.source_sha256===c.source.sha256&&ep.source_bytes===6224);
 need('all three exact short endpoint names',same(ep.endpoints,c.endpoints.map(x=>x.slice(x.lastIndexOf('.')+1))));
 for(const row of input.inertBinding.accepted_modules){const current=by[row.module];need('all32 previously accepted whole pair '+row.module,current.source===row.source&&current.object===row.object&&current.source_sha256===row.source_sha256&&current.object_sha256===row.object_sha256&&current.source_bytes===row.source_bytes&&current.object_bytes===row.object_bytes&&current.source_git_blob===row.source_git_blob&&current.object_git_blob===row.object_git_blob);}
 return {schema:'p196-bridge-metadata-identity-derivation-graph-result-v1',checks_total:checks.length,checks_pass:checks.filter(x=>x.pass).length,all_checks_pass:checks.every(x=>x.pass),checks,subject_calls:0};
};