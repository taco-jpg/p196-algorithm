function(module,source,pendingRows=[]){
 const p="root95:r173:",clone=x=>JSON.parse(JSON.stringify(x)),pool=new Map();
 for(const key of ["Recovery179180","Recovery177178","SmallModesNative","LowZeroA1Native","NeutralFourThirteenNative"]){const M=load(p+key+"Manifest");if(M)for(const v of M.providers)pool.set(v.module,clone(v));}
 for(let n=147;n<=load(p+"CurrentCheckpoint").accepted_native_count;n++){const v=load(p+"Native"+n+"Provider");if(v)pool.set(v.module,clone(v));}
 for(const v of load(p+"AdditionalOriginalProviders")||[])pool.set(v.module,clone(v));
 const pending=new Map(pendingRows.map(v=>[v.module,clone(v)])),seen=new Set(),visiting=new Set(),edges=[],runtime=new Set(),accepted=[],usedPending=[],holes=[];
 const imports=s=>[...s.matchAll(/^import\s+([\w.]+)/gm)].map(m=>m[1]);
 function dfs(name){if(seen.has(name))return;if(visiting.has(name)){holes.push({kind:"cycle",module:name});return;}
  let row;if(name===module)row={module,imports:imports(source)};else row=pending.get(name)||pool.get(name);
  if(!row){if(name.startsWith("P196."))holes.push({kind:"missing",module:name});else runtime.add(name);return;}
  visiting.add(name);for(const dep of row.imports){edges.push({from:name,to:dep});dfs(dep);}visiting.delete(name);seen.add(name);
  if(name!==module){if(pending.has(name))usedPending.push(row);else accepted.push(row);}
 }
 dfs(module);const roles=accepted.length*2,raw=accepted.reduce((n,v)=>n+v.source.bytes+v.object.bytes,0);
 return{schema:"p196-original-provider-source-only-closure-v1",status:holes.length?"INCOMPLETE":"COMPLETE_METADATA_WITH_EXPLICIT_PENDING",target_module:module,accepted_providers:accepted.sort((a,b)=>a.module.localeCompare(b.module)),pending_suppliers:usedPending,holes,counts:{accepted:accepted.length,pending:usedPending.length,nodes:seen.size,project_edges:edges.filter(e=>seen.has(e.to)).length,raw_roles:roles,raw_bytes:raw},graph:edges,runtime:[...runtime],qualification:"Only exact original accepted source/object/import rows are reused. Pending source-only imports remain explicit and are excluded from accepted totals. This metadata is not proof verification."};
}