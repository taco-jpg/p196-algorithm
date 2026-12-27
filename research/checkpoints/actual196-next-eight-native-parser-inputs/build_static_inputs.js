function prepareEightStaticInputs(candidates, fullTypes, union, checker) {
 const need=(x,m)=>{if(!x)throw Error(m);}, same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const mods=candidates.targets.map(t=>t.module);
 need(mods.length===8&&new Set(mods).size===8,"Exact eight ordered sources");
 need(candidates.full_endpoint_count===11&&candidates.new_native_stages===24&&candidates.old_provider_count===114,"Exact 11/24/114 boundary");
 need(fullTypes.new_module_count===8&&fullTypes.new_endpoint_count===11&&fullTypes.modules.length===8,"Complete full-type counts");
 need(union.provider_count===114&&union.providers.length===114&&union.order.length===114&&new Set(union.order).size===114,"Exact114 old providers");
 need(same(union.order,union.providers.map(p=>p.module)),"Old provider order");
 const old=Object.fromEntries(union.providers.map(p=>{need(Number.isSafeInteger(p.object.bytes)&&p.object.bytes>0&&/^[0-9a-f]{64}$/.test(p.object.sha256),"Old object pin");return[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}];}));
 need(Object.keys(old).length===114&&mods.every(m=>!(m in old)),"No old/new collision");
 for(let i=0;i<8;i++){const t=candidates.targets[i],f=fullTypes.modules[i];need(f.module===t.module&&same(f.endpoints,t.endpoints),"Full-type target order");need(t.imports.every(m=>m==="Std"||m in old||mods.slice(0,i).includes(m)),"New import topology");for(const role of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])need(same(Object.keys(f[role]).sort(),[...t.endpoints].sort()),"Complete type-key set");for(const e of t.endpoints)need(typeof f.raw_public_types[e]==="string"&&f.raw_public_types[e].trim().length>0&&f.raw_public_types[e].trim()===f.raw_expanded_types[e].trim()&&f.full_public_types[e]===f.raw_public_types[e].trim()&&f.full_expanded_types[e]===f.raw_expanded_types[e].trim(),"Exact full/raw type relationship");need(same(t.source_axiom_resolved_endpoints,t.endpoints)&&same(t.audit_axiom_commands,t.endpoints),"Selected axiom command order");}
 need(checker==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9","Unchanged official checker");
 return{fullTypes,expectedOldObjects:old,expectedCheckerSha256:checker};
}
