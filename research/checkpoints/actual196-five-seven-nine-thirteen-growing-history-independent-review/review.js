function inspect(I,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(id,ok)=>checks.push({id,ok});
 ck("source_pin",eq(H(I.source),I.api.source));ck("audit_pin",eq(H(I.audit),I.api.audit));
 const f=I.delta.frames[0];ck("exact_one_frame",I.delta.frames.length===1&&I.old_source.split(f.before).length===2&&I.old_source.replace(f.before,f.after)===I.source&&I.source.replace(f.after,f.before)===I.old_source);
 const parsed=[...I.source.matchAll(/^theorem\s+(\w+)([\s\S]*?) := by/gm)];
 ck("one_complete_public_type",parsed.length===1&&parsed[0][1]===I.api.public[0].name&&parsed[0][2].trim()===I.api.public[0].raw_type);
 ck("audit_raw_type",I.audit.includes("example"+parsed[0][2]+" :="));
 const endpoint=I.api.module+"."+I.api.public[0].name;
 ck("ten_callers",I.api.public[0].explicit_callers.length===10&&I.audit.replace(/\s+/g," ").includes(endpoint+" "+I.api.public[0].explicit_callers.join(" ")));
 ck("axiom_set",I.audit.match(/^#print axioms /gm)?.length===1&&I.audit.includes("#print axioms "+endpoint)&&I.source.includes("#print axioms "+I.api.public[0].name));
 ck("no_bypass",!/\b(sorry|admit|native_decide)\b|^\s*axiom\s/m.test(I.source+I.audit));
 const flat=s=>s.replace(/\s+/g," ").trim();
 for(const d of I.api.definitions)ck("definition:"+d.name,flat(I.source).includes(flat(d.complete_definition))&&eq(H(d.complete_definition),d.identity));
 for(const u of I.api.used_original_declarations){const s=Object.values(I.used_sources).find(s=>H(s).git_blob===u.source.git_blob);ck("used_contract:"+u.name,!!s&&s.includes(u.complete_declaration));}
 ck("admissible_strict_fix",I.used_sources.Foundation.includes("(∀ i, i < L → q i ≤ 18)")&&I.source.includes("(Nat.lt_succ_of_le (ad.2.2.1 4 (by omega))) hr hUpper hn back emit"));
 const oldMap=new Map(I.original_pool.map(r=>[r.module,r])),rows=I.closure.accepted_providers;
 ck("145_accepted_zero_pending",rows.length===145&&I.closure.accepted_count===145&&I.closure.pending_count===0&&I.closure.pending_dependencies.length===0);
 const map=new Map();
 for(const r of rows){const normalize=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.blob}),row={module:r.module,source:normalize(r.source),object:normalize(r.object),imports:r.imports};map.set(r.module,row);const old=oldMap.get(r.module);ck("accepted_literal:"+r.module,!!old&&eq(row.source,old.source)&&eq(row.object,old.object)&&eq(row.imports,old.imports));}
 const roots=[...I.source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),seen=new Set(),missing=[];function visit(n){if(!n.startsWith("P196.")||seen.has(n))return;seen.add(n);const r=map.get(n);if(!r){missing.push(n);return;}r.imports.forEach(visit);}roots.forEach(visit);
 ck("minimal_complete_closure",missing.length===0&&seen.size===145);
 return {schema:"p196-root95-B-fifth-source-review-checks-v1",source:H(I.source),audit:H(I.audit),checks,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,public_endpoints:parsed.map(x=>({name:I.api.module+"."+x[1],raw_type:x[2],arguments:I.api.public[0].explicit_callers})),accepted_provider_builds:0,accepted_provider_replays:0};
}
