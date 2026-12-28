(function deriveNative642(oldFiles,core,providerFiles,repairedSource,H,P){
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>{const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;return JSON.stringify(norm(a))===JSON.stringify(norm(b));};
 const oldPlan=JSON.parse(oldFiles["target_plan.json"]),rootClosure=JSON.parse(providerFiles["root_authority/accepted337_closure.json"]),selection=JSON.parse(providerFiles["selected337_pairs.json"]),oldSelection=JSON.parse(oldFiles["provider_catalog.json"]).providers.original640;
 const rootIntake=JSON.parse(providerFiles["root_authority/original641_root_intake.json"]);
 const accepted=new Map(core.pairs.map((p,i)=>[p.module,{...p,ordinal:i+1}]));
 const targets=JSON.parse(JSON.stringify(oldPlan.targets.slice(4))),id=H.id(repairedSource);
 Object.assign(targets[0],{source_sha256:id.sha256,source_git_blob:id.git_blob,source_bytes:id.bytes});
 const targetNames=new Set(targets.map(t=>t.module)),facts={},prior=new Set();let bodies=0,audits=0,sourceBytes=0;
 targets.forEach((t,i)=>{
 const text=i===0?repairedSource:oldFiles[t.source_file],fp=P.sourceFacts(text),actual=H.id(text);facts[t.module]=fp;
 check("source_identity:"+t.module,actual.sha256===t.source_sha256&&actual.git_blob===t.source_git_blob&&actual.bytes===t.source_bytes);
 check("source_imports:"+t.module,eq(fp.imports,t.direct_imports));
 check("body_count:"+t.module,fp.bodies.length===t.theorem_body_count);
 check("audit_selectors:"+t.module,fp.audits.length===t.expected_audits.length&&fp.audits.every((a,j)=>t.expected_audits[j]===a||t.expected_audits[j].endsWith("."+a)));
 check("audit_public:"+t.module,fp.audits.every(a=>fp.declarations.some(d=>!d.private&&d.kind==="theorem"&&(d.name===a||a.endsWith("."+d.name)))));
 check("not_accepted:"+t.module,!accepted.has(t.module));
 check("imports_available:"+t.module,fp.imports.every(m=>!m.startsWith("P196.")||accepted.has(m)||prior.has(m)));
 check("guards_literal:"+t.module,/set_option\s+autoImplicit\s+false/.test(fp.clean)&&/set_option\s+maxHeartbeats\s+4000000/.test(fp.clean));
 if(i>0)check("literal_old_record:"+t.module,eq(t,oldPlan.targets[i+4])&&text===oldFiles[t.source_file]);
 bodies+=fp.bodies.length;audits+=fp.audits.length;sourceBytes+=actual.bytes;prior.add(t.module);
 });
 const reached=new Set(),active=new Set(),walk=[];
 function visit(m){if(!m.startsWith("P196."))return;
 if(targetNames.has(m)){for(const x of facts[m].imports)visit(x);return;}
 if(reached.has(m))return;if(active.has(m))throw Error("Accepted cycle "+m);
 const p=accepted.get(m);if(!p)throw Error("Missing accepted import "+m);
 active.add(m);for(const d of p.imports)visit(d);active.delete(m);reached.add(m);walk.push(m);}
 targets.forEach(t=>t.direct_imports.forEach(visit));
 const derived=core.pairs.map((p,i)=>({...p,ordinal:i+1})).filter(p=>reached.has(p.module));
 check("scope_totals",targets.length===22&&bodies===237&&audits===141&&sourceBytes===461805,{targets:targets.length,bodies,audits,sourceBytes});
 check("closure_cardinality",derived.length===337&&selection.length===337);
 check("provider_closure_exact_order",eq(derived,rootClosure.modules));
 check("root_target_order",eq(targets.map(t=>t.module),rootClosure.target_modules));
 const oldNames=new Set(oldSelection.map(p=>p.module));
 check("old333_preserved",oldSelection.length===333&&oldSelection.every(p=>reached.has(p.module)));
 check("only_new4",derived.filter(p=>!oldNames.has(p.module)).length===4&&derived.filter(p=>!oldNames.has(p.module)).every(p=>p.ordinal>=668&&p.ordinal<=671));
 check("accepted161_outside_scope",!derived.some(p=>p.ordinal===161));
 const emitted=new Set();
 selection.forEach((p,i)=>{const a=derived[i];
 check("pair_tuple:"+p.module,!!a&&p.module===a.module&&p.ordinal===a.ordinal&&eq(p.imports,a.imports)&&p.source_sha256===a.source_sha256&&p.object_sha256===a.object_sha256);
 check("pair_nested_hash:"+p.module,p.source.sha256===a.source_sha256&&p.object.sha256===a.object_sha256);
 check("pair_order:"+p.module,p.imports.every(d=>!d.startsWith("P196.")||emitted.has(d)));
 const old=oldSelection.find(x=>x.module===p.module),root=old?"p196_native641_original640_copy333/lean":"p196_native641_six_zero_leading_remaining/lean";
 check("pair_paths:"+p.module,p.source.relative===p.module.replaceAll(".","/")+".lean"&&p.object.relative===p.module.replaceAll(".","/")+".olean"&&p.source.archive_suffix===root+"/"+p.source.relative&&p.object.archive_suffix===root+"/"+p.object.relative);
 check("unobserved_modes:"+p.module,["source","object"].every(k=>p[k].full_archive_member===null&&p[k].crc32===null&&p[k].archive_mode===null&&p[k].mode==="0444"));
 if(old)check("literal_old_pair_pins:"+p.module,old.ordinal===p.ordinal&&old.source.bytes===p.source.bytes&&old.object.bytes===p.object.bytes&&old.source.sha256===p.source.sha256&&old.object.sha256===p.object.sha256&&eq(old.imports,p.imports));
 else {const admitted=rootIntake.accepted.find(x=>x.module===p.module);check("root_admitted_new_pair:"+p.module,!!admitted&&admitted.ordinal===p.ordinal&&admitted.source_bytes===p.source.bytes&&admitted.object_bytes===p.object.bytes&&admitted.source_sha256===p.source_sha256&&admitted.object_sha256===p.object_sha256);}
 emitted.add(p.module);
 });
 const proofBytes=selection.reduce((n,p)=>n+p.source.bytes+p.object.bytes,0);
 check("proof_byte_total",proofBytes===261115540);
 check("selected_body_total",selection.length*2+1===675);
 check("total_with_runtime",proofBytes+560416578===821532118);
 const fp0=P.sourceFacts(oldFiles[oldPlan.targets[4].source_file]),fp1=P.sourceFacts(repairedSource);
 check("first_all_headers_literal",eq(fp0.declarations.map(d=>[d.name,d.kind,d.private,d.header]),fp1.declarations.map(d=>[d.name,d.kind,d.private,d.header])));
 check("first_imports_options_audits_namespaces_literal",eq(fp0.imports,fp1.imports)&&eq(fp0.settings,fp1.settings)&&eq(fp0.audits,fp1.audits)&&eq(fp0.namespaces,fp1.namespaces));
 const changed=fp0.declarations.filter((d,i)=>d.complete!==fp1.declarations[i].complete).map(d=>d.name);
 check("only_three_private_body_changes",eq(changed,["phase54_eleven_small_factor","twelve_phase56_small_scalar","ten_repeated_scalar"])&&changed.every(n=>fp0.declarations.find(d=>d.name===n).private));
 return {schema:"p196-native642-independent-import-scope-derivation/v1",status:checks.every(c=>c.pass)?"PASS_STATIC_DERIVATION":"FAILED_STATIC_DERIVATION",accepted_count:671,base_commit:"c27e7bb1360b11ded1d9ca5ad0d8d30e17bcc660",targets:targets.map((t,i)=>({position:i+1,old641_position:i+5,module:t.module,source_sha256:t.source_sha256,source_git_blob:t.source_git_blob,source_bytes:t.source_bytes,direct_imports:t.direct_imports,theorem_bodies:t.theorem_body_count,expected_audits:t.expected_audits})),counts:{targets:targets.length,theorem_bodies:bodies,audits,source_bytes:sourceBytes,accepted_pairs:derived.length,proof_files:selection.length*2,proof_bytes:proofBytes,total_opened_bodies:selection.length*2+1,total_selected_bytes:proofBytes+560416578},accepted_pairs:derived,dependency_walk:walk,checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,execution:{compiler:0,checker:0,provider:0,original:0,executor:0,ref:0}};
})