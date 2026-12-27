function validateTen4Scope(scope,core,selected,native652,H,sourceText,coreText,selectedText) {
 const checks=[],ck=(label,ok)=>checks.push({label,pass:!!ok}),by=new Map(core.pairs.map((r,i)=>[r.module,{...r,accepted_ordinal:i+1}])),provided=new Map(selected.map(r=>[r.module,r])),targets=scope.ordered_sources,emitted=new Set(),reachable=new Set(),prior=new Set();
 ck("Exact core695 source identity",H.id(coreText).sha256===scope.core695.sha256&&core.accepted_count===695&&by.size===695);
 ck("Exact Copy362 selected-manifest identity",H.id(selectedText).sha256===scope.copy362_selected_manifest.sha256&&provided.size===362);
 ck("Four pending sources",targets.length===4&&new Set(targets.map(t=>t.module)).size===4);
 ck("355 closure rows",scope.accepted_closure.length===355);
 ck("Seven unused provider rows",scope.copy362_unused_exact7.length===7);
 for(const row of scope.accepted_closure){
  const a=by.get(row.module),p=provided.get(row.module);
  ck("Current accepted identity "+row.module,!!a&&row.accepted_ordinal===a.accepted_ordinal);
  for(const k of ["source_sha256","object_sha256","imports"])ck("Current tuple "+row.module+" "+k,!!a&&JSON.stringify(row[k])===JSON.stringify(a[k]));
  ck("Copy362 tuple "+row.module,!!p&&p.ordinal===row.accepted_ordinal&&p.source_sha256===row.source_sha256&&p.object_sha256===row.object_sha256&&JSON.stringify(p.imports)===JSON.stringify(row.imports));
  ck("Accepted ordering uniqueness "+row.module,!emitted.has(row.module));
  for(const d of row.imports.filter(x=>x.startsWith("P196.")))ck("Accepted dependency precedes "+row.module+" -> "+d,emitted.has(d));
  emitted.add(row.module);
 }
 function visit(m){if(!m.startsWith("P196.")||reachable.has(m))return;const a=by.get(m);ck("Recursive accepted import available "+m,!!a);if(!a)return;reachable.add(m);for(const d of a.imports)visit(d);}
 for(let i=0;i<targets.length;i++){const t=targets[i],s=scope.source_texts[t.source_file],id=H.id(s),peer=scope.complete_peer_reports[t.independent_peer.git_blob];
  ck("Pending target position "+t.module,t.position===i+1&&!by.has(t.module)&&!prior.has(t.module));
  ck("Exact source bytes "+t.module,["bytes","sha256","git_blob"].every(k=>id[k]===t.source[k]));
  ck("Exact source imports "+t.module,JSON.stringify([...s.matchAll(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(m=>m[1]))===JSON.stringify(t.imports));
  ck("Full independent source peer text "+t.module,typeof peer==="string"&&["bytes","sha256","git_blob"].every(k=>H.id(peer)[k]===t.independent_peer[k]));
  const printed=[...s.matchAll(/^[ \t]*#print[ \t]+axioms[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(m=>m[1]);
  ck("Exact source audit selectors "+t.module,JSON.stringify(printed)===JSON.stringify(t.print_selectors));
  ck("Full qualified public audit metadata "+t.module,t.qualified_audit_names.length===printed.length&&t.qualified_audit_names.every(n=>n.startsWith("UniformCapLeftTailDynamics.")&&!n.includes("_private")));
  ck("autoImplicit false "+t.module,/set_option[ \t]+autoImplicit[ \t]+false/.test(s));
  ck("Unchanged4M heartbeats "+t.module,/set_option[ \t]+maxHeartbeats[ \t]+4000000/.test(s));
  for(const d of t.imports)if(d.startsWith("P196.")&&!prior.has(d))visit(d);
  prior.add(t.module);
 }
 ck("Exact recursive355 closure",reachable.size===355&&[...reachable].every(m=>emitted.has(m)));
 const unused=[...provided.keys()].filter(m=>!emitted.has(m)).sort(),expected=scope.copy362_unused_exact7.map(r=>r.module).sort();
 ck("Exactly seven unused provider modules",JSON.stringify(unused)===JSON.stringify(expected));
 for(const r of scope.copy362_unused_exact7){const p=provided.get(r.module);ck("Exact unused provider row "+r.module,!!p&&JSON.stringify(p)===JSON.stringify(r));}
 const bytes=scope.accepted_closure.reduce((n,r)=>{const p=provided.get(r.module);return n+(p?p.source.bytes+p.object.bytes:0);},0),unusedBytes=scope.copy362_unused_exact7.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0);
 ck("355 staging bytes290979864",bytes===290979864);
 ck("Seven unused bytes6460149",unusedBytes===6460149);
 ck("Complete Copy362 byte conservation",bytes+unusedBytes===297440013);
 ck("Four source byte count63363",targets.reduce((n,t)=>n+t.source.bytes,0)===63363);
 ck("38 body count",targets.reduce((n,t)=>n+t.theorem_body_count,0)===38);
 ck("23 qualified audits",targets.reduce((n,t)=>n+t.qualified_audit_names.length,0)===23);
 const existing=new Set(native652.targets.map(t=>t.module));
 ck("No overlap with frozen native652",targets.every(t=>!existing.has(t.module))&&scope.frozen652_overlap.length===0);
 ck("All33 retained contract rebindings literal",scope.current_ten_contract_rebindings.length===33&&scope.current_ten_contract_rebindings.every(r=>r.literal===true));
 return{schema:"p196-ten4-inert-scope-and-input-validation/v1",counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length},checks,scope:{targets:4,theorem_bodies:38,audits:23,source_bytes:63363,selected_pairs:355,provider_union_pairs:362,unused_pairs:7,selected_bytes:bytes,unused_bytes:unusedBytes},mathematical_reviews_adopted_not_rerun:true,actions:{native:0,provider:0,original_endpoint:0,accepted_proof_replay:0,ref:0}};
}
