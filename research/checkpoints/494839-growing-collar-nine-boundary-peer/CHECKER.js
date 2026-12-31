function declarations(raw,module,pin,H){
 const matches=[...raw.matchAll(/^(?:@\[[^\]\n]+\]\s+)?(?:(private|protected)\s+)?(?:(noncomputable)\s+)?(def|theorem|lemma|abbrev|structure|inductive|instance)\s+([A-Za-z0-9_]+)/gm)];
 return matches.map((m,k)=>{
 let block=raw.slice(m.index,matches[k+1]?.index??raw.length);
 const cutTail=block.search(/\n(?:\/--|\/-!|#print axioms|end(?:\s|$))/);if(cutTail>=0)block=block.slice(0,cutTail);
 block=block.trimEnd();let cut=-1;
 if(m[3]==="theorem"||m[3]==="lemma"){const q=block.indexOf(":= by");if(q>=0)cut=q;}
 if(cut<0){
 let depth=0;cut=block.length;
 for(let i=m[0].length;i<block.length;i++){
  const c=block[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;
  if(depth===0&&(block.slice(i,i+2)===":="||/^where\b/.test(block.slice(i))||block.slice(i,i+4)==="\n  |")){cut=i;break;}
 }
 }
 const header=block.slice(0,cut).trimEnd(),prefix=(m[1]?m[1]+" ":"")+(m[2]?m[2]+" ":"")+m[3]+" "+m[4],rest=header.replace(/^@\[[^\]\n]+\]\s+/,"").slice(prefix.length).trim();
 let depth=0,cpos=-1;for(let i=0;i<rest.length;i++){if("([{".includes(rest[i]))depth++;else if(")]}".includes(rest[i]))depth--;else if(rest[i]===":"&&depth===0){cpos=i;break;}}
 const binders=cpos<0?"":rest.slice(0,cpos).trim(),type=cpos<0?rest:rest.slice(cpos+1).trim();
 return {module,source:pin,kind:m[3],name:m[4],qualified_name:module+"."+m[4],visibility:m[1]||"public",full_header:header,binders,return_type:type,full_type:binders?"∀ "+binders+",\n  "+type:type,full_declaration:block,source_start_utf16:m.index,source_end_utf16:m.index+block.length,header_identity:H.textPin(header),declaration_identity:H.textPin(block)};
 });
}
function checkA9BoundaryPeer(I,H){
 const checks=[];const eq=(n,a,b)=>checks.push({name:n,ok:H.equal(a,b)}),ok=(n,a)=>checks.push({name:n,ok:!!a});
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),norm=s=>s.replace(/\s+/g," ").trim();
 const A=I.api,C=I.closure,S=I.source,D=I.driver,U=A.subjects[0],defs=declarations(S,U.module,H.textPin(S),H);
 eq("source.hash",H.textPin(S),pin(U.source));eq("source.literal",S,U.source_text);
 eq("driver.hash",H.textPin(D),pin(A.public_type_drivers[0].source));eq("driver.literal",D,A.public_type_drivers[0].source_text);
 eq("boundary_check_count",I.boundary_checks.comparisons,61);eq("boundary_failed",I.boundary_checks.failed,[]);
 for(const c of I.boundary_checks.checks)ok("prior_boundary."+c.name,c.ok);
 eq("declaration_count",defs.length,13);eq("api_declaration_count",A.own_declarations.length,13);
 let pub=0;
 const examples=[...D.matchAll(/^example([\s\S]*?) :=\n\s+([A-Za-z0-9_]+)[^\n]*$/gm)];
 eq("public_type_count",examples.length,12);
 for(let i=0;i<defs.length;i++){
  const p=defs[i],a=A.own_declarations[i],n=p.name;eq(n+".name",p.name,a.name);eq(n+".source",pin(a.source),H.textPin(S));
  eq(n+".header",p.full_header,a.full_header);eq(n+".type",norm(p.full_type),norm(a.full_type));
  eq(n+".declaration",p.full_declaration,a.full_declaration);eq(n+".extent",S.slice(a.source_start_utf16,a.source_end_utf16),a.full_declaration);
  eq(n+".header_hash",H.textPin(a.full_header),a.header_identity);eq(n+".declaration_hash",H.textPin(a.full_declaration),a.declaration_identity);
  if(p.visibility!=="private"){
   eq(n+".driver_type",norm(examples[pub][1]),norm(p.full_header.replace(/^(?:def|theorem)\s+\w+/,"")));
   eq(n+".driver_call",examples[pub][2],p.name);pub++;
  }
 }
 eq("public_count",pub,12);eq("audits.literal",D.match(/^#print axioms .*$/gm),S.match(/^#print axioms .*$/gm));
 eq("audits.count",S.match(/^#print axioms .*$/gm).length,11);
 eq("audits.qualified",S.match(/^#print axioms .*$/gm).map(x=>U.module+"."+x.slice(14)),A.ordered_audits);
 eq("source.inverse",I.inverse.after_text,S);eq("source.inverse_pin",pin(A.whole_inverse),I.inverse_pin);
 eq("whole_modules",C.modules.length,39);eq("unique_modules",new Set(C.modules.map(x=>x.module)).size,39);
 const edges=[];
 for(const m of C.modules){
  eq(m.module+".source_identity",H.textPin(m.source_text),pin(m.source));
  const imports=[...m.source_text.matchAll(/^import\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)).filter(x=>x.startsWith("P196."));
  eq(m.module+".imports",imports,m.imports.filter(x=>x.startsWith("P196.")));
  for(const provider of imports){ok(m.module+"->"+provider+".present",C.modules.some(x=>x.module===provider));edges.push({consumer:m.module,provider});}
 }
 const es=e=>e.map(x=>x.consumer+"->"+x.provider).sort();eq("graph.exact",es(edges),es(A.graph));eq("graph.closure",es(edges),es(C.graph));eq("graph.edge_count",edges.length,52);
 const seen=new Set(),stack=new Set();let cycle=false;function visit(n){if(stack.has(n)){cycle=true;return;}if(seen.has(n))return;seen.add(n);stack.add(n);for(const e of edges.filter(x=>x.consumer===n))visit(e.provider);stack.delete(n);}visit(U.module);eq("graph.root_cone",seen.size,39);eq("graph.acyclic",cycle,false);
 eq("direct_contract_count",A.direct_defining_contracts.length,38);
 for(const d of A.direct_defining_contracts){
  const m=C.modules.find(x=>x.module===d.module),n=d.qualified_name;
  eq(n+".source",pin(d.source),pin(m.source));eq(n+".literal_extent",m.source_text.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  ok(n+".header_prefix",d.full_declaration.startsWith(d.full_header));
  eq(n+".header_hash",H.textPin(d.full_header),d.header_identity);eq(n+".declaration_hash",H.textPin(d.full_declaration),d.declaration_identity);
 }
 eq("providers.count",A.current_provider_catalogue.length,32);
 for(const p of A.current_provider_catalogue){
  const r=I.cache.restored_rows.find(x=>x.module===p.module),m=C.modules.find(x=>x.module===p.module);
  eq(p.module+".actual_source",pin(p.source),pin(r.source));eq(p.module+".actual_object",pin(p.object),pin(r.object));
  eq(p.module+".receipt_custody",p.original_receipt_pins,r.member_pins ?? null); if(!r.member_pins){ok(p.module+".qualified_receipt",/^[0-9a-f]{40}$/.test(r.qualified_receipt?.git_blob||""));ok(p.module+".original_receipt",/^[0-9a-f]{40}$/.test(r.original_receipt?.git_blob||""));ok(p.module+".imported_type_receipt",/^[0-9a-f]{40}$/.test(r.imported_type_receipt?.git_blob||""));}eq(p.module+".closure_source",pin(p.source),pin(m.source));
 }
 eq("pending.count",A.current_pending_prerequisites.length,6);
 for(const p of A.current_pending_prerequisites)eq(p.module+".pending_source",pin(p.source),pin(C.modules.find(x=>x.module===p.module).source));
 const mon=C.modules.find(x=>x.module==="P196.OriginalArithmeticGuard.CurrentBadComplement");
 eq("monitor.fresh_source",pin(mon.source),I.monitor_peer.source);eq("monitor.fresh_fulltext",mon.source_text,I.monitor_source);
 eq("monitor.old_source_retained",C.monitor_overlay.original_source,I.adoption.failed[0].source.git_blob);
 eq("monitor.original_receipt",C.monitor_overlay.original_receipt,I.adoption.failed[0].receipt);
 eq("monitor.peer_pin",pin(A.monitor_repair.peer),I.monitor_peer_pin);
 eq("binary.peer_api",I.binary_peer.author_api.git_blob,A.parent_binary_api.git_blob);
 for(const p of I.binary_peer.subjects)ok("binary.closed_subject."+p.git_blob,C.modules.some(x=>x.source.git_blob===p.git_blob));
 eq("current.authority_cache",A.current_provider_authority.cache,I.cache_pin);
 eq("current.authority_adoption",A.current_provider_authority.accepted,I.adoption_pin);
 eq("source_execution",A.source_execution,0);eq("provider_replay",A.provider_replay,0);
 ok("no_unchecked_admission",!/^\s*(?:axiom|sorry|admit)\b/m.test(S));ok("no_native_decide",!S.includes("native_decide"));
 return {schema:"P196_A9_BOUNDARY_DISTINCT_PEER_CHECKS_V1",comparisons:checks.length,failed:checks.filter(x=>!x.ok),checks};
}