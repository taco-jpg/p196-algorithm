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
function checkRestartPeer(I,H){
 const checks=[]; const ok=(n,v)=>checks.push({name:n,ok:!!v}); const eq=(n,a,b)=>ok(n,H.equal(a,b));
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const norm=s=>s.replace(/\s+/g," ").trim(); const A=I.api,S=I.source,D=I.driver,C=I.closure,U=I.authority;
 const own=A.subjects[0], parsed=declarations(S,own.module,pin(own.source),H);
 eq("subject.source",H.textPin(S),pin(own.source));eq("subject.full_text",S,own.source_text);
 eq("driver.source",H.textPin(D),pin(A.public_type_drivers[0].source));eq("driver.full_text",D,A.public_type_drivers[0].source_text);
 eq("own.count",parsed.length,10);eq("own.catalogue_count",A.own_declarations.length,10);
 eq("own.imports",S.match(/^import (.+)$/gm).map(x=>x.slice(7)),own.imports);
 const examples=[...D.matchAll(/example\s*:\s*([\s\S]*?)\n\s*:=\s*@([A-Za-z0-9_.]+)/g)];
 eq("driver.example_count",examples.length,10);ok("driver.noncomputable",D.includes("noncomputable section"));
 for(let i=0;i<parsed.length;i++){
  const p=parsed[i],a=A.own_declarations[i],n=p.name;
  eq(n+".name",p.name,a.name);eq(n+".source",H.textPin(S),pin(a.source));
  eq(n+".header",norm(p.full_header),norm(a.header));
  const full="∀ "+p.binders.replace(/\{([^{}]*)\}/g,"($1)")+",\n  "+p.return_type;
  eq(n+".complete_type",norm(full),norm(a.full_type));
  eq(n+".extent",S.slice(a.source_start_utf16,a.source_end_utf16),a.complete_declaration);
  eq(n+".complete_body",p.full_declaration.trimEnd(),a.complete_declaration.trimEnd());
  eq(n+".header_hash",H.textPin(a.header),a.header_identity);
  eq(n+".body_hash",H.textPin(a.complete_declaration),a.declaration_identity);
  eq(n+".driver_target",examples[i]?.[2],a.qualified_name);eq(n+".driver_full_type",norm(examples[i]?.[1]||""),norm(full));
 }
 const audits=S.match(/^#print axioms .+$/gm).map(x=>own.module+"."+x.slice(14));
 const daudits=D.match(/^#print axioms .+$/gm).map(x=>x.slice(14));
 eq("audits.count",audits.length,8);eq("audits.source_to_driver",audits,daudits);
 eq("audits.api_qualified",A.ordered_audits,audits);
 eq("inverse.before_empty",I.inverse.before_text,"");eq("inverse.after_full",I.inverse.after_text,S);
 eq("inverse.before_pin",H.textPin(""),pin(I.inverse.before));eq("inverse.after_pin",H.textPin(S),pin(I.inverse.after));
 eq("inverse.one_addition",I.inverse.operations.length,1);
 eq("inverse.operation_before",I.inverse.operations[0].before,"");eq("inverse.operation_after",I.inverse.operations[0].after,S);
 eq("whole_modules",C.modules.length,37);eq("whole_module_names_unique",new Set(C.modules.map(x=>x.module)).size,37);
 const edges=[];
 for(const m of C.modules){
  eq(m.module+".full_source_hash",H.textPin(m.source_text),pin(m.source));
  const imports=[...m.source_text.matchAll(/^import\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)).filter(x=>x.startsWith("P196."));
  eq(m.module+".imports_literal",imports,m.imports.filter(x=>x.startsWith("P196.")));
  for(const provider of imports){ok(m.module+"->"+provider+".present",C.modules.some(x=>x.module===provider));edges.push({consumer:m.module,provider});}
 }
 const sort=e=>e.map(x=>x.consumer+"->"+x.provider).sort();
 eq("graph.exact_edges",sort(edges),sort(A.graph));eq("graph.closure_edges",sort(edges),sort(C.graph));
 eq("graph.edge_count",edges.length,49);
 const used=new Set(); const visit=n=>{if(used.has(n))return;used.add(n);for(const e of edges.filter(x=>x.consumer===n))visit(e.provider);};visit(own.module);eq("graph.exact_root_cone",used.size,37);
 eq("direct.contract_count",A.direct_defining_contracts.length,25);
 for(const d of A.direct_defining_contracts){
  const m=C.modules.find(x=>x.module===d.module),n=d.qualified_name;
  eq(n+".source_binding",pin(d.source),pin(m.source));
  eq(n+".complete_extent",m.source_text.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  ok(n+".header_prefix",d.full_declaration.startsWith(d.full_header));
  eq(n+".header_identity",H.textPin(d.full_header),d.header_identity);
  eq(n+".declaration_identity",H.textPin(d.full_declaration),d.declaration_identity);
 }
 eq("authority.actual_count",U.qualified_providers.length,32);
 for(const p of U.qualified_providers){
  const r=I.cache.restored_rows.find(x=>x.module===p.module);
  eq(p.module+".actual_source",pin(p.source),pin(r.source));eq(p.module+".actual_object",pin(p.object),pin(r.object));
  eq(p.module+".cone_source",pin(p.source),pin(C.modules.find(x=>x.module===p.module).source));
 }
 const result=I.batch.results.find(x=>x.index===0);
 eq("authority.original_rejected_source",pin(U.guard13_selected_dependencies[0].source),pin(result.source));
 eq("authority.original_rejected_status",result.status,"REJECTED");
 for(const p of U.guard13_selected_dependencies.slice(1)){
  const r=I.batch.uninvoked.find(x=>x.module===p.module);
  eq(p.module+".uninvoked_source",pin(p.source),pin(r.source));eq(p.module+".uninvoked_zero",r.compiler_invocations,0);
 }
 ok("no_unchecked_source_admission",!/^\s*(?:axiom|sorry|admit)\b/m.test(S));
 ok("no_native_decide",!S.includes("native_decide"));eq("source_execution",A.source_execution,false);
 return {schema:"P196_SATURATED_CANONICAL_RETURN_DISTINCT_PEER_CHECKS_V1",comparisons:checks.length,failed:checks.filter(x=>!x.ok),checks};
}