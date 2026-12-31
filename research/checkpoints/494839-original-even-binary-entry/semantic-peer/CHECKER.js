function checkEvenEntryPeer(I,H){
 const checks=[],notes=[],add=(name,ok)=>checks.push({name,ok:!!ok}),eq=H.equal,pin=H.textPin;
 const a=I.api,s=I.source,d=I.driver,c=I.closure,norm=x=>x.replace(/\s+/g," ").trim();
 const ident=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 add("source.remote_api",s===a.subject.source_text);add("source.identity",eq(pin(s),ident(a.subject.source)));
 add("driver.remote_api",d===a.imported_type_driver.source_text);add("driver.identity",eq(pin(d),ident(a.imported_type_driver.source)));
 add("public_types.literal_own",eq(a.public_types,a.own_declarations));
 add("source.eight_public",a.own_declarations.length===8&&a.public_types.length===8);
 add("source.no_extra_declarations",eq([...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),a.own_declarations.map(x=>x.name)));
 add("source.no_unchecked_command",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|^#(?:eval|reduce)\b/m.test(s));
 add("driver.child_namespace",d.includes("namespace "+a.subject.module+".ImportedPublicTypes"));
 add("driver.eight_examples",(d.match(/^example :/gm)||[]).length===8);
 add("source.ordered_audits",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>a.subject.module+"."+m[1]),a.ordered_audits));
 add("driver.ordered_audits",eq([...d.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),a.ordered_audits));
 for(const x of a.own_declarations){
  const k="own."+x.name;
  add(k+".slice",s.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
  add(k+".header_prefix",x.full_declaration.startsWith(x.full_header+" := by"));
  add(k+".header_hash",eq(pin(x.full_header),x.header_identity));
  add(k+".declaration_hash",eq(pin(x.full_declaration),x.declaration_identity));
  add(k+".source",eq(ident(x.source),ident(a.subject.source)));
  add(k+".driver_full_type",norm(d).includes(norm("example : "+x.full_type+" := "+x.qualified_name)));
 }
 const modules=new Map(c.modules.map(m=>[m.module,m]));
 const authorities=new Map([...I.cache.restored_rows,...I.adoption.accepted].map(r=>[r.module,r]));
 add("closure.forty_one",modules.size===41&&c.modules.length===41);
 add("closure.same_cache",eq(c.current_cache,a.current_cache));add("closure.same_adoption",eq(c.current_adoption,a.current_adoption));
 let actual=0,pending=0,own=0;const edges=[];
 for(const m of c.modules){
  add("module."+m.module+".hash",eq(pin(m.source_text),ident(m.source)));
  const im=[...m.source_text.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  add("module."+m.module+".imports",eq(im,m.imports));
  for(const i of im){const kind=i.startsWith("P196.")?"project":"sdk";edges.push({from:m.module,to:i,kind});if(kind==="project")add("edge_present."+m.module+"->"+i,modules.has(i));}
  if(m.module===a.subject.module){own++;add("own.closure_literal",m.source_text===s);continue;}
  if(m.module===a.pending_dependency.module){pending++;add("pending.source",eq(ident(m.source),ident(a.pending_dependency.source)));add("pending.no_object",m.object==null);add("pending.current_source_literal",m.source_text===I.even_source);continue;}
  actual++;const r=authorities.get(m.module);
  add("provider."+m.module+".authority_present",!!r);
  add("provider."+m.module+".source",!!r&&eq(ident(r.source),ident(m.source)));
  add("provider."+m.module+".object",!!r&&eq(ident(r.object),ident(m.object)));
 }
 add("closure.actual39_pending1_own1",actual===39&&pending===1&&own===1);
 add("closure.edge_rows",eq(edges,c.edges));
 add("closure.project56_sdk1",edges.filter(e=>e.kind==="project").length===56&&edges.filter(e=>e.kind==="sdk").length===1);
 const reached=new Set(),active=new Set();let cycle=false;
 function walk(n){if(active.has(n)){cycle=true;return;}if(reached.has(n))return;reached.add(n);active.add(n);for(const i of modules.get(n)?.imports||[])if(modules.has(i))walk(i);active.delete(n);}
 walk(a.subject.module);add("closure.no_cycle",!cycle);add("closure.no_orphan",reached.size===modules.size);
 add("contracts.bundle_literal",eq(a.direct_defining_contracts,I.contracts));
 add("contracts.thirty_six",a.direct_defining_contracts.length===36);
 for(const x of a.direct_defining_contracts){
  const m=modules.get(x.module),k="contract."+x.qualified_name;
  add(k+".provider_present",!!m);
  add(k+".source",!!m&&eq(ident(x.source),ident(m.source)));
  add(k+".slice",!!m&&m.source_text.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
  add(k+".declaration_hash",eq(pin(x.full_declaration),x.declaration_identity));
  const exact=eq(pin(x.full_header),x.header_identity),lf=eq(pin(x.full_header+"\n"),x.header_identity);
  add(k+".header_hash",exact||lf);if(!exact&&lf)notes.push({qualified_name:x.qualified_name,qualification:"Historical header hash includes exactly one trailing LF; full header and declaration text are exact."});
  add(k+".header_prefix",x.full_declaration.startsWith(x.full_header));
  if(x.provider_object)add(k+".object",!!m&&eq(ident(x.provider_object),ident(m.object)));
 }
 add("pending.peer_index",a.pending_dependency.peer_index===I.even_peer_index.git_blob);
 add("pending.native_false",a.pending_dependency.native_verified===false);
 add("author_checks.zero",I.author_checks.findings.length===0&&I.author_checks.comparisons===459);
 for(const k of ["source","driver","api","closure","contracts","work","parser","checker","checks"]){
  const p=I.index[k];add("index."+k,!!p&&I.map.entries.some(e=>eq(e.pin,p)));
 }
 return {schema:"P196_EVEN_BINARY_ENTRY_DISTINCT_PEER_CHECKS_V1",comparison_count:checks.length,findings:checks.filter(x=>!x.ok),metadata_qualifications:notes,checks};
}
