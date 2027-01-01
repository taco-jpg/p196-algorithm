
return function(I,H){
 const r=[],ck=(name,a,b)=>{const ok=H.equal(a,b);r.push({name,ok,...(ok?{}:{actual:a,expected:b})});},p=H.textPin;
 const S=I.source,D=I.driver,A=I.API,C=I.closure,decl=H.contractDeclarations(S),old=H.contractDeclarations(I.oldSource);
 ck("own source",p(S),A.subject.source);ck("own driver",p(D),A.subject.driver);
 ck("whole source",I.declarations.whole_source_utf8,S);ck("whole driver",I.types.full_driver_utf8,D);
 ck("driver immutable",D,I.oldDriver);ck("declaration count",decl.length,old.length);
 ck("public declarations count",decl.filter(x=>!x.private).length,I.oldAPI.counts.public_declarations);
 ck("no unresolved proof token",/\b(sorry|admit|axiom|native_decide)\b|run_tac|\bunsafe\b/.test(H.maskLean(S)),false);
 ck("all headers literal",decl.map(x=>x.full_header),old.map(x=>x.full_header));
 ck("only changed declaration",decl.filter((x,i)=>x.full_declaration!==old[i].full_declaration).map(x=>x.name),["scalar_loop_state"]);
 ck("source bytes delta",p(S).bytes-p(I.oldSource).bytes,20);
 for(const x of I.declarations.declarations){
  const d=decl.find(y=>y.name===x.name);ck("declaration "+x.name,!!d,true);if(!d)continue;
  ck("header "+x.name,x.full_header,d.full_header);ck("body "+x.name,x.full_declaration,d.full_declaration);
  ck("owner "+x.name,x.source,p(S));ck("extent "+x.name,S.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);
  ck("byte start "+x.name,x.source_start_byte,p(S.slice(0,x.source_start_utf16)).bytes);ck("byte end "+x.name,x.source_end_byte,p(S.slice(0,x.source_end_utf16)).bytes);
  ck("header hash "+x.name,x.header_identity,p(x.full_header));ck("declaration hash "+x.name,x.declaration_identity,p(x.full_declaration));
 }
 for(const t of I.types.types){
  const d=decl.find(x=>x.name===t.name);ck("public header "+t.name,t.complete_source_type,d.full_header);
  ck("public owner "+t.name,t.source,p(S));ck("public whole span "+t.name,[t.source_start_utf16,t.source_end_utf16],[d.source_start_utf16,d.source_end_utf16]);
  ck("imported example "+t.name,D.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  ck("type identity "+t.name,p(t.complete_imported_type),t.type_identity);ck("example identity "+t.name,p(t.complete_imported_example),t.example_identity);
  const ot=I.oldAPI.public_types.find(x=>x.name===t.name);
  ck("type literal "+t.name,t.complete_imported_type,ot.complete_imported_type);ck("example literal "+t.name,t.complete_imported_example,ot.complete_imported_example);
 }
 const audits=x=>(H.maskLean(x).match(/^#print axioms\s+\S+/gm)||[]).map(s=>s.replace(/^#print axioms\s+/,""));
 ck("source audits",audits(S),A.ordered_axiom_audits);ck("driver audits",audits(D),A.ordered_axiom_audits);ck("type audits",I.types.ordered_axiom_audits,A.ordered_axiom_audits);
 for(const [kind,P]of [["project",I.contracts],["SDK",I.SDK]]){
  const W=new Map(P.whole_sources.map(x=>[x.module,x]));
  for(const w of W.values())ck(kind+" whole source "+w.module,p(w.full_source_utf8),w.source);
  for(const x of P.contracts){const w=W.get(x.module);ck(kind+" owner "+x.qualified_name,x.source,w.source);ck(kind+" text "+x.qualified_name,w.full_source_utf8.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);ck(kind+" header hash "+x.qualified_name,p(x.full_header),x.header_identity);ck(kind+" body hash "+x.qualified_name,p(x.full_declaration),x.declaration_identity);ck(kind+" start byte "+x.qualified_name,p(w.full_source_utf8.slice(0,x.source_start_utf16)).bytes,x.source_start_byte);ck(kind+" end byte "+x.qualified_name,p(w.full_source_utf8.slice(0,x.source_end_utf16)).bytes,x.source_end_byte);}
 }
 const ite=I.SDK.contracts.find(x=>x.name==="ite_true");ck("official ite_true present",!!ite,true);ck("ite_true exact body",ite.full_declaration,"@[simp] theorem ite_true (a b : α) : (if True then a else b) = a := rfl");
 ck("all prior SDK contracts literal",I.SDK.contracts,I.oldSDK.contracts);
 const N=new Map(C.nodes.map(x=>[x.module,x])),Q=new Map(I.providers.providers.map((x,i)=>[x.module,{x,i}]));
 const imports=x=>(H.maskLean(x).match(/^import\s+\S+$/gm)||[]).map(y=>y.slice(7));
 const E=[],SE=[];let qualified=0,pending=0;
 for(const n of N.values()){
  ck("closure source "+n.module,p(n.full_source_utf8),n.source);ck("closure imports "+n.module,imports(n.full_source_utf8),n.imports);
  for(const to of n.imports)(N.has(to)?E:SE).push({from:n.module,to});
  if(n.module===A.subject.module){ck("own no object",n.object,null);ck("own source tuple",n.source,p(S));}
  else if(n.object){qualified++;const q=Q.get(n.module);ck("admitted source "+n.module,n.source,q.x.source);ck("admitted object "+n.module,n.object,q.x.object);ck("admitted path "+n.module,n.qualification.path,["providers",q.i]);ck("admitted full scope "+n.module,n.qualification.complete_original_scope,q.x);}
  else {pending++;ck("fresh pending parent module",n.module,I.parent?.module);ck("fresh pending parent source",n.source,I.parent?.source);ck("fresh pending parent API",n.API,I.parent?.API);ck("fresh pending parent object",n.object,null);}
 }
 const sort=xs=>xs.map(e=>e.from+" -> "+e.to).sort();
 ck("project graph",sort(C.edges),sort(E));ck("standard graph",sort(C.standard_edges),sort(SE));
 ck("qualified provider count",qualified,30);ck("pending import count",pending,I.parent?1:0);ck("closure count",N.size,I.parent?32:31);
 const O=C.topological_order.map(x=>typeof x==="string"?x:x.module);for(const e of E)ck("dependency before "+e.from+" -> "+e.to,O.indexOf(e.to)<O.indexOf(e.from),true);
 for(const x of I.qualification.suppliers){const n=N.get(x.module);ck("qualification source "+x.module,x.source,n.source);ck("qualification object "+x.module,x.object,n.object);ck("qualification full scope "+x.module,x.qualification,n.qualification);}
 const V=I.inverse;ck("inverse old source",p(V.before.full_source_utf8),V.before.source);ck("inverse new source",p(V.after.full_source_utf8),p(S));ck("inverse driver",V.driver.pin,p(D));ck("two regions",V.regions.length,2);
 let f=V.before.full_source_utf8;for(const x of V.regions){ck("inverse before region "+x.before_offset,f.slice(x.before_offset,x.before_offset+x.before_text.length),x.before_text);f=f.slice(0,x.before_offset)+x.after_text+f.slice(x.before_offset+x.before_text.length);}ck("whole forward source",f,S);
 let b=S;for(const x of [...V.regions].reverse()){ck("inverse after region "+x.before_offset,b.slice(x.before_offset,x.before_offset+x.after_text.length),x.after_text);b=b.slice(0,x.before_offset)+x.before_text+b.slice(x.before_offset+x.after_text.length);}ck("whole reverse source",b,I.oldSource);
 ck("exact measured stdout",V.measured_evidence.full_stdout_utf8,I.stdout);ck("stdout hash",p(I.stdout),V.measured_evidence.stdout);
 const W=new Map(I.reuse.whole_donors.map(x=>[x.module,x]));for(const w of W.values())ck("whole reuse owner "+w.module,p(w.full_source_utf8),w.source);
 for(const x of I.reuse.adapters){const d=decl.find(y=>y.name===x.name),w=W.get(x.donor.module);ck("reuse donor owner "+x.name,x.donor.source,w.source);ck("reuse donor extent "+x.name,w.full_source_utf8.slice(x.donor.source_start_utf16,x.donor.source_end_utf16),x.donor.full_declaration);ck("literal reuse "+x.name,d.full_declaration,x.donor.full_declaration);ck("reuse target span "+x.name,S.slice(x.target.source_start_utf16,x.target.source_end_utf16),d.full_declaration);ck("reuse target owner "+x.name,x.target.source,p(S));}
 ck("API own declarations",A.own_declarations,I.declarations.declarations);ck("API full types",A.public_types,I.types.types);ck("API defining contracts",A.direct_defining_contracts,I.contracts.contracts);
 ck("fresh source native pending",A.status,"SOURCE_ONLY_UNCOMPILED_DISTINCT_PEER_PENDING");ck("own native invocations",A.native_invocations,0);
 return {schema:"P196_NATIVE27_SCALAR_TWO_SITE_REPAIR_CHECKS_V1",status:r.every(x=>x.ok)?"PASS":"FAIL",comparisons:r.length,findings:r.filter(x=>!x.ok),records:r,scope:"Pure source/type/contract/closure/inverse verification. No Lean invocation and no new native qualification."};
};