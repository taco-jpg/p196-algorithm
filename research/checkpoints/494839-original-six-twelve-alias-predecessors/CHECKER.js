return function(I,H){
 const records=[],ck=(name,a,b)=>records.push({name,ok:H.equal(a,b),...(H.equal(a,b)?{}:{actual:a,expected:b})}),p=H.textPin;
 const imports=s=>(H.maskLean(s).match(/^import\s+\S+$/gm)||[]).map(x=>x.slice(7));
 const audit=s=>(H.maskLean(s).match(/^#print axioms\s+\S+/gm)||[]).map(x=>x.replace(/^#print axioms\s+/,""));
 const S=I.source,D=I.driver,M=I.declarations.module,ds=H.contractDeclarations(S);
 ck("source pin",p(S),I.declarations.source);ck("driver pin",p(D),I.types.driver);
 ck("full source",I.declarations.whole_source_utf8,S);ck("full driver",I.types.full_driver_utf8,D);
 ck("32 declarations",ds.length,32);ck("two public declarations",ds.filter(x=>!x.private).length,2);
 ck("no unresolved proof token",/\b(sorry|admit|axiom|native_decide)\b|run_tac|\bunsafe\b/.test(H.maskLean(S)),false);
 for(const x of I.declarations.declarations){const d=ds.find(y=>y.name===x.name);
  ck("declaration "+x.name,!!d,true);if(!d)continue;
  ck("body "+x.name,x.full_declaration,d.full_declaration);ck("header "+x.name,x.full_header,d.full_header);
  ck("source "+x.name,x.source,p(S));ck("span "+x.name,S.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);
  ck("start byte "+x.name,p(S.slice(0,x.source_start_utf16)).bytes,x.source_start_byte);ck("end byte "+x.name,p(S.slice(0,x.source_end_utf16)).bytes,x.source_end_byte);
  ck("header hash "+x.name,p(x.full_header),x.header_identity);ck("body hash "+x.name,p(x.full_declaration),x.declaration_identity);
 }
 ck("source ordered audits",audit(S),I.types.ordered_axiom_audits);ck("driver ordered audits",audit(D),audit(S));
 for(const t of I.types.types){const d=ds.find(x=>x.name===t.name),ty=H.typeFromHeader(d.full_header),ex="example : "+ty+" :=\n  @"+M+"."+d.name;
  ck("type source "+t.name,t.source,p(S));ck("source type "+t.name,t.complete_source_type,d.full_header);
  ck("imported type "+t.name,t.complete_imported_type,ty);ck("whole example "+t.name,t.complete_imported_example,ex);
  ck("driver type span "+t.name,D.slice(t.driver_start_utf16,t.driver_end_utf16),ex);
  ck("type hash "+t.name,p(ty),t.type_identity);ck("example hash "+t.name,p(ex),t.example_identity);
 }
 const C=I.closure,by=new Map(C.nodes.map(x=>[x.module,x]));
 ck("closure root",C.root,M);ck("32 closure nodes",by.size,32);ck("30 qualified",C.nodes.filter(x=>x.status==="QUALIFIED_CURRENT163").length,30);
 ck("one pending parent",C.nodes.filter(x=>x.status==="PENDING_REVIEWED_SOURCE_ONLY_PARENT").length,1);
 for(const n of C.nodes){
  ck("whole import source "+n.module,p(n.full_source_utf8),n.source);ck("imports "+n.module,imports(n.full_source_utf8),n.imports);
  if(n.status==="QUALIFIED_CURRENT163"){const r=I.providers.providers.find(x=>x.module===n.module);
   ck("qualified supplier "+n.module,!!r,true);if(!r)continue;
   ck("qualified source "+n.module,n.source,r.source);ck("qualified object "+n.module,n.object,r.object);
   ck("qualified complete scope "+n.module,n.qualification.complete_original_scope,r);
   ck("provider-index binding "+n.module,I.providers.providers[n.qualification.path[1]].module,n.module);
   ck("qualification authority "+n.module,n.qualification.authority,C.current_authority.providers);
  }
 }
 const parent=C.nodes.find(n=>n.status==="PENDING_REVIEWED_SOURCE_ONLY_PARENT");
 ck("pending parent source",parent.source,I.parent_API.subject.source);ck("pending parent API",parent.API,I.parent_peer.subject.API);
 ck("parent peer source",I.parent_peer.subject.source,parent.source);ck("parent exact closed status",I.parent_peer.status,"COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
 ck("parent findings",I.parent_peer.findings,[]);ck("pending object",parent.object,null);
 ck("parent closure exact bytes",p(I.parent_closure_raw),parent.qualification.closure);
 ck("one exact import",imports(S),[parent.module]);ck("own null object",by.get(M).object,null);
 const derived=C.nodes.flatMap(n=>n.imports.filter(m=>m.startsWith("P196.")).map(m=>n.module+" -> "+m)).sort();
 ck("complete import edge derivation",C.edges.map(e=>e.from+" -> "+e.to).sort(),derived);
 ck("topological coverage",C.topological_order.slice().sort(),C.nodes.map(n=>n.module).sort());
 ck("topological order",C.edges.every(e=>by.has(e.to)&&C.topological_order.indexOf(e.to)<C.topological_order.indexOf(e.from)),true);
 ck("qualification counts",I.qualification.counts,C.counts);
 for(const n of C.nodes.slice(0,-1)){const q=I.qualification.suppliers.find(x=>x.module===n.module);
  ck("qualification source "+n.module,q.source,n.source);ck("qualification object "+n.module,q.object,n.object);ck("qualification scope "+n.module,q.qualification,n.qualification);
 }
 const W=new Map(I.contracts.whole_sources.map(w=>[w.module,w]));
 ck("26 project contracts",I.contracts.contracts.length,26);ck("nine whole project suppliers",W.size,9);
 for(const w of W.values()){ck("whole supplier "+w.module,p(w.full_source_utf8),w.source);ck("supplier closure "+w.module,w.source,by.get(w.module).source);}
 function contract(c,w,prefix){const id=prefix+(c.qualified_name||c.name);
  ck(id+" whole span",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  ck(id+" source",w.source,c.source);ck(id+" header at start",c.full_declaration.startsWith(c.full_header),true);
  ck(id+" header identity",p(c.full_header),c.header_identity);ck(id+" declaration identity",p(c.full_declaration),c.declaration_identity);
  ck(id+" start byte",p(w.full_source_utf8.slice(0,c.source_start_utf16)).bytes,c.source_start_byte);ck(id+" end byte",p(w.full_source_utf8.slice(0,c.source_end_utf16)).bytes,c.source_end_byte);
 }
 for(const c of I.contracts.contracts)contract(c,W.get(c.module),"project ");
 const SW=new Map(I.SDK.whole_sources.map(w=>[w.source.git_blob,w]));
 ck("35 SDK contracts",I.SDK.contracts.length,35);ck("12 whole SDK sources",SW.size,12);
 for(const w of SW.values())ck("whole SDK "+w.module,p(w.full_source_utf8),w.source);
 for(const c of I.SDK.contracts){const w=SW.get(c.source.git_blob);contract(c,w,"SDK ");ck("SDK release "+(c.qualified_name||c.name),(c.official_url||w.official_url).includes("/v4.19.0/"),true);}
 ck("15 literal adapters",I.reuse.adapters.length,15);
 for(const r of I.reuse.adapters){const d=ds.find(x=>x.name===r.name),w=I.reuse.whole_donors.find(x=>x.module===r.donor.module);
  ck("adapter full target "+r.name,d.full_declaration,r.donor.full_declaration);
  ck("adapter target source "+r.name,r.target.source,p(S));
  ck("adapter target span "+r.name,S.slice(r.target.source_start_utf16,r.target.source_end_utf16),r.donor.full_declaration);
  ck("adapter donor source "+r.name,p(w.full_source_utf8),r.donor.source);
  ck("adapter donor span "+r.name,w.full_source_utf8.slice(r.donor.source_start_utf16,r.donor.source_end_utf16),r.donor.full_declaration);
 }
 ck("whole source addition",I.addition.after.source.full_utf8,S);ck("whole driver addition",I.addition.after.driver.full_utf8,D);
 ck("new source addition",I.addition.before.source,null);ck("new driver addition",I.addition.before.driver,null);
 ck("first wrap explicit",S.includes("(a+1 = g ∨ (a+1 = p ∧ g = 0))"),true);
 ck("second wrap explicit",S.includes("(b+1 = a ∨ (b+1 = p ∧ a = 0))"),true);
 ck("both predecessor witnesses constructed",S.includes("cyclic_predecessor p hp f hreturn g hg")&&S.includes("cyclic_predecessor p hp f hreturn a ha"),true);
 ck("positive period only",I.types.types[1].complete_source_type.includes("(hp : 0 < p)")&&!I.types.types[1].complete_source_type.includes("3 ≤ p"),true);
 return {schema:"P196_SIX_TWELVE_ALIAS_PREDECESSORS_STATIC_CHECKS_V1",status:records.every(r=>r.ok)?"PASS":"FINDINGS",comparisons:records.length,findings:records.filter(r=>!r.ok),records,scope:"Complete static source/type/contracts/reuse/closure comparison; no Lean/native execution or scalar grid."};
};