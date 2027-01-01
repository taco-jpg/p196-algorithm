const authorCheck=(function(){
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
})();

function rootReviewAliasPredecessors(I,A,refs,actual164,H){
 const r=authorCheck(I,H),base=r.comparisons,eq=(name,a,b)=>r.records.push({name:"ROOT "+name,ok:H.equal(a,b)});
 eq("API source pin",A.subject.source,H.textPin(I.source));eq("API driver pin",A.subject.driver,H.textPin(I.driver));
 eq("API whole source",A.subject.full_source_utf8,I.source);eq("API whole driver",A.subject.full_driver_utf8,I.driver);
 for(const [a,k]of [["complete_declarations","declarations"],["full_type_packet","types"],["dependency_closure","closure"]])eq("API "+k,A[a].document,refs[k]);
 eq("API qualification",A.current_qualification,refs.qualification);
 eq("API declarations",A.own_declarations,I.declarations.declarations);
 eq("API public types",A.public_types,I.types.types);eq("API audits",A.ordered_axiom_audits,I.types.ordered_axiom_audits);
 eq("API defining contracts",A.used_defining_contracts,{document:refs.contracts,path:["contracts"]});eq("API SDK",A.standard_library_contracts,{document:refs.SDK,path:["contracts"]});
 eq("actual164 retains whole163",actual164.providers.slice(0,163),I.providers.providers);
 eq("parent peer status",I.parent_peer.status,"COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");eq("parent findings",I.parent_peer.findings,[]);
 eq("one pending parent",A.parents.length,1);const p=A.parents[0];
 eq("pending import",p.module,"P196.OriginalMotifSixTwelveAliasSeam");eq("pending source",p.source.git_blob,"ec32c0075cc2da812b81087db9402b06e21011af");eq("no pending object",p.object,null);eq("parent API",p.API,refs.parent_API);eq("parent peer",p.source_peer,refs.parent_peer);
 eq("full public names",I.types.types.map(t=>t.name),["growing_scalar_prefix_suffix_range","returned_six_twelve_alias_two_flat_predecessors"]);
 const ds=H.contractDeclarations(I.source),pub=ds.filter(x=>!x.private);
 for(let i=0;i<pub.length;i++){eq("complete source header "+i,pub[i].full_header,I.types.types[i].complete_source_type);eq("complete type "+i,H.typeFromHeader(pub[i].full_header),I.types.types[i].complete_imported_type);eq("proof interface "+i,A.proof_interfaces[i].complete_type,I.types.types[i].complete_imported_type);}
 for(const n of I.closure.nodes.slice(0,30)){const q=actual164.providers.find(x=>x.module===n.module);eq("qualified source "+n.module,n.source,q.source);eq("qualified object "+n.module,n.object,q.object);}
 const body=n=>ds.find(d=>d.name===n).full_declaration;
 eq("true charge",body("growth_charge_predecessor").includes("s.delay.toNat + s.low = d + s.high"),true);
 eq("flat preimages",body("two_flats_before_six_alias").includes("r1 = 17")&&body("two_flats_before_six_alias").includes("r0 = 8")&&body("two_flats_before_twelve_alias").includes("r1 = 1")&&body("two_flats_before_twelve_alias").includes("r0 = 10"),true);
 eq("wrap full return",body("cyclic_predecessor").includes("exact hreturn"),true);
 eq("schedule uses original edges",body("returned_six_twelve_alias_two_flat_predecessors").includes("(e a ha).start_valid (e b hb).start_valid"),true);
 eq("no extra period bound",/3\s*≤\s*p/.test(pub[1].full_header),false);eq("native zero",A.native_invocations,0);eq("grid zero",A.grid_evaluations,0);
 r.schema="P196_SIX_TWELVE_ALIAS_PREDECESSORS_ROOT_CHECKS_V1";r.comparisons=r.records.length;r.independent_root_checks=r.comparisons-base;r.findings=r.records.filter(x=>!x.ok);r.status=r.findings.length?"FINDINGS":"CLOSED_STATIC_REVIEW";return r;
}