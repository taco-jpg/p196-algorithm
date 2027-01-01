function check(I,H,P){
 const checks=[];const eq=(name,a,b)=>checks.push({name,ok:H.equal(a,b)}),ok=(name,x)=>checks.push({name,ok:!!x});
 const A=I.api,O=I.oldAPI,C=I.closure,OC=I.oldClosure,CT=I.contracts,PT=I.parents,pr=I.providers.providers;
 const own=A.subject.module,tr="P196.OriginalMotifEscapeTrace",by=new Map(C.nodes.map(x=>[x.module,x]));
 const path=(o,p)=>p.reduce((x,k)=>x?.[k],o);
 const imports=s=>[...P.maskLean(s).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 for(const k of ["subject","whole_source_utf8","own_declarations","declaration_document","public_types","public_type_order","ordered_audits","source_ordered_audits","public_type_document","complete_public_type_driver","standard_library_reuse","source_packet","whole_addition_inverse","driver_preparation_inverse","reuse","mathematical_contract","counts","execution"])
  eq("own literal "+k,A[k],O[k]);
 eq("own source hash",H.textPin(A.whole_source_utf8),A.subject.source);
 eq("own driver hash",H.textPin(A.complete_public_type_driver),A.subject.driver);
 eq("retained Root source",I.oldPeer.subject.source,A.subject.source);
 eq("retained Root driver",I.oldPeer.subject.driver,A.subject.driver);
 eq("retained Root API",I.oldPeer.subject.API,I.oldAPIPin);
 eq("historical own API",A.historical_API,I.oldAPIPin);
 eq("historical own peer",A.historical_whole_peer,I.oldPeerPin);
 eq("all first156 provider rows literal",pr.slice(0,156),I.oldProviders.providers);
 eq("159 exact providers",pr.length,159);
 eq("1075 exact exclusions",I.context.excluded_source_ids.length,1075);
 eq("context exact sorted union",I.context.excluded_source_ids,[...I.oldContext.excluded_source_ids,...I.context.entered_native21.map(x=>x.source.git_blob)].sort());
 eq("no duplicate exclusions",new Set(I.context.excluded_source_ids).size,1075);
 ok("own still fresh",!I.context.excluded_source_ids.includes(A.subject.source.git_blob));
 const uninvoked=I.context.native21_uninvoked.find(x=>x.source.git_blob===A.subject.source.git_blob);
 eq("own explicit uninvoked",uninvoked.status,"EXPLICIT_UNINVOKED");eq("own not consumed",uninvoked.consumed,false);
 for(const d of [A,C,CT,PT])eq("current authority "+d.schema,d.current_authority,I.authority);
 eq("36 closure modules",C.nodes.length,36);
 eq("module order retained",C.nodes.map(x=>x.module),OC.nodes.map(x=>x.module));
 eq("project edges retained",C.edges,OC.edges);eq("standard edges retained",C.standard_edges,OC.standard_edges);
 eq("topological order retained",C.topological_order,OC.topological_order);
 eq("closure counts retained",C.counts,{project_modules:36,qualified_imported:34,pending_imported:1,own:1});
 for(const n of C.nodes){
  const old=OC.nodes.find(x=>x.module===n.module);
  eq("whole source "+n.module,H.textPin(n.full_source_utf8),n.source);
  eq("imports "+n.module,imports(n.full_source_utf8),n.imports);
  if(n.module!==tr){eq("source literal "+n.module,n.source,old.source);eq("text literal "+n.module,n.full_source_utf8,old.full_source_utf8);}
  if(n.module===own){eq("own object null",n.object,null);eq("own qualification null",n.qualification,null);}
  else if(n.module===tr){
   eq("Trace repaired source",n.source,I.traceAPI.subject.source);
   eq("Trace complete repaired text",n.full_source_utf8,I.traceAPI.subject.full_source_utf8);
   eq("Trace driver",n.qualification.driver,I.traceAPI.subject.driver);
   eq("Trace API",n.qualification.API,I.traceAPIPin);
   eq("Trace peer",n.qualification.peer,I.tracePeerPin);
   eq("Trace peer source",I.tracePeer.subject.source,n.source);
   eq("Trace peer driver",I.tracePeer.subject.driver,n.qualification.driver);
   eq("Trace peer API",I.tracePeer.subject.API,I.traceAPIPin);
   eq("Trace exact peer status",n.status,I.tracePeer.status);eq("Trace peer findings",I.tracePeer.findings,[]);
   eq("Trace object null",n.object,null);
   eq("Trace repair inverse after",I.traceInverse.full_after_utf8,n.full_source_utf8);
   eq("Trace repair inverse before",I.traceInverse.full_before_utf8,old.full_source_utf8);
  }else{
   const q=path(I.providers,n.qualification.path);
   eq("provider module "+n.module,q?.module,n.module);eq("provider source "+n.module,q?.source,n.source);
   eq("provider object "+n.module,q?.object,n.object);
   eq("provider whole scope "+n.module,q,n.qualification.complete_original_scope);
   eq("provider authority "+n.module,n.qualification.authority,I.authority.providers);
   eq("provider exact old scope "+n.module,n.qualification.complete_original_scope,old.qualification.complete_original_scope);
  }
 }
 for(const d of A.own_declarations){
  eq("own declaration extent "+d.name,A.whole_source_utf8.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq("own header digest "+d.name,H.textPin(d.full_header),d.header_identity);
  eq("own declaration digest "+d.name,H.textPin(d.full_declaration),d.declaration_identity);
 }
 for(const t of A.public_types){
  eq("public driver extent "+t.qualified_name,A.complete_public_type_driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_imported_example);
  eq("public type digest "+t.qualified_name,H.textPin(t.full_public_type),t.type_identity);
  eq("public example digest "+t.qualified_name,H.textPin(t.full_imported_example),t.example_identity);
 }
 eq("contract count retained",CT.contracts.length,I.oldContracts.contracts.length);
 for(const c of CT.contracts){
  const old=I.oldContracts.contracts.find(x=>x.module===c.module&&x.name===c.name);
  const n=by.get(c.module);
  for(const k of ["name","module","namespace","qualified_name","kind","visibility","private","full_header","full_declaration","header_identity","declaration_identity"])
   eq("literal public supplier "+c.name+" "+k,c[k],old[k]);
  eq("current contract source "+c.name,c.source,n.source);
  eq("current contract extent "+c.name,n.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq("current contract byte start "+c.name,H.textPin(n.full_source_utf8.slice(0,c.source_start_utf16)).bytes,c.source_start_byte);
  eq("current contract byte end "+c.name,H.textPin(n.full_source_utf8.slice(0,c.source_end_utf16)).bytes,c.source_end_byte);
  eq("current contract qualification "+c.name,c.current_qualification,n.qualification);
 }
 for(const w of CT.whole_suppliers){
  const n=by.get(w.module);eq("whole owner source "+w.module,w.source,n.source);
  eq("whole owner text "+w.module,w.full_source_utf8,n.full_source_utf8);
 }
 eq("API contract embed",A.direct_defining_contracts,CT.contracts);
 eq("pending set",Object.keys(PT.pending_imports),[tr]);
 eq("parent pending tuple",PT.pending_imports[tr],by.get(tr).qualification);
 eq("34 admitted parent rows",PT.admitted_imports.length,34);
 for(const p of PT.admitted_imports){const n=by.get(p.module);eq("parent whole scope "+p.module,p.qualification,n.qualification);eq("parent source "+p.module,p.source,n.source);eq("parent object "+p.module,p.object,n.object);}
 for(const p of A.current_parent_bindings){
  const n=by.get(p.module);eq("API parent source "+p.module,p.source,n.source);
  if(p.module===tr){eq("API parent current API",p.API,I.traceAPIPin);eq("API parent current peer",p.peer,I.tracePeerPin);}
  else eq("API admitted parent scope "+p.module,p.current_qualification,n.qualification);
 }
 eq("historical native20 snapshot retained",A.historical_native20_supplier_update,O.native20_supplier_update);
 eq("native21 own source literal",A.native21_supplier_update.own_source_changed,false);eq("native21 own driver literal",A.native21_supplier_update.own_driver_changed,false);
 eq("no source/compiler execution",A.execution,O.execution);
 return {schema:"P196_ACTUAL_ENTRY_NATIVE21_METADATA_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok)};
}
function rootReview(I,H,P,W){
 const r=check(I,H,P),eq=(name,a,b)=>r.checks.push({name:"ROOT "+name,ok:H.equal(a,b)});
 for(const[k,w]of Object.entries(W.docs))eq("whole "+k,H.textPin(w.raw),w.pin);
 eq("actual authority",I.authority,W.authority);
 eq("own actual uninvoked",I.api.native21_supplier_update.own_original_status,W.uninvoked);
 eq("trace inverse",I.api.native21_supplier_update.source_inverse,W.inverse);
 eq("saved rejection diagnostic",I.api.native21_supplier_update.measured_predecessor.stdout,W.diagnostic);
 eq("unchanged source",I.api.subject.source,W.uninvoked.source);
 eq("two full types",I.api.public_types.length,2);eq("two audits",I.api.ordered_audits.length,2);
 eq("all exact proof declarations",I.api.own_declarations.map(x=>x.full_declaration),I.oldAPI.own_declarations.map(x=>x.full_declaration));
 eq("repaired parent findings",I.tracePeer.findings,[]);
 r.schema="P196_ACTUAL_ENTRY159_ROOT_METADATA_CHECKS_V1";r.comparisons=r.checks.length;r.findings=r.checks.filter(x=>!x.ok);return r;
}