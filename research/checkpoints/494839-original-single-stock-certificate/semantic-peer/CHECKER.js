function checkSingleStockPeer(I,H) {
  const checks=[];
  const add=(label,ok,detail)=>checks.push({label,pass:!!ok,...(ok||detail===undefined?{}:{detail})});
  const eq=(label,a,b)=>add(label,H.equal(a,b),{expected:b,actual:a});
  const pin=(label,s,p)=>eq(label,H.textPin(s),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const norm=s=>s.replace(/\s+/g," ").trim();
  const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  function topToken(s,t) {
    const st=[];let quote=false,esc=false;
    for(let i=0;i<s.length;i++){
      const x=s[i];
      if(quote){if(esc)esc=false;else if(x==="\\")esc=true;else if(x==='"')quote=false;continue;}
      if(x==='"'){quote=true;continue;}
      if(st.length===0&&s.startsWith(t,i))return i;
      if("([{".includes(x))st.push(x);
      else if(")]}".includes(x))st.pop();
    }
    return -1;
  }
  const head=s=>{const eqn=/\n\s+\|/.exec(s);const ks=[topToken(s,":="),eqn?eqn.index:-1].filter(k=>k>=0);const k=ks.length?Math.min(...ks):-1;return(k<0?s:s.slice(0,k)).trimEnd();};
  function functionType(h,name) {
    const rest=h.replace(new RegExp("^theorem\\s+"+name+"\\b"),"").trim();
    const k=topToken(rest,":");if(k<0)return null;
    const binders=rest.slice(0,k).trim(),result=rest.slice(k+1).trim();
    return binders?"∀ "+binders+", "+result:result;
  }
  const A=I.api,S=I.source,D=I.driver,C=I.contracts,St=I.standard,G=I.closure;
  const expectedNames=["stock_lengths_length_le_rank","marked_rank","short_getD_zero_eq_sum","short_getD_eq_zero","short_sum_dominance","supplied_single_stock_period_dominates","supplied_single_stock_period_nonnegative","supplied_single_stock_nondepleting_tail","supplied_nondepleting_period_growth","supplied_single_stock_period_growth","decimal196_of_single_stock_period_certificate"];
  pin("whole/source",S,A.subject.source);pin("whole/driver",D,A.subject.driver);
  eq("whole/API source text",A.whole_source_utf8,S);
  eq("whole/API driver text",A.complete_public_type_driver.full_driver_utf8,D);
  eq("whole/type-document source",I.types.source,A.subject.source);
  eq("whole/type-document driver",I.types.driver,A.subject.driver);
  eq("whole/type-document text",I.types.full_driver_utf8,D);
  eq("whole/declaration-document source",I.declarations.source,A.subject.source);
  eq("whole/API own declarations",A.own_declarations,I.declarations.declarations);
  eq("whole/API type rows",A.public_types,I.types.types);
  eq("whole/API contracts",A.direct_defining_contracts.contracts,C.contracts);
  eq("whole/API Std contracts",A.standard_library_reuse.contracts,St.contracts);
  eq("whole/API supplier identities",A.whole_supplier_sources.map(s=>({module:s.module,source:s.source})),C.whole_suppliers.map(s=>({module:s.module,source:s.source})));
  for(const [i,s] of A.whole_supplier_sources.entries()){eq("whole/API supplier locator/"+i,s.document,A.direct_defining_contracts.reference);eq("whole/API supplier path/"+i,s.path,["whole_suppliers",i]);eq("whole/API supplier text field/"+i,s.complete_source_field,"complete_source_utf8");}
  eq("whole/source declaration order",[...S.matchAll(/^(?:private )?theorem\s+(\S+)/gm)].map(m=>m[1]),expectedNames);
  eq("whole/driver imports",imports(D),[A.subject.module]);
  eq("whole/public declaration count",A.public_types.length,6);
  eq("whole/private declaration count",A.own_declarations.filter(d=>d.private).length,5);
  add("whole/no placeholder proofs",!/\b(sorry|admit|sorryAx)\b|^axiom\s/m.test(S));
  add("whole/no native directive",!/#eval|native_decide|run_tac|unsafe\s+def/.test(S+D));
  const sourceAudits=[...S.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:A.subject.namespace+"."+m[1]);
  const driverAudits=[...D.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
  eq("audits/source",sourceAudits,A.ordered_audits);eq("audits/driver",driverAudits,A.ordered_audits);
  eq("audits/types",I.types.ordered_audits,A.ordered_audits);
  eq("public/order",A.public_types.map(t=>t.qualified_name),A.public_type_order);
  for(const d of A.own_declarations){
    const label="own/"+d.name;
    eq(label+"/slice",S.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
    pin(label+"/declaration identity",d.full_declaration,d.declaration_identity);
    eq(label+"/complete header",head(d.full_declaration),d.full_header);
    pin(label+"/header identity",d.full_header,d.header_identity);
    eq(label+"/source",d.source,A.subject.source);
    eq(label+"/namespace",d.qualified_name,A.subject.namespace+"."+d.name);
  }
  for(const t of A.public_types){
    const d=A.own_declarations.find(x=>x.name===t.name),label="type/"+t.name;
    add(label+"/has own declaration",!!d);
    if(!d)continue;
    eq(label+"/header",t.complete_header,d.full_header);
    eq(label+"/source extent",[t.source_start_utf16,t.source_end_utf16],[d.source_start_utf16,d.source_end_utf16]);
    eq(label+"/source identity",t.source,A.subject.source);eq(label+"/header identity binding",t.header_identity,d.header_identity);
    eq(label+"/driver identity",t.driver,A.subject.driver);
    eq(label+"/example slice",D.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_example);
    eq(label+"/example duplicate",t.full_imported_example,t.full_example);
    pin(label+"/example identity",t.full_example,t.example_identity);
    eq(label+"/full type duplicate",t.full_type,t.complete_type);
    eq(label+"/complete binder type",norm(t.complete_type),norm(d.full_header.replace(new RegExp("^theorem\\s+"+t.name+"\\b"),"")));
    const eh=head(t.full_example),expected=functionType(d.full_header,t.name);
    const universal=/^example\s*:/.test(eh);
    if(universal)eq(label+"/quantified function type",norm(eh.replace(/^example\s*:/,"")),norm(expected));
    else eq(label+"/local binder header",norm(eh.replace(/^example\b/,"")),norm(t.complete_type));
    const rhs=t.full_example.slice(topToken(t.full_example,":=")+2).trim();
    add(label+"/explicit-parameter application",universal?rhs===t.qualified_name:rhs!==t.qualified_name,
      {rhs,required:"Full quantified expected type or explicit arguments on RHS"});
    add(label+"/no infinite actuality premise",!/\b(ActualProfile|GreatestActual|hLow)\b/.test(t.complete_header));
  }
  const providerMap=new Map(I.actual77.providers.map(p=>[p.module,p]));
  const pendingMap=new Map(I.parents.map(p=>[p.api.subject.module,p]));
  const supplierMap=new Map(C.whole_suppliers.map(s=>[s.module,s]));
  for(const s of C.whole_suppliers){
    const label="supplier/"+s.module;
    pin(label+"/whole identity",s.complete_source_utf8,s.source);
    const p=providerMap.get(s.module),pending=pendingMap.get(s.module);
    add(label+"/qualified or closed pending owner",!!p||!!pending);
    eq(label+"/current source",s.source,p?p.source:pending?.api.subject.source);
    const node=G.modules.find(m=>m.module===s.module);
    eq(label+"/closure source",node?.source,s.source);
    eq(label+"/imports",node?.imports,imports(s.complete_source_utf8));
  }
  for(const c of C.contracts){
    const s=supplierMap.get(c.module),label="contract/"+c.qualified_name;
    add(label+"/whole supplier",!!s);if(!s)continue;
    eq(label+"/source",c.source,s.source);
    eq(label+"/full declaration slice",s.complete_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
    pin(label+"/declaration identity",c.full_declaration,c.declaration_identity);
    eq(label+"/header",head(c.full_declaration),c.full_header);
    pin(label+"/header identity",c.full_header,c.header_identity);
    eq(label+"/qualified name",c.qualified_name,c.namespace+"."+c.name);
  }
  for(const s of St.whole_sources){
    pin("Std/whole/"+s.url,s.complete_source_utf8,s.source);
    add("Std/official release/"+s.url,s.url.startsWith("https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/"));
  }
  for(const c of St.contracts){
    const s=St.whole_sources.find(s=>s.source.git_blob===c.source.git_blob),label="Std/"+c.qualified_name;
    add(label+"/whole source",!!s);if(!s)continue;
    eq(label+"/full declaration slice",s.complete_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
    pin(label+"/declaration identity",c.full_declaration,c.declaration_identity);
    eq(label+"/balanced complete header",head(c.full_declaration),c.full_header);
    pin(label+"/header identity",c.full_header,c.header_identity);
    eq(label+"/release",c.release,"Lean v4.19.0");
  }
  for(const p of I.parents){
    const sub=p.api.subject,label="parent/"+sub.module,b=A.current_parent_bindings.find(x=>x.module===sub.module);
    eq(label+"/source binding",b?.source,sub.source);eq(label+"/driver binding",b?.driver,sub.driver);
    pin(label+"/source bytes",p.api.whole_source_utf8,sub.source);
    pin(label+"/API bytes",p.apiRaw,b.API);pin(label+"/peer bytes",p.peerRaw,b.peer);
    eq(label+"/peer source",p.peer.subject.source,sub.source);
    eq(label+"/peer driver",p.peer.subject.driver,sub.driver);
    eq(label+"/peer API",p.peer.subject.API,b.API);
    eq(label+"/closed source-only status",p.peer.status,"COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
  }
  const currentNodes=new Map();
  for(const p of I.actual77.providers)currentNodes.set(p.module,{source:p.source,object:p.object,imports:p.imports,provider:p});
  for(const p of I.parents)currentNodes.set(p.api.subject.module,{source:p.api.subject.source,imports:imports(p.api.whole_source_utf8),pending:p});
  currentNodes.set(A.subject.module,{source:A.subject.source,imports:imports(S),own:true});
  const seen=new Set(),visiting=new Set(),derivedEdges=[];
  function visit(n){if(seen.has(n))return;add("graph/acyclic/"+n,!visiting.has(n));if(visiting.has(n))return;const x=currentNodes.get(n);add("graph/owner/"+n,!!x);if(!x)return;visiting.add(n);for(const d of x.imports)if(d.startsWith("P196.")){derivedEdges.push({from:n,to:d});visit(d);}visiting.delete(n);seen.add(n);}
  visit(A.subject.module);
  eq("graph/module set",[...seen].sort(),G.modules.map(m=>m.module).sort());
  eq("graph/edge set",derivedEdges.map(e=>e.from+" -> "+e.to).sort(),G.edges.map(e=>e.from+" -> "+e.to).sort());
  eq("graph/module count",G.modules.length,76);
  eq("graph/qualified count",G.modules.filter(m=>providerMap.has(m.module)).length,71);
  eq("graph/pending parent count",G.modules.filter(m=>pendingMap.has(m.module)).length,4);
  eq("graph/edge count",G.edges.length,112);
  eq("graph/root",G.root,A.subject.module);
  eq("graph/topology unique",new Set(G.topological_order).size,G.modules.length);
  eq("graph/topology members",[...G.topological_order].sort(),G.modules.map(m=>m.module).sort());
  const pos=new Map(G.topological_order.map((n,i)=>[n,i]));
  for(const e of G.edges)add("graph/dependency-before-user/"+e.from+"/"+e.to,pos.get(e.to)<pos.get(e.from));
  for(const m of G.modules){
    const p=currentNodes.get(m.module),label="graph-node/"+m.module;
    eq(label+"/source",m.source,p?.source);eq(label+"/imports",m.imports,p?.imports);
    if(p?.provider){
      eq(label+"/object",m.object,p.object);
      eq(label+"/original scope",m.original_scope_record,p.provider);
      eq(label+"/qualification authority",m.qualification.document,A.current_authority.actual77);
      const loc=m.qualification.path;
      eq(label+"/qualification row",I.actual77[loc[0]][loc[1]],p.provider);
    }else { add(label+"/no native credit",m.native_claim===false);if(p?.pending){const b=A.current_parent_bindings.find(x=>x.module===m.module);eq(label+"/driver",m.driver,p.pending.api.subject.driver);eq(label+"/API",m.API,b.API);eq(label+"/peer",m.current_independent_peer.document,b.peer);eq(label+"/peer source path",m.current_independent_peer.subject_source_path,["subject","source"]);eq(label+"/peer driver path",m.current_independent_peer.subject_driver_path,["subject","driver"]);eq(label+"/peer API path",m.current_independent_peer.subject_API_path,["subject","API"]);} else if(p?.own)eq(label+"/own driver",m.driver,A.subject.driver);}
  }
  const gi=I.growthInverse;
  const historicalSource=I.castInverse ? I.castInverse.before.complete_source_utf8 : S;
  const historicalOwn=I.historicalSourceAPI ? I.historicalSourceAPI.own_declarations : A.own_declarations;
  for(const k of ["source_before","source_after","driver_before","driver_after"])pin("growth-inverse/"+k,gi[k].full_utf8,gi[k].pin);
  eq("growth-inverse/historical source before cast correction",gi.source_after.full_utf8,historicalSource);
  let f=gi.source_before.full_utf8;
  for(const [j,e] of gi.source_edits.entries()){
    eq("growth-inverse/forward occurrence/"+j,f.split(e.before).length-1,1);f=f.replace(e.before,e.after);
  }
  eq("growth-inverse/forward whole",f,gi.source_after.full_utf8);
  for(const [j,e] of [...gi.source_edits].reverse().entries()){
    eq("growth-inverse/reverse occurrence/"+j,f.split(e.after).length-1,1);f=f.replace(e.after,e.before);
  }
  eq("growth-inverse/reverse whole",f,gi.source_before.full_utf8);
  for(const d of historicalOwn.filter(d=>d.name!=="supplied_nondepleting_period_growth"))
    add("growth-inverse/retained body/"+d.name,gi.source_before.full_utf8.includes(d.full_declaration));
  const ai=I.addition;
  eq("addition/source before empty",ai.source.before_utf8,"");eq("addition/driver before empty",ai.driver.before_utf8,"");
  eq("addition/historical whole source",ai.source.after_utf8,historicalSource);pin("addition/source identity",ai.source.after_utf8,ai.source.after);
  pin("addition/historical driver identity",ai.driver.after_utf8,ai.driver.after);
  eq("addition/growth driver join",ai.driver.after_utf8,gi.driver_after.full_utf8);
  eq("counts/own declarations",A.counts.complete_declarations,11);eq("counts/project contracts",C.count,38);
  eq("counts/suppliers",C.whole_suppliers.length,18);eq("counts/standard contracts",St.contracts.length,9);
  eq("counts/standard files",St.whole_sources.length,3);
  for(const k of ["actual77","adoption","current980"]){pin("authority/"+k,I.authorityRaws[k],A.current_authority[k]);eq("authority/closure/"+k,G.current_authority[k],A.current_authority[k]);eq("authority/contracts/"+k,C.current_authority[k==="current980"?"context980":k],A.current_authority[k]);}
  eq("authority/77 providers",I.actual77.providers.length,77);eq("authority/object bytes",I.actual77.providers.reduce((n,p)=>n+p.object.bytes,0),47937200);eq("authority/current count",A.current_authority.consumed_source_count,980);
  const failures=checks.filter(x=>!x.pass);
  return {schema:"P196_SINGLE_STOCK_INDEPENDENT_PEER_CHECKS_V1",subject:A.subject,comparisons:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,checks,execution:{lean:false,native:false,original_endpoints:false,source_replay:false},scope:"Static identities, complete declaration/type contracts, independently reconstructed closure, historical whole inverses; mathematical body review is recorded separately."};
}



function checkSingleStockCorrections(I,H) {
 const checks=[], add=(label,pass,detail)=>checks.push({label,pass:!!pass,...(pass||detail===undefined?{}:{detail})});
 const eq=(label,a,b)=>add(label,H.equal(a,b),{expected:b,actual:a});
 const pin=(label,s,p)=>eq(label,H.textPin(s),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const d=I.driverInverse,m=I.metadataInverse;
 eq("driver-repair/source unchanged",d.source_unchanged,I.api.subject.source);
 eq("driver-repair/complete before",d.before_utf8,I.historicalDriver);
 eq("driver-repair/complete after",d.after_utf8,I.driver);
 pin("driver-repair/before pin",d.before_utf8,d.before);pin("driver-repair/after pin",d.after_utf8,d.after);
 eq("driver-repair/six regions",d.edits.length,6);
 let s=d.before_utf8;
 for(const [i,e] of d.edits.entries()){
   eq("driver-repair/original extent/"+i,d.before_utf8.slice(e.start_utf16,e.end_utf16),e.before);
   eq("driver-repair/forward unique/"+i,s.split(e.before).length-1,1);
   s=s.replace(e.before,e.after);
   eq("driver-repair/example current/"+i,I.api.public_types[i].full_example,e.after);
 }
 eq("driver-repair/forward whole",s,d.after_utf8);
 for(const [i,e] of [...d.edits].reverse().entries()){
   eq("driver-repair/reverse unique/"+i,s.split(e.after).length-1,1);s=s.replace(e.after,e.before);
 }
 eq("driver-repair/reverse whole",s,d.before_utf8);
 eq("driver-repair/headers literal",I.api.own_declarations,I.oldApi.own_declarations);
 eq("driver-repair/public source types",I.api.public_types.map(t=>[t.complete_header,t.complete_type,t.full_type]),I.oldApi.public_types.map(t=>[t.complete_header,t.complete_type,t.full_type]));
 eq("driver-repair/audit names literal",I.api.ordered_audits,I.oldApi.ordered_audits);
 eq("driver-repair/whole source literal",I.api.whole_source_utf8,I.oldApi.whole_source_utf8);
 eq("metadata-repair/seven documents",m.documents.length,7);
 eq("metadata-repair/driver inverse",m.driver_inverse,I.driverInversePin);
 eq("metadata-repair/source unchanged",m.source_unchanged,I.api.subject.source);
 for(const doc of m.documents){
   pin("metadata-repair/"+doc.name+"/before",doc.before_utf8,doc.before);
   pin("metadata-repair/"+doc.name+"/after",doc.after_utf8,doc.after);
   eq("metadata-repair/"+doc.name+"/current raw",doc.after_utf8,I.currentRaws[doc.name]);
   eq("metadata-repair/"+doc.name+"/historical raw",doc.before_utf8,I.historicalRaws[doc.name]);
 }
 const clone=x=>JSON.parse(JSON.stringify(x));
 const allowedTypeKeys=["driver","driver_start_utf16","driver_end_utf16","example_identity","full_example","full_imported_example"];
 const tBefore=clone(I.oldTypes);tBefore.driver=I.types.driver;tBefore.full_driver_utf8=I.types.full_driver_utf8;
 for(let i=0;i<6;i++)for(const k of allowedTypeKeys)tBefore.types[i][k]=I.types.types[i][k];
 eq("metadata-repair/types only explicit driver fields",tBefore,I.types);
 const gBefore=clone(I.oldClosure);
 const own=gBefore.modules.find(x=>x.module===I.api.subject.module);own.driver=I.api.subject.driver;
 eq("metadata-repair/closure only own driver",gBefore,I.closure);
 const stdBefore=clone(I.oldStandard),sOld=stdBefore.contracts.find(c=>c.qualified_name==="List.length_eq_zero"),sNew=I.standard.contracts.find(c=>c.qualified_name==="List.length_eq_zero");
 sOld.full_header=sNew.full_header;sOld.header_identity=sNew.header_identity;
 eq("metadata-repair/standard only alias header",stdBefore,I.standard);
 eq("metadata-repair/alias complete header",sNew.full_header,'@[deprecated length_eq_zero_iff (since := "2025-02-24")]\nabbrev length_eq_zero');
 const addBefore=clone(I.addition);addBefore.driver.after=I.api.subject.driver;addBefore.driver.after_utf8=I.driver;
 eq("metadata-repair/addition only driver",addBefore,I.currentAddition);
 pin("current-addition/source",I.currentAddition.source.after_utf8,I.api.subject.source);
 pin("current-addition/driver",I.currentAddition.driver.after_utf8,I.api.subject.driver);
 eq("current-addition/reference",I.api.whole_addition_inverse,I.currentAdditionPin);
 const ab=clone(I.oldApi);
 const allowedPaths=[["subject","driver"],["public_types"],["public_type_document"],["complete_public_type_driver","source"],["complete_public_type_driver","full_driver_utf8"],["standard_library_reuse","reference"],["standard_library_reuse","contracts"],["complete_source_closure","reference"],["whole_addition_inverse"],["growth_endpoint_addition","retained"],["work"],["author_static_checks"],["driver_correction"],["standard_header_correction"]];
 for(const path of allowedPaths){let dst=ab,src=I.api;for(const k of path.slice(0,-1)){dst=dst[k];src=src[k];}dst[path.at(-1)]=clone(src[path.at(-1)]);}
 eq("metadata-repair/API only documented current bindings",ab,I.api);
 const failures=checks.filter(c=>!c.pass);
 return {schema:"P196_SINGLE_STOCK_DRIVER_METADATA_DELTA_PEER_CHECKS_V1",comparisons:checks.length,passed:checks.length-failures.length,failed:failures.length,checks,failures,scope:"The six imported examples and single deprecated-alias header field are corrected; all source statements and proof bodies remain literal.",execution:{lean:false,native:false,original_endpoints:false}};
}


function checkSingleStockCurrentDelta(I,H){
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:H.equal(a,b),...(H.equal(a,b)?{}:{actual:a,expected:b})});
 const pin=(label,raw,p)=>eq(label,H.textPin(raw),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const V=I.inverse,A=I.api,O=I.oldApi,S=I.source;
 pin("cast/before",V.before.complete_source_utf8,V.before);pin("cast/after",V.after.complete_source_utf8,V.after);
 eq("cast/before exact prior source",V.before.complete_source_utf8,I.oldSource);eq("cast/after exact current source",V.after.complete_source_utf8,S);
 eq("cast/two regions",V.edits.length,2);eq("cast/two reverse regions",V.reverse_edits.length,2);
 let f=I.oldSource;for(const [i,e] of V.edits.entries()){eq("cast/forward span/"+i,f.slice(e.start_utf16,e.start_utf16+e.before_utf8.length),e.before_utf8);eq("cast/old expression/"+i,e.before_utf8,"simpa only [Nat.mul_one,Nat.zero_add,Int.one_mul] using h");eq("cast/new expression/"+i,e.after_utf8,"simpa only [Nat.mul_one,Nat.zero_add,Int.natCast_one,Int.one_mul] using h");f=f.slice(0,e.start_utf16)+e.after_utf8+f.slice(e.start_utf16+e.before_utf8.length);}eq("cast/whole forward",f,S);
 for(const [i,e] of V.reverse_edits.entries()){eq("cast/reverse span/"+i,f.slice(e.start_utf16,e.start_utf16+e.before_utf8.length),e.before_utf8);f=f.slice(0,e.start_utf16)+e.after_utf8+f.slice(e.start_utf16+e.before_utf8.length);}eq("cast/whole inverse",f,I.oldSource);
 eq("cast/imports literal",S.split("\n").filter(x=>x.startsWith("import ")),I.oldSource.split("\n").filter(x=>x.startsWith("import ")));
 eq("cast/driver literal",A.subject.driver,O.subject.driver);pin("cast/driver raw",I.driver,A.subject.driver);eq("cast/driver retained in inverse",V.preserved.driver,A.subject.driver);
 const changed=[];for(const [i,d]of A.own_declarations.entries()){const p=O.own_declarations[i];eq("cast/header/"+d.name,d.full_header,p.full_header);eq("cast/header identity/"+d.name,d.header_identity,p.header_identity);if(d.full_declaration!==p.full_declaration)changed.push(d.name);else eq("cast/unaffected body/"+d.name,d.declaration_identity,p.declaration_identity);}
 eq("cast/exact changed body names",changed,["supplied_single_stock_period_nonnegative","supplied_single_stock_period_growth"]);
 for(const [i,t]of A.public_types.entries()){const p=O.public_types[i];eq("cast/public complete type/"+i,t.complete_type,p.complete_type);eq("cast/example literal/"+i,t.full_example,p.full_example);eq("cast/driver extent literal/"+i,[t.driver_start_utf16,t.driver_end_utf16],[p.driver_start_utf16,p.driver_end_utf16]);}
 eq("cast/audits literal",A.ordered_audits,O.ordered_audits);
 eq("Std/old eight literal",I.standard.contracts.slice(0,8),I.oldStandard.contracts);eq("Std/whole files literal",I.standard.whole_sources,I.oldStandard.whole_sources);eq("Std/new declaration",I.standard.contracts[8].full_declaration,"protected theorem natCast_one : ((1 : Nat) : Int) = (1 : Int) := rfl");
 const mod="P196.CarrySwitchOriginalFinite196Certificate";
 eq("contracts/unaffected rows literal",I.contracts.contracts.filter(x=>x.module!==mod),I.oldContracts.contracts.filter(x=>x.module!==mod));
 eq("contracts/unaffected whole suppliers literal",I.contracts.whole_suppliers.filter(x=>x.module!==mod),I.oldContracts.whole_suppliers.filter(x=>x.module!==mod));
 eq("graph/unaffected rows literal",I.closure.modules.filter(x=>x.module!==mod&&x.module!==A.subject.module),I.oldClosure.modules.filter(x=>x.module!==mod&&x.module!==A.subject.module));
 for(const k of ["edges","topological_order","counts","current_authority"])eq("graph/literal/"+k,I.closure[k],I.oldClosure[k]);
 const p=A.current_parent_bindings.find(x=>x.module===mod);
 eq("parent/current API",p.API,H.textPin(I.parentApiRaw));eq("parent/current source",p.source,I.parentApi.subject.source);eq("parent/current driver",p.driver,I.parentApi.subject.driver);eq("parent/current peer",p.peer,H.textPin(I.parentPeerRaw));eq("parent/peer subject",I.parentPeer.subject.source,p.source);eq("parent/peer API",I.parentPeer.subject.API,p.API);
 eq("parent/complete closed status",I.parentPeer.status,"COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");eq("parent/old source retained historically",p.historical_subject.source,I.oldApi.current_parent_bindings.find(x=>x.module===mod).source);
 eq("metadata/eight whole documents",I.metadataInverse.documents.length,8);
 for(const d of I.metadataInverse.documents){pin("metadata/before/"+d.name,d.before_utf8,d.before);pin("metadata/after/"+d.name,d.after_utf8,d.after);eq("metadata/current document/"+d.name,d.after_utf8,I.currentRaws[d.name]);eq("metadata/historical document/"+d.name,d.before_utf8,I.historicalRaws[d.name]);eq("metadata/whole reversible/"+d.name,d.before_utf8.length>0&&d.after_utf8.length>0,true);}
 eq("addition/current source",I.addition.source.after_utf8,S);eq("addition/current driver",I.addition.driver.after_utf8,I.driver);
 const files=I.delivery;eq("delivery/unique paths",new Set(files.map(r=>r.path)).size,files.length);
 for(const r of files)pin("delivery/"+r.path,I.deliveryRaws[r.pin.git_blob],r.pin);
 eq("author/current exact API",I.index.API,H.textPin(I.apiRaw));eq("author/current exact subject",I.index.subject,A.subject);eq("author/recorded no source findings",I.authorChecks.findings,0);
 eq("scope/source not compiled",V.execution.native,false);eq("scope/no original endpoint",V.execution.original_endpoint,false);
 const failures=checks.filter(x=>!x.pass);return{schema:"P196_SINGLE_STOCK_CURRENT_CAST_AND_DELIVERY_PEER_CHECKS_V1",comparisons:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,checks,execution:{source:0,driver:0,native:0,original_endpoints:0}};
}
