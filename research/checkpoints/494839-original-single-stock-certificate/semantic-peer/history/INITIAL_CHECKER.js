function checkSingleStockPeer(I,H) {
  const checks=[];
  const add=(label,ok,detail)=>checks.push({label,pass:!!ok,...(ok||detail===undefined?{}:{detail})});
  const eq=(label,a,b)=>add(label,H.equal(a,b),{expected:b,actual:a});
  const pin=(label,s,p)=>eq(label,H.textPin(s),p);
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
  const head=s=>{const k=topToken(s,":=");return(k<0?s:s.slice(0,k)).trimEnd();};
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
  eq("whole/API suppliers",A.whole_supplier_sources,C.whole_suppliers);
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
    eq(label+"/source identity",t.source,A.subject.source);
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
    }else add(label+"/no native credit",m.native_claim===false);
  }
  const gi=I.growthInverse;
  for(const k of ["source_before","source_after","driver_before","driver_after"])pin("growth-inverse/"+k,gi[k].full_utf8,gi[k].pin);
  eq("growth-inverse/current source",gi.source_after.full_utf8,S);
  let f=gi.source_before.full_utf8;
  for(const [j,e] of gi.source_edits.entries()){
    eq("growth-inverse/forward occurrence/"+j,f.split(e.before).length-1,1);f=f.replace(e.before,e.after);
  }
  eq("growth-inverse/forward whole",f,gi.source_after.full_utf8);
  for(const [j,e] of [...gi.source_edits].reverse().entries()){
    eq("growth-inverse/reverse occurrence/"+j,f.split(e.after).length-1,1);f=f.replace(e.after,e.before);
  }
  eq("growth-inverse/reverse whole",f,gi.source_before.full_utf8);
  for(const d of A.own_declarations.filter(d=>d.name!=="supplied_nondepleting_period_growth"))
    add("growth-inverse/retained body/"+d.name,gi.source_before.full_utf8.includes(d.full_declaration));
  const ai=I.addition;
  eq("addition/source before empty",ai.source.before_utf8,"");eq("addition/driver before empty",ai.driver.before_utf8,"");
  eq("addition/whole source",ai.source.after_utf8,S);pin("addition/source identity",ai.source.after_utf8,ai.source.after);
  pin("addition/historical driver identity",ai.driver.after_utf8,ai.driver.after);
  eq("addition/growth driver join",ai.driver.after_utf8,gi.driver_after.full_utf8);
  eq("counts/own declarations",A.counts.complete_declarations,11);eq("counts/project contracts",C.count,38);
  eq("counts/suppliers",C.whole_suppliers.length,18);eq("counts/standard contracts",St.contracts.length,8);
  eq("counts/standard files",St.whole_sources.length,3);
  const failures=checks.filter(x=>!x.pass);
  return {schema:"P196_SINGLE_STOCK_INDEPENDENT_PEER_CHECKS_V1",subject:A.subject,comparisons:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,checks,execution:{lean:false,native:false,original_endpoints:false,source_replay:false},scope:"Static identities, complete declaration/type contracts, independently reconstructed closure, historical whole inverses; mathematical body review is recorded separately."};
}
