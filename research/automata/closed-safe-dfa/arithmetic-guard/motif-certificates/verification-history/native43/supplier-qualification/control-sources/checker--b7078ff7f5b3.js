function checkNative43Actual214Suppliers(I,H){
 const c=[],ck=(name,ok)=>c.push({name,ok:!!ok}),eq=H.equal,J=o=>JSON.stringify(o,null,2)+"\n";
 for(const[k,w]of Object.entries(I.authority_records))ck("whole actual214 "+k,eq(H.textPin(w.raw),I.authority[k]));
 const P=JSON.parse(I.authority_records.providers.raw).providers,O=JSON.parse(I.prior_providers.raw).providers;
 ck("exact actual214 provider count",P.length===214);ck("all first211 complete provider rows literal",O.length===211&&eq(P.slice(0,211),O));
 const newSources=["9e7bf7114a9bd4e491359a79dbbd82b9a3c5e1bf","bbc9134b4a2bbf0dbccfaf3c81218bfa85d64b4e","d9229c80caa3f744f070d78c7d75a7b9be20d6c0"];
 ck("only three actual42 admitted sources",eq(P.slice(211).map(p=>p.source.git_blob),newSources));
 const selected=new Map(I.targets.map((t,index)=>[t.module,{...t,index}])),subjects=[],suppliers=new Map();
 ck("nine unique reviewed subjects",selected.size===9&&I.targets.length===9);
 let typeCount=0;
 for(let index=0;index<I.targets.length;index++){
  const t=I.targets[index],A=JSON.parse(t.API.raw),peer=JSON.parse(t.peer.raw),C=JSON.parse(t.closure.raw),adj=t.current_parent_qualification?JSON.parse(t.current_parent_qualification.raw):null;
  for(const[k,w]of [["API",t.API],["peer",t.peer],["effective closure",t.closure]])ck(t.role+" complete "+k+" identity",eq(H.textPin(w.raw),w.pin));
  ck(t.role+" exact primary subject",A.subject.module===t.module&&eq(A.subject.source,t.source)&&eq(A.subject.driver,t.driver));
  ck(t.role+" complete own source",eq(H.textPin(A.subject.full_source_utf8),t.source));
  ck(t.role+" complete own driver",eq(H.textPin(A.subject.full_driver_utf8),t.driver));
  ck(t.role+" literal complete peer subject",eq(peer.subject.source,t.source)&&eq(peer.subject.driver,t.driver)&&eq(peer.subject.API,t.API.pin)&&Array.isArray(peer.findings)&&peer.findings.length===0);
  ck(t.role+" original closed peer status retained",["CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE","CLOSED_STATIC_COMPLETE_API_NATIVE_PENDING","CLOSED_COMPLETE_SOURCE_API_NATIVE_PENDING"].includes(peer.status));
  if(adj){ck(t.role+" exact additive parent qualification identity",eq(H.textPin(t.current_parent_qualification.raw),t.current_parent_qualification.pin));ck(t.role+" exact unchanged primary API role",eq(adj.subject.API,t.API.pin)&&eq(adj.subject.source,t.source)&&eq(adj.subject.driver,t.driver));ck(t.role+" exact effective closure role",eq(adj.effective_metadata.CLOSURE,t.closure.pin));}
  else ck(t.role+" primary closure literal",eq(A.dependency_closure,t.closure.pin));
  const sourceCommands=A.subject.full_source_utf8.split("\n").filter(x=>x.startsWith("#print axioms ")),driverCommands=A.subject.full_driver_utf8.split("\n").filter(x=>x.startsWith("#print axioms ")),auditNames=sourceCommands.map(x=>x.slice("#print axioms ".length));
  ck(t.role+" full source and driver audits literal",eq(sourceCommands,driverCommands));
  ck(t.role+" all full types and audits retained",A.public_types.length===auditNames.length&&eq(A.public_types.map(x=>x.qualified_name),auditNames));
  ck(t.role+" historical audit presentation retained",eq(A.ordered_axiom_audits,auditNames)||eq(A.ordered_axiom_audits,sourceCommands));
  typeCount+=A.public_types.length;
  ck(t.role+" effective root remains literal",C.root===t.module&&C.nodes.filter(n=>n.module===t.module).length===1);
  const own=C.nodes.find(n=>n.module===t.module);
  ck(t.role+" own source remains uncompiled",eq(own.source,t.source)&&own.full_source_utf8===A.subject.full_source_utf8&&own.object===null&&!P.some(p=>p.module===t.module&&eq(p.source,t.source)));
  const qualified=[],pending=[],promotions=[];
  for(let j=0;j<C.nodes.length;j++){
   const n=C.nodes[j];if(n.module===t.module)continue;
   const pi=P.findIndex(p=>p.module===n.module&&eq(p.source,n.source)),p=P[pi];
   if(p){
    ck(t.role+" / "+n.module+" exact current source",eq(p.source,n.source));
    ck(t.role+" / "+n.module+" retained object or exact promotion",n.object===null||eq(n.object,p.object));
    ck(t.role+" / "+n.module+" complete row owner",p.module===n.module&&p.object?.git_blob&&p.object?.sha256&&p.object.bytes>0);
    if(!suppliers.has(n.module))suppliers.set(n.module,{module:n.module,authority:I.authority.providers,path:["providers",pi],record:p,record_identity:H.textPin(J(p))});
    qualified.push({module:n.module,authority:I.authority.providers,path:["providers",pi],source:p.source,object:p.object,record_identity:H.textPin(J(p)),original_closure:{document:t.closure.pin,path:["nodes",j]},previous_status:n.status,previous_object:n.object,current_status:"QUALIFIED_ACTUAL214"});
    if(n.object===null)promotions.push(n.module);
   }else{
    const s=selected.get(n.module);
    ck(t.role+" / "+n.module+" exact selected pending source",!!s&&eq(s.source,n.source)&&n.object===null);
    ck(t.role+" / "+n.module+" earlier selected dependency",!!s&&s.index<index);
    if(s)pending.push({module:n.module,source:n.source,driver:s.driver,API:s.API.pin,peer:s.peer.pin,peer_status:JSON.parse(s.peer.raw).status,source_status:"SOURCE_ONLY_UNCOMPILED",selected_index:s.index,closure:s.closure.pin,current_parent_qualification:s.current_parent_qualification?.pin||null,original_closure:{document:t.closure.pin,path:["nodes",j]}});
   }
  }
  subjects.push({index,role:t.role,module:t.module,source:t.source,driver:t.driver,primary_API:t.API.pin,primary_peer:t.peer.pin,primary_peer_status:peer.status,effective_closure:t.closure.pin,current_parent_qualification:t.current_parent_qualification?.pin||null,full_types:A.public_types.length,axiom_audits:auditNames.length,source_audit_commands:sourceCommands,ordered_axiom_audit_names:auditNames,qualified_suppliers:qualified,pending_selected_suppliers:pending,newly_resolved_actual214_parents:promotions,source_driver_API_changes:0});
 }
 ck("all23 complete types and audits",typeCount===23);
 return{schema:"P196_NATIVE43_ACTUAL214_SUPPLIER_QUALIFICATION_V1",status:"CHECKED_METADATA_ONLY_ACTUAL214_SUPPLIER_JOIN",current_authority:I.authority,subjects,suppliers:[...suppliers.values()].sort((a,b)=>a.path[1]-b.path[1]),counts:{subjects:subjects.length,full_types:typeCount,axiom_audits:typeCount,unique_suppliers:suppliers.size,qualified_joins:subjects.reduce((n,s)=>n+s.qualified_suppliers.length,0),pending_joins:subjects.reduce((n,s)=>n+s.pending_selected_suppliers.length,0)},comparisons:c.length,checks:c,findings:c.filter(x=>!x.ok),scope:"Exact additive actual214 source/object joins. Every primary source, driver, API, peer and historical scope remains literal; explicit current-parent adjuncts only resolve the rejected old Strip supplier. Interface-only audit-name companions are separate and do not change these original API roles. This is neither native activation nor a new compiler qualification.",execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,original_endpoint_requests:0,ref_mutations:0}};
}