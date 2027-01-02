function checkNative41Actual211Suppliers(I,H){
 const checks=[],findings=[],bindings=[],scopes=[];const ck=(ok,name)=>{checks.push({name,pass:!!ok});if(!ok)findings.push({name});};
 const eq=H.equal,pin=(w,name)=>ck(eq(H.textPin(w.raw),w.pin),name);
 for(const[k,w]of Object.entries(I.authority))pin(w,"authority full "+k);
 pin(I.previous_providers,"previous208 whole identity");
 const old=JSON.parse(I.previous_providers.raw).providers,now=JSON.parse(I.authority.providers.raw).providers;
 ck(old.length===208&&now.length===211,"exact208to211 sizes");
 for(let i=0;i<208;i++)ck(eq(old[i],now[i]),"literal prior provider row "+i);
 const selected=new Map(I.subjects.map(s=>[s.subject.module,s]));
 ck(selected.size===6,"six distinct selected subjects");
 ck(I.subjects.reduce((n,s)=>n+s.type_count,0)===19&&I.subjects.reduce((n,s)=>n+s.audit_count,0)===19,"nineteen full types and audits");
 const seen=new Map();let qualifiedScopes=0,pendingScopes=0;
 for(const S of I.subjects){
  const a=JSON.parse(S.API.raw),c=JSON.parse(S.closure.raw),out={subject:S.subject,original_API:S.API.pin,original_closure:S.closure.pin,own_source_status:"SOURCE_ONLY_UNCOMPILED",qualified_bindings:[],pending_selected_parents:[],promoted_exact_parent_modules:[],counts:{}};
  pin(S.API,"whole current API "+S.label);pin(S.closure,"whole current closure "+S.label);
  ck(eq(a.subject.source,S.subject.source)&&eq(a.subject.driver,S.subject.driver)&&eq(S.API.pin,S.subject.API),"current subject identity "+S.label);
  ck(eq(a.dependency_closure||a.complete_source_closure,S.closure.pin),"API exact closure "+S.label);
  ck(a.counts.full_public_types===S.type_count&&a.counts.axiom_audits===S.audit_count,"complete type/audit counts "+S.label);
  if(S.peer){
   pin(S.peer,"whole existing peer "+S.label);const p=JSON.parse(S.peer.raw);
   ck(p.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&p.findings.length===0,"closed peer status "+S.label);
   ck(eq(p.subject.source,S.subject.source)&&eq(p.subject.driver,S.subject.driver)&&eq(p.subject.API,S.subject.API),"closed peer exact subject "+S.label);
   out.existing_peer=S.peer.pin;
  }else out.own_peer_note="Root narrow metadata peer is separate; this record qualifies only imported supplier rows and makes no own-source admission.";
  const own=c.nodes.find(n=>n.module===S.subject.module);
  ck(!!own&&eq(own.source,S.subject.source),"literal own closure node "+S.label);
  for(const n of c.nodes){
   ck(eq(H.textPin(n.full_source_utf8),n.source),"complete closure source "+S.label+" / "+n.module);
   if(n.module===S.subject.module)continue;
   const i=now.findIndex(r=>r.module===n.module);
   if(i>=0){
    const r=now[i];
    ck(eq(r.source,n.source),"actual supplier exact source "+S.label+" / "+n.module);
    ck(n.object==null||eq(r.object,n.object),"actual supplier exact retained object "+S.label+" / "+n.module);
    ck(!!r.object&&r.object.bytes>0,"actual supplier object present "+S.label+" / "+n.module);
    const b={module:n.module,authority:I.authority.providers.pin,path:["providers",i],provider_index:i,source:r.source,object:r.object,record:r};
    let bi=seen.get(n.module);if(bi===undefined){bi=bindings.length;seen.set(n.module,bi);bindings.push(b);}else ck(eq(bindings[bi],b),"consistent shared actual owner "+S.label+" / "+n.module);
    out.qualified_bindings.push({module:n.module,binding_index:bi,source:r.source,object:r.object});qualifiedScopes++;
    if(n.object==null||!/QUALIFIED/.test(n.status||""))out.promoted_exact_parent_modules.push(n.module);
   }else{
    const p=selected.get(n.module);ck(!!p,"pending parent is selected "+S.label+" / "+n.module);
    if(p){
     ck(eq(n.source,p.subject.source),"pending selected source exact "+S.label+" / "+n.module);
     ck(n.object==null,"pending selected has no qualified object "+S.label+" / "+n.module);
     ck(eq(n.qualification?.API,p.subject.API),"pending current API exact "+S.label+" / "+n.module);
     if(p.peer)ck(eq(n.qualification?.peer,p.peer.pin),"pending current peer exact "+S.label+" / "+n.module);
     out.pending_selected_parents.push({subject:p.subject,closure:p.closure.pin,peer:p.peer?.pin||null,status:"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"});pendingScopes++;
    }
   }
  }
  out.counts={qualified:out.qualified_bindings.length,pending:out.pending_selected_parents.length,own:1,total:c.nodes.length};
  scopes.push(out);
 }
 ck(pendingScopes===3,"only Middle-to-Uniform and Left/Strip-to-Minimal pending scopes");
 return {schema:"P196_NATIVE41_ACTUAL211_SUPPLIER_QUALIFICATION_V1",status:findings.length?"FINDINGS":"CLOSED_ADDITIVE_SUPPLIER_QUALIFICATION",authority:Object.fromEntries(Object.entries(I.authority).map(([k,v])=>[k,v.pin])),historical_API_snapshots_retained:true,all_first208_provider_rows_literal:true,subjects:scopes,bindings,counts:{subjects:6,full_types:19,axiom_audits:19,qualified_scopes:qualifiedScopes,pending_scopes:pendingScopes,distinct_qualified_owners:bindings.length},historical_Strip_SDK_qualification:I.historical_Strip_SDK_qualification,current_Strip_SDK:I.current_Strip_SDK,checks,comparisons:checks.length,findings,scope:"Additive exact actual211 source/object joins only. Historical complete APIs, source/driver bytes, original execution authority and all pending selected-parent status remain unchanged. No subject is admitted by this static document.",execution:{source_compiler_invocations:0,imported_driver_invocations:0,observer_invocations:0,adopter_invocations:0,original_endpoint_requests:0,ref_mutations:0}};
}
