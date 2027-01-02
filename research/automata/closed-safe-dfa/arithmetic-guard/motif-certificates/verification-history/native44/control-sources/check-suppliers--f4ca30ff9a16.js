function checkCurrent221SupplierInventory(I,H){
 const R=I.subjects,A=JSON.parse(I.providers.raw),Old=JSON.parse(I.previous_providers.raw),authority=I.authority;
 const checks=[],ck=(name,x)=>checks.push({name,ok:!!x}),eq=(name,a,b)=>ck(name,H.equal(a,b));
 ck("actual221 provider count",A.providers.length===221);ck("historical214 provider count",Old.providers.length===214);
 for(let i=0;i<214;i++)eq("literal retained provider "+i,A.providers[i],Old.providers[i]);
 const subjects=[];
 for(let i=0;i<R.length;i++){
  const row=R[i],cw=I.closures[i],C=JSON.parse(cw.raw),qualified=[],pending=[];
  eq(i+" complete frozen closure",H.textPin(cw.raw),row.closure);
  ck(i+" fresh own module absent from adopted providers",!A.providers.some(p=>p.module===row.module));
  for(let j=0;j<C.nodes.length;j++){
   const n=C.nodes[j];eq(i+" whole node source "+j,H.textPin(n.full_source_utf8),n.source);
   if(n.module===row.module){eq(i+" exact own source node",n.source,row.source);continue;}
   const pi=A.providers.findIndex(p=>p.module===n.module);
   if(pi>=0){
    const p=A.providers[pi];eq(i+" qualified source "+n.module,n.source,p.source);
    ck(i+" qualified complete object "+n.module,!!p.object?.git_blob&&Number.isInteger(p.object.bytes)&&p.object.bytes>0);
    qualified.push({module:n.module,source:n.source,object:p.object,qualification:{authority:authority.providers,path:["providers",pi],provider_index:pi,status:"QUALIFIED_ACTUAL221"},record:p,historical_closure_node_index:j});
   }else{
    const si=R.findIndex(r=>r.module===n.module);ck(i+" reviewed pending selected "+n.module,si>=0&&si<i);
    if(si<0)continue;const s=R[si];
    eq(i+" pending exact source "+n.module,n.source,s.source);
    pending.push({module:n.module,source:s.source,driver:s.driver,API:s.API,primary_API:s.primary_API,peer:s.peer,peer_status:s.peer_status,closure:s.closure,selected_index:si,status:"REVIEWED_PENDING_NATIVE_SAME_SELECTION",historical_closure_node_index:j,historical_node_qualification:n.qualification,complete_source_field_companion:s.complete_source_field_companion??null});
   }
  }
  ck(i+" complete graph coverage",qualified.length+pending.length+1===C.nodes.length);
  subjects.push({index:i,module:row.module,source:row.source,driver:row.driver,API:row.API,primary_API:row.primary_API,closure:row.closure,peer:row.peer,peer_status:row.peer_status,authority,qualified,pending,own_status:"SOURCE_ONLY_UNCOMPILED",counts:{qualified:qualified.length,pending:pending.length,own:1,total:C.nodes.length},primary_API_and_closure_unchanged:true});
 }
 const result={schema:"P196_ACTUAL221_TEN_SUBJECT_SUPPLIER_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),actual_invocations:0};
 return{result,subjects};
}
