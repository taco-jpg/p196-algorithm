function checkGuard35CastAPIs(input,read,identity){
 const checks=[],norm=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]))):v,same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pin=p=>p?{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}:null,ck=(id,ok)=>checks.push({id,ok:!!ok}),doc=p=>JSON.parse(read(p.git_blob)),at=(o,p)=>p.reduce((v,k)=>v?.[k],o);
 const base=doc(input.current77),baseBy=new Map(base.modules.map(x=>[x.module,x])),adoption=doc(input.adoption34),context=doc(input.current960),providers=new Map(doc(input.actual58).providers.map(x=>[x.module,x])),updated=new Map(input.subjects.map(x=>[x.module,x]));
 const ancestor=(module,set=new Set())=>{if(set.has(module))return set;const n=baseBy.get(module);if(!n)throw Error("missing base module "+module);set.add(module);for(const dep of n.imports)if(dep.startsWith("P196."))ancestor(dep,set);return set;};
 for(const row of input.subjects){
  const a=doc(row.API),old=doc(row.prior_API),source=read(row.source.git_blob),driver=read(row.driver.git_blob),p=row.name+".",declMap=new Map(a.own_declarations.map(d=>[d.name,d]));
  ck(p+"API.identity",same(identity(read(row.API.git_blob)),pin(row.API)));
  ck(p+"API.subject",same(a.subject.source,row.source)&&same(a.subject.driver,row.driver)&&a.subject.module===row.module);
  ck(p+"API.whole_source_driver",a.whole_source_utf8===source&&a.complete_public_type_driver.whole_utf8===driver&&same(a.complete_public_type_driver.source,row.driver));
  ck(p+"API.full_driver_records_literal",same(a.complete_public_type_driver,old.complete_public_type_driver));
  ck(p+"API.declarations_count",a.own_declarations.length===old.own_declarations.length);
  ck(p+"API.public_order",same(a.public_type_order,old.public_type_order)&&same(a.ordered_audits,old.ordered_audits));
  ck(p+"API.historical_contracts_literal",same(a.direct_defining_contracts,old.direct_defining_contracts));
  ck(p+"API.private_donors_literal",same(a.literal_private_adapter_copies??a.literal_private_adapter,old.literal_private_adapter_copies??old.literal_private_adapter));
  ck(p+"API.historical_policy",a.historical_metadata_policy.includes("Current dependency identities are determined only by complete_source_closure and current_authority"));
  ck(p+"API.history",same(a.historical_API,row.prior_API)&&same(a.historical_source,row.prior_source)&&same(a.whole_source_inverse,row.inverse));
  for(const d of a.own_declarations){
   const od=old.own_declarations.find(x=>x.name===d.name),q=p+"decl."+d.name+".";
   ck(q+"current_owner",same(d.source,row.source)&&d.module===row.module);
   ck(q+"complete_slice",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
   ck(q+"header_literal",d.full_header===od?.full_header&&source.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length)===d.full_header);
   ck(q+"full_type_and_binders",same([d.kind,d.visibility,d.binders,d.return_type,d.full_type,d.explicit_arguments],[od?.kind,od?.visibility,od?.binders,od?.return_type,od?.full_type,od?.explicit_arguments]));
   ck(q+"identities",same(identity(d.full_header),pin(d.header_identity))&&same(identity(d.full_declaration),pin(d.declaration_identity)));
  }
  for(const [j,t]of a.public_types.entries()){
   const ot=old.public_types[j],name=t.name??t.declaration_name,d=declMap.get(name),q=p+"type."+name+".",header=t.full_header??t.complete_source_header,fullType=t.full_type??t.complete_source_type,ex=t.full_imported_example??t.complete_imported_example,start=t.source_start_utf16??t.source_declaration_start_utf16,end=t.source_end_utf16??t.source_declaration_end_utf16,ds=t.driver_start_utf16??t.driver_example_start_utf16,de=t.driver_end_utf16??t.driver_example_end_utf16;
   ck(q+"literal_full_type",header===(ot.full_header??ot.complete_source_header)&&fullType===(ot.full_type??ot.complete_source_type)&&t.qualified_name===ot.qualified_name);
   ck(q+"current_owner",same(t.source,row.source)&&same(t.driver,row.driver));
   ck(q+"complete_decl_span",start===d?.source_start_utf16&&end===d?.source_end_utf16&&source.slice(start,start+header.length)===header);
   ck(q+"literal_driver_example",ex===(ot.full_imported_example??ot.complete_imported_example)&&driver.slice(ds,de)===ex);
   ck(q+"decl_locator",!t.api_declaration_locator||at(a,t.api_declaration_locator)?.qualified_name===t.qualified_name);
   ck(q+"header_identity",same(identity(header),pin(t.header_identity??t.source_header_identity)));
  }
  const st=a.current_standard_library_attachment,std=read(st.source.git_blob);
  ck(p+"standard.complete_owner_span",same(st.source,input.Int_ofNat_le_owner)&&std.slice(st.source_start_utf16,st.source_end_utf16)===st.full_declaration&&st.qualified_name==="Int.ofNat_le");
  const au=a.current_authority,cl=a.complete_source_closure,mods=cl.modules,modBy=new Map(mods.map(x=>[x.module,x])),order=cl.topological_order;
  ck(p+"authority.original34",same(au.guard34_adoption,input.adoption34)&&same(au.current960,input.current960)&&same(au.actual58,input.actual58)&&same(au.root_current77,input.current77)&&same(au.root_owner_qualification,input.current_qualification)&&same(au.source_inverse,row.inverse)&&au.new_native_credit===0);
  ck(p+"closure.authority",same(cl.adoption34,input.adoption34)&&same(cl.current960,input.current960)&&same(cl.actual58,input.actual58)&&same(cl.base_current77_graph,input.current77)&&same(cl.base_current_owner_qualification,input.current_qualification));
  ck(p+"closure.exact_necessary_set",same([...ancestor(row.module)].sort(),mods.map(n=>n.module).sort())&&new Set(mods.map(n=>n.module)).size===mods.length);
  ck(p+"closure.topological_order",order.length===mods.length&&new Set(order).size===order.length&&order.every(n=>modBy.has(n))&&mods.every(n=>n.imports.filter(d=>d.startsWith("P196.")).every(d=>order.indexOf(d)>=0&&order.indexOf(d)<order.indexOf(n.module))));
  for(const n of mods){
   const baseNode=baseBy.get(n.module),newNode=updated.get(n.module),q=p+"node."+n.module+".";
   if(newNode){
    ck(q+"current_source_scope",same(n.source,newNode.source)&&n.object===null&&same(n.imports,baseNode.imports)&&n.status==="PREENTRY_CAST_NORMALIZATION_SOURCE_ONLY_NATIVE_PENDING"&&same(n.source_inverse,newNode.inverse)&&same(n.historical_source,newNode.prior_source)&&same(n.current_boundary,input.adoption34));
    ck(q+"API_pin_or_own_pending",n.module===row.module?n.author_API===null:same(n.author_API,newNode.API));
   }else ck(q+"literal_base_authority",same(n,baseNode));
   if(n.object){const pr=providers.get(n.module);ck(q+"actual_source_object",!!pr&&same(n.source,pin(pr.source))&&same(n.object,pin(pr.object)));}
  }
  const num=mods.filter(x=>x.object!==null).length;
  ck(p+"closure.counts",num===55&&mods.length===[60,61,62][row.index-4]&&cl.counts.modules===mods.length&&cl.counts.qualified_artifact_rows===55&&cl.counts.pending_parent_sources===mods.length-56&&cl.counts.own_source===1);
  ck(p+"actual_uninvoked_prior",adoption.uninvoked.some(x=>x.module===row.module&&same(x.source,row.prior_source))&&!context.excluded_source_ids.includes(row.prior_source.git_blob)&&!context.excluded_source_ids.includes(row.source.git_blob));
  ck(p+"selection.unchanged_scope",a.selection_scope.source_index===row.index&&a.selection_scope.current_source_bytes_for_all19===232310&&a.selection_scope.current_driver_bytes_for_all19===99038&&a.selection_scope.public_types_for_all19===75&&a.selection_scope.audits_for_all19===61);
  ck(p+"execution.none",Object.values(a.execution).every(v=>v===false||v===0));
  ck(p+"fresh_peer_pending",a.independent_source_review.status==="CURRENT_THREE_SOURCE_DELTA_AND_API_PEER_PENDING"&&same(a.independent_source_review.fresh_source,row.source)&&same(a.independent_source_review.driver,row.driver));
 }
 return{schema:"P196_GUARD35_THREE_PREVENTIVE_CAST_API_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:{source:0,driver:0,native:0,endpoint:0,ref:0}};
}
