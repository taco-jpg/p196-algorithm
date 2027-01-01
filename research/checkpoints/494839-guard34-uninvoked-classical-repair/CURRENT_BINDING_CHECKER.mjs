export const verifyCurrentBinding = function(x,hash,canonical){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>canonical(a)===canonical(b);
 add("actual58-count",x.providers.providers.length===58&&x.providers.counts.providers===58);
 add("actual58-object-byte-total",x.providers.providers.reduce((s,r)=>s+r.object.bytes,0)===38653904);
 add("actual34-four-admissions",x.adoption.source_and_type_admissions.length===4&&x.adoption.findings.length===0);
 add("actual34-fourteen-uninvoked",x.adoption.uninvoked.length===14);
 add("current960-status-and-count",x.context.status==="CURRENT_AFTER_COMPLETE_ORIGINAL34_PARTITION"&&x.context.count===960&&x.context.excluded_source_ids.length===960);
 for(const r of x.subjects){
  const A=r.api,C=r.closure,K=r.contracts,D=r.driver,S=r.source,prior=r.priorAPI,tag=A.subject.module+":";
  add(tag+"whole-source-api",A.whole_source_utf8===S&&eq(A.subject.source,hash(S)));
  add(tag+"whole-driver-api",(A.complete_public_type_driver.whole_utf8??A.complete_public_type_driver.text)===D&&eq(A.subject.driver,hash(D)));
  add(tag+"unchanged-driver",eq(A.subject.driver,prior.subject.driver));
  add(tag+"decl-and-type-counts",A.own_declarations.length===prior.own_declarations.length&&A.public_types.length===prior.public_types.length);
  add(tag+"literal-audit-order",eq(A.ordered_audits,prior.ordered_audits));
  add(tag+"public-type-order",eq(A.public_type_order,prior.public_type_order));
  add(tag+"current-source-fresh",!x.context.excluded_source_ids.includes(A.subject.source.git_blob));
  add(tag+"old-source-actually-uninvoked",x.adoption.uninvoked.some(u=>u.module===A.subject.module&&u.source.git_blob===r.oldSource.git_blob));
  for(let i=0;i<A.own_declarations.length;i++){
   const d=A.own_declarations[i],p=prior.own_declarations[i];
   add(tag+d.name+":owner-and-complete-extent",eq(d.source,A.subject.source)&&S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
   add(tag+d.name+":literal-full-header-and-type",d.full_header===p.full_header&&d.full_type===p.full_type);
   add(tag+d.name+":declaration-and-header-hash",eq(hash(d.full_declaration),d.declaration_identity)&&eq(hash(d.full_header),d.header_identity));
  }
  for(let i=0;i<A.public_types.length;i++){
   const t=A.public_types[i],p=prior.public_types[i],h=t.full_header??t.complete_source_header,e=t.full_imported_example??t.complete_imported_example,st=t.source_start_utf16??t.source_declaration_start_utf16,en=t.source_end_utf16??t.source_declaration_end_utf16;
   const d=A.own_declarations.find(d=>d.name===(t.name??t.declaration_name));
   add(tag+"type"+i+":current-owner-offset",eq(t.source,A.subject.source)&&st===d.source_start_utf16&&en===d.source_end_utf16&&h===d.full_header);
   add(tag+"type"+i+":literal-type-example",h===(p.full_header??p.complete_source_header)&&e===(p.full_imported_example??p.complete_imported_example));
   add(tag+"type"+i+":driver-example-extent",D.slice(t.driver_start_utf16??t.driver_example_start_utf16,t.driver_end_utf16??t.driver_example_end_utf16)===e);
  }
  add(tag+"complete-contract-count",K.count===K.contracts.length&&K.count===A.direct_defining_contracts.count);
  for(const c of K.contracts){
   const owner=x.ownerSources[c.module],row=C.modules.find(v=>v.module===c.module);
   add(tag+c.qualified_name+":current-owner-complete-span",eq(c.source,hash(owner))&&owner.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
   add(tag+c.qualified_name+":header-hash-and-preserved-type",c.full_declaration.startsWith(c.full_header)&&eq(hash(c.full_header),c.header_identity)&&eq(hash(c.full_declaration),c.declaration_identity));
   add(tag+c.qualified_name+":cone-source-join",eq(c.source,row.source));
  }
  const names=C.modules.map(v=>v.module),order=C.topological_order;
  add(tag+"unique-complete-cone",new Set(names).size===names.length&&eq([...names].sort(),[...order].sort())&&C.root===A.subject.module);
  add(tag+"exact-cone-counts",C.counts.modules===names.length&&C.counts.qualified_providers===C.modules.filter(v=>v.object).length&&C.counts.pending_parent_sources===C.modules.filter(v=>!v.object).length-1);
  for(const row of C.modules){
   const qp=row.qualification,base=x.originalGraph.modules.find(v=>v.module===row.module);
   if(row.object){const p=x.providers.providers[qp.path[1]];add(tag+row.module+":qualified-original-pair-and-imports",p.module===row.module&&eq(p.source,row.source)&&eq(p.object,row.object)&&eq(p.imports,row.imports));}
   else{add(tag+row.module+":pending-source-no-object-credit",row.object===null&&row.status!=="EXISTING_ACTUAL_PROVIDER_SCOPE_UNCHANGED"&&eq(row.imports,base.imports));}
   for(const m of row.imports||[])if(m.startsWith("P196."))add(tag+row.module+"->"+m+":dependency-before-consumer",names.includes(m)&&order.indexOf(m)<order.indexOf(row.module));
  }
  add(tag+"derived-edges-exact",eq(C.edges,C.modules.flatMap(r=>(r.imports||[]).filter(m=>m.startsWith("P196.")).map(m=>({from:r.module,to:m})))));
  add(tag+"closed-api-contract-and-cone",eq(A.direct_defining_contracts.contracts,K.contracts)&&eq(A.complete_source_closure.modules,C.modules));
 }
 return {schema:"P196_GUARD34_BY_CONTRA_CURRENT_API_BINDING_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows};
};
