export const verifyFinalBoundary = function(x,canonical){
 const rows=[],eq=(a,b)=>canonical(a)===canonical(b),pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const add=(name,pass,detail)=>rows.push({name,pass:!!pass,...(!pass?{detail}:{})});
 const old=x.oldClosure,cur=x.currentClosure,p=x.parentClosure,g=x.currentGraph,api=x.parentAPI,pp=x.parentPeer;
 add("adoption.zero_admissions",x.adoption.status==="VERIFIED_ORIGINAL_PARTITION_ZERO_SOURCE_OR_TYPE_ADMISSIONS"&&x.adoption.source_and_type_admissions.length===0);
 add("adoption.partition",x.adoption.rejected_sources.length===2&&x.adoption.uninvoked.length===12);
 add("adoption.providers_unchanged",x.adoption.original_pool_unchanged===true&&x.adoption.original_provider_count===54&&x.adoption.provider_count_after_admission===54&&x.adoption.new_original_object_bytes===0);
 add("context.current955",x.context.count===955&&x.context.excluded_source_ids.length===955&&new Set(x.context.excluded_source_ids).size===955);
 add("context.exact_two_consumed",x.context.entered_guard33_count===2&&eq(x.context.entered_guard33.map(r=>typeof r==="string"?r:r.source?.git_blob??r.source_id).sort(),["bd1a06e0a2f86fadf7fe0e1e3bef18bf79d63fd9","913b5d54dfd46b01336dd6d8f87e377c71264c57"].sort()));
 add("context.adoption_pin",pinEq(x.context.guard33_adoption,cur.latest_original33_boundary.adoption));
 add("current_graph.prior54",g.counts.qualified_providers===54&&g.counts.provider_object_bytes===37465576);
 add("parent.peer_subject",pinEq(pp.subject.source,api.subject.source)&&pinEq(pp.subject.driver,api.subject.driver)&&pinEq(pp.subject.API,cur.parent_API_qualification.API));
 add("parent.peer_closed_pending",pp.status==="CLOSED_CURRENT_COMPLETE_SOURCE_DRIVER_API_AND_CLOSURE_NATIVE_PENDING"&&pp.findings.length===0);
 add("parent.module_counts",p.modules.length===70&&p.counts.qualified_providers===54&&p.counts.pending_parent_sources===15&&p.counts.own_uncompiled===1);
 add("closure.own_counts",cur.modules.length===71&&cur.modules.filter(r=>r.object).length===54&&cur.modules.filter(r=>!r.object&&r.module!==cur.root).length===16);
 add("closure.own_source_identity",pinEq(cur.modules.find(r=>r.module===cur.root).source,x.sourcePin));
 add("closure.original54_rows_literal",eq(old.modules.filter(r=>r.object),cur.modules.filter(r=>r.object)));
 add("closure.topology_literal",eq(old.topological_order,cur.topological_order)&&eq(old.edges,cur.edges)&&eq(old.standard_imports,cur.standard_imports));
 const cm=new Map(cur.modules.map(r=>[r.module,r]));
 for(const r of p.modules){const t=cm.get(r.module);add("parent_union."+r.module,t&&pinEq(r.source,t.source)&&eq(r.imports,t.imports)&&eq(r.object??null,t.object??null));}
 for(const r of cur.modules.filter(r=>!r.object&&r.module!==cur.root)){const q=g.modules.find(z=>z.module===r.module);add("pending_current."+r.module,q&&pinEq(q.source,r.source)&&eq(q.imports,r.imports)&&r.object===null&&!x.context.excluded_source_ids.includes(r.source.git_blob));}
 add("contracts.count_literal",x.oldContracts.length===52&&x.currentContracts.length===52);
 for(let i=0;i<x.currentContracts.length;i++){
  const c=x.currentContracts[i],prev=x.oldContracts[i];
  if(c.module!==api.subject.module)continue;
  const j=api.own_declarations.findIndex(d=>d.name===c.name),d=api.own_declarations[j];
  add("contract_API."+c.name,pinEq(c.source,api.subject.source)&&c.full_declaration===d.full_declaration&&c.full_header===d.full_header&&c.source_start_utf16===d.source_start_utf16&&c.source_end_utf16===d.source_end_utf16&&eq(c.authority_reference.path,["own_declarations",j]));
  add("contract_body_literal."+c.name,c.full_declaration===prev.full_declaration&&c.full_header===prev.full_header);
 }
 add("contracts.other50_literal",eq(x.oldContracts.filter(c=>c.module!==api.subject.module),x.currentContracts.filter(c=>c.module!==api.subject.module)));
 add("scope.no_native_credit",cur.parent_API_qualification.native_admission===false&&cur.modules.filter(r=>!r.object).every(r=>r.object===null));
 add("scope.outside_provisional34",cm.get(cur.root).status==="OWN_SOURCE_ONLY_UNCOMPILED_OUTSIDE_PROVISIONAL_GUARD34");
 return {schema:"P196_ACTUAL_NONDEPLETING_TAIL_FINAL_PARENT_BOUNDARY_JOIN_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows,execution:{source:0,driver:0,provider:0,compiler:0,native:0,original_endpoint:0,refs:0,pure_JS_data_join:true}};
};
