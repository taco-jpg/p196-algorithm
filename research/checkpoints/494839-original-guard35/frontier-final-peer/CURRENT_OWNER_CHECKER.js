function checkGuard35FinalRootOwnership(input,read){
 const checks=[],norm=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]))):v,same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),ck=(id,ok)=>checks.push({id,ok:!!ok}),doc=p=>JSON.parse(read(p.git_blob)),at=(o,p)=>p.reduce((v,k)=>v?.[k],o);
 const oldG=doc(input.old_graph),g=doc(input.graph),oldT=doc(input.old_targets),t=doc(input.targets),own=doc(input.owner),context=doc(input.current960),byModule=new Map(input.subjects.map(x=>[x.module,x])),byIndex=new Map(input.subjects.map(x=>[x.index,x]));
 ck("graph.fixed_topology",same(g.topological_order,oldG.topological_order)&&g.modules.length===77);
 ck("graph.prior_link",same(g.prior_graph,input.old_graph));
 ck("graph.only_source_count",same({...g.counts,source_bytes:232165},oldG.counts)&&g.counts.source_bytes===232310);
 for(const key of ["schema","status","adoption34","current960","prior58","scope"])ck("graph.literal."+key,same(g[key],oldG[key]));
 for(const [i,n]of g.modules.entries()){
  const prior=oldG.modules[i],fresh=byModule.get(n.module),q="graph."+n.module+".";
  if(!fresh)ck(q+"literal_row",same(n,prior));
  else{
   ck(q+"current_source_API_peer",same(n.source,fresh.source)&&same(n.author_API,fresh.API)&&same(n.current_source_peer,fresh.peer)&&same(n.prior_source,fresh.prior_source));
   const remove=o=>Object.fromEntries(Object.entries(o).filter(([k])=>!["source","status","author_API","current_source_peer","prior_source"].includes(k)));
   ck(q+"only_allowed_fields",same(remove(n),remove(prior))&&n.object===null);
  }
 }
 ck("targets.same_order",same(t.map(r=>r.module),oldT.map(r=>r.module))&&t.length===19);
 for(const [i,r]of t.entries()){
  const prior=oldT[i],fresh=byIndex.get(i),q="target."+i+".";
  if(!fresh)ck(q+"literal_row",same(r,prior));
  else{
   ck(q+"source_API_peer",same(r.source,fresh.source)&&same(r.driver,fresh.driver)&&same(r.API,fresh.API)&&same(r.peer,fresh.peer)&&same(r.prior_source,fresh.prior_source));
   ck(q+"types_audits_imports_literal",r.public_types===prior.public_types&&same(r.ordered_audits,prior.ordered_audits)&&same(r.imports,prior.imports));
   const p=doc(r.peer),a=doc(r.API);
   ck(q+"source_peer_locator",same(at(p,r.source_authority_binding.peer_source_path),r.source)&&p.status===r.source_authority_binding.peer_status&&same(at(a,r.source_authority_binding.api_source_path),r.source));
   ck(q+"driver_peer_locator",same(at(p,r.driver_authority.peer_driver_path),r.driver)&&same(r.driver_authority.independent_peer,r.peer)&&same(r.driver_authority.api,r.API)&&same(at(a,r.driver_authority.api_driver_path),r.driver));
  }
  ck(q+"fresh_under960",!context.excluded_source_ids.includes(r.source.git_blob));
 }
 ck("targets.sums",t.reduce((n,r)=>n+r.source.bytes,0)===232310&&t.reduce((n,r)=>n+r.driver.bytes,0)===99038&&t.reduce((n,r)=>n+r.public_types,0)===75&&t.reduce((n,r)=>n+r.ordered_audits.length,0)===61);
 ck("owner.current_refs",same(own.current_graph,input.graph)&&same(own.selected_targets,input.targets)&&same(own.current960,input.current960)&&same(own.prior_owner_qualification,input.old_owner));
 ck("owner.counts",same(own.counts,g.counts));
 ck("owner.source_peer",same(own.consolidated_cast_update.peer,input.joint_peer)&&same(own.consolidated_cast_update.changed_indices,[4,5,6]));
 ck("owner.no_native",own.native_execution===false||own.native_execution===0);
 return{schema:"P196_GUARD35_DISTINCT_FINAL_OWNER_REBIND_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:0};
}
