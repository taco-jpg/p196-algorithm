function buildNative29CurrentParentQualification(d,H){
 const equal=H.equal,at=(o,p)=>p.reduce((v,k)=>v[k],o),must=(v,m)=>{if(!v)throw Error(m)};
 const prior=d.actual173.data.providers,byPrior=new Map(prior.map((r,i)=>[r.module,{r,i}])),selected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),all=new Set(),roots=[];
 must(prior.length===173&&d.current1099.data.count===1099,"Exact current authority");
 const overrides=[];
 const f=d.flatdebt_parent_join.data,sa=d.peer_status_adapter.data;
 const flat=selected.get("P196.OriginalMotifScalarFlatDebt"),growth=selected.get("P196.OriginalMotifScalarGrowthDebt");
 must(equal(H.textPin(d.flatdebt_parent_join.raw),d.flatdebt_parent_join.pin)&&
      d.flatdebt_parent_join.pin.git_blob==="4774416fa172bcd19d153d237ab5b8dd33cbf1a6"&&
      equal(H.textPin(d.peer_status_adapter.raw),d.peer_status_adapter.pin)&&
      d.peer_status_adapter.pin.git_blob==="9887281a3804a1502f44075ef29ae992a73d25f3","Exact narrow Root parent and status interface qualifications");
 must(flat&&growth&&equal([f.subject.source,f.subject.driver,f.subject.API,f.subject.closed_source_type_API_peer],
      [flat.source.pin,flat.driver.pin,flat.API.pin,flat.peer.pin])&&
      equal([f.current_parent.source,f.current_parent.driver,f.current_parent.API,f.current_parent.closure],
      [growth.source.pin,growth.driver.pin,growth.API.pin,d.closures[growth.key].pin]),"Exact FlatDebt consumer and repaired GrowthDebt parent");
 must(equal(f.current_authority,{providers:d.actual173.pin,current:d.current1099.pin,adoption:d.native28_adoption.pin,ratification:d.native28_ratification.pin}),"Exact current173 parent-join authority");
 const statusRow=sa.rows.find(r=>r.name==="GROWTH_DEBT");
 must(statusRow&&equal(statusRow.original,f.current_parent.closed_source_type_API_peer)&&equal(statusRow.successor,growth.peer.pin)&&statusRow.only_changed_field==="status"&&statusRow.inverse_literal===true,"Literal source/type peer preserved through status-only interface successor");

 for(const t of d.targets){
  must(["SUBJECT","TOP_LEVEL"].includes(t.peer_identity_layout),"Explicit peer identity layout");
  const ps=t.peer_identity_layout==="TOP_LEVEL"?t.peer.data:t.peer.data.subject;
  must(t.peer&&["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(t.peer.data.status)&&equal(ps.source,t.source.pin)&&equal(ps.driver,t.driver.pin)&&equal(ps.API,t.API.pin)&&equal(at(t.peer.data,t.peer_findings_check.path),t.peer_findings_check.expected),"Final closed whole source/type peer");
  const c=d.closures[t.key],cone=at(c.data,t.closure_nodes_path);
  for(const n of cone){
   const own=selected.get(n.module),p=byPrior.get(n.module);must(own||p,"Closed exact current dependency "+n.module);
   const source=own?own.source.pin:p.r.source,imports=own?[...own.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)):p.r.imports;
   if(!equal(n.source,source)){
    must(t.key==="flatdebt"&&n.module===f.current_parent.module&&equal(n.source,f.historical_parent_snapshot.source)&&own===growth,"Only the exact retained historical FlatDebt parent may resolve additively");
    overrides.push({consumer:t.API.data.subject.module,closure:c.pin,old_owner:n.source,current_owner:source,current_driver:growth.driver.pin,current_API:growth.API.pin,current_peer:growth.peer.pin,parent_qualification:d.flatdebt_parent_join.pin,peer_status_qualification:d.peer_status_adapter.pin,scope:"Only the complete defining GrowthDebt supplier owner changes; literal own source/types and historical closure remain preserved."});
   }
   must(equal(n.imports,imports),"Current exact imported module owner "+n.module);
   if(!own&&n.object)must(equal(n.object,p.r.object),"Exact retained qualified object "+n.module);all.add(n.module);
  }
  roots.push({module:t.API.data.subject.module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,historical_API_closure:c.pin,full_current_source_cone:cone.map(n=>n.module)});
 }
 must(overrides.length===1,"Exactly one explicitly qualified historical FlatDebt parent owner; no other override");
 const nodes=[...all].sort().map(module=>{
  const t=selected.get(module);
  if(t)return{module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,imports:[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),status:"SELECTED_FRESH_SOURCE_DISTINCT_PEER_CLOSED_NATIVE_PENDING",object:null};
  const {r,i}=byPrior.get(module);
  return{module,source:r.source,object:r.object,imports:r.imports,status:"EXACT_CURRENT173_QUALIFIED_PROVIDER",qualification:{document:d.actual173.pin,path:["providers",i]},original_scope_fields:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>[k,r[k]])),scope:"Complete original provider row remains authoritative at its exact locator; no source/type scope is enlarged."};
 });
 return{schema:"P196_NATIVE29_CURRENT_QUALIFIED_SOURCE_OWNER_JOIN_V1",status:"COMPLETE_EXACT_CURRENT173_PLUS_SELECTED_FRESH_SOURCE_CLOSURE",authority:{providers:d.actual173.pin,current:d.current1099.pin,adoption:d.native28_adoption.pin,ratification:d.native28_ratification.pin,publication_checkpoint:d.authority_checkpoint},roots,nodes,parent_successor:d.flatdebt_parent_join.pin,peer_status_successors:d.peer_status_adapter.pin,historical_owner_overrides:overrides,counts:{project_modules:nodes.length,qualified:nodes.filter(n=>n.object!==null).length,selected_fresh:nodes.filter(n=>n.object===null).length},qualification:"Original API snapshots and closure texts remain unchanged. Exact current owners are joined to actual173; the sole historical FlatDebt/GrowthDebt owner is explicitly qualified by the pinned Root successor, while all original API/closure bytes remain literal. Selected sources remain native pending. Held BaseSafety's distinct source/type origins are preserved by its whole row.",native_invocations:0,provider_recompilations:0,source_edits:0};
}