function buildNative30CurrentParentQualification(d,H){
 const equal=H.equal,at=(o,p)=>p.reduce((v,k)=>v[k],o),must=(v,m)=>{if(!v)throw Error(m)};
 const prior=d.actual180.data.providers,byPrior=new Map(prior.map((r,i)=>[r.module,{r,i}])),selected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),all=new Set(),roots=[];
 must(prior.length===180&&d.current1108.data.count===1108,"Exact current authority");
 const overrides=[];
 const f=d.flatdebt_parent_join.data;
 const flat=selected.get("P196.OriginalMotifScalarFlatDebt"),growth=selected.get("P196.OriginalMotifScalarGrowthDebt");
 must(equal(H.textPin(d.flatdebt_parent_join.raw),d.flatdebt_parent_join.pin),"Whole exact current FlatDebt parent qualification");
 must(flat&&growth&&equal([f.subject.source,f.subject.driver,f.subject.API,f.subject.closed_source_type_API_peer],
      [flat.source.pin,flat.driver.pin,flat.API.pin,flat.peer.pin])&&
      equal([f.current_parent.source,f.current_parent.driver,f.current_parent.API,f.current_parent.closure,f.current_parent.closed_source_type_API_peer],
      [growth.source.pin,growth.driver.pin,growth.API.pin,d.closures[growth.key].pin,growth.peer.pin]),"Exact unchanged FlatDebt consumer and current repaired GrowthDebt parent");
 must(equal(f.current_authority,{providers:d.actual180.pin,current:d.current1108.pin,adoption:d.native29_adoption.pin,ratification:d.native29_ratification.pin}),"Exact current180 parent-join authority");
 must(f.current_parent.module==="P196.OriginalMotifScalarGrowthDebt"&&growth.source.pin.git_blob==="dad09b674cc4c9ebd9b60251b871879f899015b6"&&flat.source.pin.git_blob==="ce0747f45823585b762f66f67fe0fa60e849d3e5","Fixed original consumer and measured repaired parent identities");
 must(f.static_checks.findings.length===0&&f.current_contract_owners.length===1,"Closed exact imported GrowthDebt contract qualification");
 for(const x of f.current_contract_owners)must(equal(x.source,growth.source.pin)&&growth.source.raw.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration&&equal(H.textPin(x.full_declaration),x.declaration_identity)&&equal(H.textPin(x.full_header),x.header_identity),"Exact whole defining imported contract owner and extent");
 for(const x of f.current_literal_donor_extents)must(equal(x.current_donor_source,growth.source.pin)&&growth.source.raw.slice(x.current_donor_extent.source_start_utf16,x.current_donor_extent.source_end_utf16)===x.current_donor_extent.full_declaration&&flat.source.raw.slice(x.consumer_extent.source_start_utf16,x.consumer_extent.source_end_utf16)===x.consumer_extent.full_declaration&&x.whole_declaration_literal===true&&x.current_donor_extent.full_declaration===x.consumer_extent.full_declaration,"Exact preserved literal donor "+x.name);
 for(const x of f.qualified_imports){const old=byPrior.get(x.module);must(!!old&&equal(x.source,old.r.source)&&equal(x.object,old.r.object)&&equal(x.authority,d.actual180.pin)&&x.path==="providers["+old.i+"]"&&x.historical_scope_retained===true,"Exact qualified supplier scope "+x.module);}

 for(const t of d.targets){
  must(["SUBJECT","TOP_LEVEL"].includes(t.peer_identity_layout),"Explicit peer identity layout");
  const ps=t.peer_identity_layout==="TOP_LEVEL"?t.peer.data:t.peer.data.subject;
  must(t.peer&&["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(t.peer.data.status)&&equal(ps.source,t.source.pin)&&equal(ps.driver,t.driver.pin)&&equal(ps.API,t.API.pin)&&equal(at(t.peer.data,t.peer_findings_check.path),t.peer_findings_check.expected),"Final closed whole source/type peer");
  const c=d.closures[t.key],cone=at(c.data,t.closure_nodes_path);
  for(const n of cone){
   const own=selected.get(n.module),p=byPrior.get(n.module);must(own||p,"Closed exact current dependency "+n.module);
   const source=own?own.source.pin:p.r.source,imports=own?[...own.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)):p.r.imports;
   if(!equal(n.source,source)){
    must(t.key==="flat_debt"&&n.module===f.current_parent.module&&equal(n.source,f.historical_parent_snapshot.source)&&own===growth,"Only the exact retained historical FlatDebt parent may resolve additively");
    overrides.push({consumer:t.API.data.subject.module,closure:c.pin,old_owner:n.source,current_owner:source,current_driver:growth.driver.pin,current_API:growth.API.pin,current_peer:growth.peer.pin,parent_qualification:d.flatdebt_parent_join.pin,scope:"Only the complete defining GrowthDebt supplier owner changes; literal own source/types and historical closure remain preserved."});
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
  return{module,source:r.source,object:r.object,imports:r.imports,status:"EXACT_CURRENT180_QUALIFIED_PROVIDER",qualification:{document:d.actual180.pin,path:["providers",i]},original_scope_fields:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>[k,r[k]])),scope:"Complete original provider row remains authoritative at its exact locator; no source/type scope is enlarged."};
 });
 return{schema:"P196_NATIVE30_CURRENT_QUALIFIED_SOURCE_OWNER_JOIN_V1",status:"COMPLETE_EXACT_CURRENT180_PLUS_SELECTED_FRESH_SOURCE_CLOSURE",authority:{providers:d.actual180.pin,current:d.current1108.pin,adoption:d.native29_adoption.pin,ratification:d.native29_ratification.pin,publication_checkpoint:d.authority_checkpoint},roots,nodes,parent_successor:d.flatdebt_parent_join.pin,historical_owner_overrides:overrides,counts:{project_modules:nodes.length,qualified:nodes.filter(n=>n.object!==null).length,selected_fresh:nodes.filter(n=>n.object===null).length},qualification:"Original API snapshots and closure texts remain unchanged. Exact current owners are joined to actual180; the sole historical FlatDebt/GrowthDebt owner is explicitly qualified by the pinned Root successor, while all original API/closure bytes remain literal. Selected sources remain native pending. Held BaseSafety's distinct source/type origins are preserved by its whole row.",native_invocations:0,provider_recompilations:0,source_edits:0};
}