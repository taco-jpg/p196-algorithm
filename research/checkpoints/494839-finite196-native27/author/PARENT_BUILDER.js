function buildNative27CurrentParentQualification(d,H){
 const equal=H.equal,at=(o,p)=>p.reduce((v,k)=>v[k],o),must=(v,m)=>{if(!v)throw Error(m)};
 const prior=d.actual168.data.providers,byPrior=new Map(prior.map((r,i)=>[r.module,{r,i}])),selected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),all=new Set(),roots=[];
 must(prior.length===168&&d.current1089.data.count===1089,"Exact current authority");
 const overrides=[];

 for(const t of d.targets){
  must(["SUBJECT","TOP_LEVEL"].includes(t.peer_identity_layout),"Explicit peer identity layout");
  const ps=t.peer_identity_layout==="TOP_LEVEL"?t.peer.data:t.peer.data.subject;
  must(t.peer&&["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(t.peer.data.status)&&equal(ps.source,t.source.pin)&&equal(ps.driver,t.driver.pin)&&equal(ps.API,t.API.pin)&&equal(at(t.peer.data,t.peer_findings_check.path),t.peer_findings_check.expected),"Final closed whole source/type peer");
  const c=d.closures[t.key],cone=at(c.data,t.closure_nodes_path);
  for(const n of cone){
   const own=selected.get(n.module),p=byPrior.get(n.module);must(own||p,"Closed exact current dependency "+n.module);
   const source=own?own.source.pin:p.r.source,imports=own?[...own.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)):p.r.imports;
   must(equal(n.source,source)&&equal(n.imports,imports),"Current exact source/import owner "+n.module);
   if(!own&&n.object)must(equal(n.object,p.r.object),"Exact retained qualified object "+n.module);all.add(n.module);
  }
  roots.push({module:t.API.data.subject.module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,historical_API_closure:c.pin,full_current_source_cone:cone.map(n=>n.module)});
 }
 must(overrides.length===0,"Every current owner is already exact; no historical source override");
 const nodes=[...all].sort().map(module=>{
  const t=selected.get(module);
  if(t)return{module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,imports:[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),status:"SELECTED_FRESH_SOURCE_DISTINCT_PEER_CLOSED_NATIVE_PENDING",object:null};
  const {r,i}=byPrior.get(module);
  return{module,source:r.source,object:r.object,imports:r.imports,status:"EXACT_CURRENT168_QUALIFIED_PROVIDER",qualification:{document:d.actual168.pin,path:["providers",i]},original_scope_fields:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>[k,r[k]])),scope:"Complete original provider row remains authoritative at its exact locator; no source/type scope is enlarged."};
 });
 return{schema:"P196_NATIVE27_CURRENT_QUALIFIED_SOURCE_OWNER_JOIN_V1",status:"COMPLETE_EXACT_CURRENT168_PLUS_SELECTED_FRESH_SOURCE_CLOSURE",authority:{providers:d.actual168.pin,current:d.current1089.pin,adoption:d.native26_adoption.pin,ratification:d.native26_ratification.pin,publication_checkpoint:d.authority_checkpoint},roots,nodes,parent_successor:null,historical_owner_overrides:overrides,counts:{project_modules:nodes.length,qualified:nodes.filter(n=>n.object!==null).length,selected_fresh:nodes.filter(n=>n.object===null).length},qualification:"Original API snapshots and closure texts remain unchanged. Exact current owners are joined to actual168; selected sources remain native pending. Held BaseSafety's distinct source/type origins are preserved by its whole row.",native_invocations:0,provider_recompilations:0,source_edits:0};
}