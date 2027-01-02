function buildNative32CurrentParentQualification(d,H){
 const equal=H.equal,at=(o,p)=>p.reduce((v,k)=>v[k],o),must=(v,m)=>{if(!v)throw Error(m)};
 const prior=d.actual189.data.providers,byPrior=new Map(prior.map((r,i)=>[r.module,{r,i}])),selected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),all=new Set(),roots=[];
 must(prior.length===189&&d.current1119.data.count===1119,"Exact current189/current1119 authority");
 must(typeof d.authority_checkpoint==="string"&&/^[0-9a-f]{40}$/.test(d.authority_checkpoint),"Actual physical authority checkpoint required");
 must(d.targets.length===6&&selected.size===6,"Exactly six selected source identities");
 must(equal(prior.slice(0,185),d.actual185.data.providers),"All first185 complete qualified provider rows remain literal");
 for(const t of d.targets){
  must(["SUBJECT","TOP_LEVEL"].includes(t.peer_identity_layout),"Explicit peer identity layout");
  const ps=t.peer_identity_layout==="TOP_LEVEL"?t.peer.data:t.peer.data.subject;
  must(t.peer&&["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(t.peer.data.status)&&equal(ps.source,t.source.pin)&&equal(ps.driver,t.driver.pin)&&equal(ps.API,t.API.pin)&&equal(at(t.peer.data,t.peer_findings_check.path),t.peer_findings_check.expected),"Final closed whole source/type peer");
  const c=d.closures[t.key],cone=at(c.data,t.closure_nodes_path);
  must(equal(H.textPin(c.raw),c.pin),"Whole current closure bytes");
  must(equal(c.pin,t.API.data.dependency_closure.document),"Each unchanged API closure is exact");
  for(const n of cone){
   const own=selected.get(n.module),p=byPrior.get(n.module);must(own||p,"Closed exact current dependency "+n.module);
   const source=own?own.source.pin:p.r.source,imports=own?[...own.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)):p.r.imports;
   must(equal(n.source,source),"Exact immutable current supplier source "+n.module);
   must(equal(n.imports,imports),"Current exact imported module owner "+n.module);
   if(!own&&n.object)must(equal(n.object,p.r.object),"Exact retained qualified object "+n.module);all.add(n.module);
  }
  roots.push({module:t.API.data.subject.module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,historical_API_closure:t.API.data.dependency_closure.document,complete_current_closure:c.pin,closure_qualification:null,full_current_source_cone:cone.map(n=>n.module)});
 }

 for(const w of d.current_qualifications||[]){
  must(equal(H.textPin(w.raw),w.pin),"Whole additive current qualification");
  const q=w.data,t=d.targets.find(x=>x.API.data.subject.module===q.subject.module);
  must(t&&equal(q.subject.source,t.source.pin)&&equal(q.subject.driver,t.driver.pin)&&equal(q.subject.API,t.API.pin)&&equal(q.preserved_API,t.API.pin)&&equal(q.preserved_peer,t.peer.pin),"Exact unchanged current qualification subject");
  must(equal(q.current_authority,{providers:d.actual189.pin,current:d.current1119.pin,adoption:d.native31_adoption.pin,ratification:d.native31_ratification.pin})&&equal(q.findings,[])&&q.source_changes===0&&q.driver_changes===0&&q.API_changes===0&&q.native_invocations===0,"Exact actual189 additive authority and unchanged source scope");
  for(const row of q.qualified_imports){const p=byPrior.get(row.module);must(p&&equal(row.authority,d.actual189.pin)&&row.path==="providers["+p.i+"]"&&equal(row.source,p.r.source)&&equal(row.object,p.r.object),"Exact qualified additive supplier "+row.module);}
  const donor=q.literal_donor,path=/^providers\[(\d+)\]$/.exec(donor.path);
  must(path&&equal(donor.authority,d.actual189.pin)&&equal(donor.provider_record,prior[Number(path[1])]),"Literal qualified donor row");
 }
 const nodes=[...all].sort().map(module=>{
  const t=selected.get(module);
  if(t)return{module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,imports:[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),status:"SELECTED_FRESH_SOURCE_DISTINCT_PEER_CLOSED_NATIVE_PENDING",object:null};
  const {r,i}=byPrior.get(module);
  return{module,source:r.source,object:r.object,imports:r.imports,status:"EXACT_CURRENT189_QUALIFIED_PROVIDER",qualification:{document:d.actual189.pin,path:["providers",i]},original_scope_fields:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>[k,r[k]])),scope:"Complete original provider row remains authoritative at its exact locator; no source/type scope is enlarged."};
 });
 must(nodes.filter(n=>n.object===null).length===6,"Six fresh roots remain source-only");
 return{schema:"P196_NATIVE32_CURRENT_QUALIFIED_SOURCE_OWNER_JOIN_V1",status:"COMPLETE_EXACT_CURRENT189_PLUS_SELECTED_FRESH_SOURCE_CLOSURE",authority:{providers:d.actual189.pin,current:d.current1119.pin,adoption:d.native31_adoption.pin,ratification:d.native31_ratification.pin,publication_checkpoint:d.authority_checkpoint},roots,nodes,closure_qualifications:(d.current_qualifications||[]).map(w=>w.pin),historical_owner_overrides:[],counts:{project_modules:nodes.length,qualified:nodes.filter(n=>n.object!==null).length,selected_fresh:nodes.filter(n=>n.object===null).length},qualification:"All original API snapshots and complete closure texts remain unchanged. Every imported source and import list resolves exactly against actual189 or one of the six selected, independently reviewed fresh sources. All first185 whole provider rows remain literal. Native31 admitted StrictRightResource and both BirthSign parents; they are reused only as qualified objects. LongCapEscape precedes LongCapReturned; Countersegments precedes PeelObstruction. Held BaseSafety's distinct source/type origins remain in its unchanged complete provider row.",native_invocations:0,provider_recompilations:0,source_edits:0};
}
