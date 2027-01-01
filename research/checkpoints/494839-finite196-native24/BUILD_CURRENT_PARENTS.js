function buildNative24CurrentParentQualification(d,H){
 const equal=H.equal,at=(o,p)=>p.reduce((v,k)=>v[k],o),must=(v,m)=>{if(!v)throw Error(m)};
 const prior=d.actual163.data.providers,byPrior=new Map(prior.map((r,i)=>[r.module,{r,i}])),selected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),all=new Set(),roots=[];
 must(prior.length===163&&d.current1080.data.count===1080,"Exact current authority");
 const successor=d.parent_successor,q=successor.data,primitive=selected.get("P196.OriginalMotifPrimitiveTwoObstruction"),growth=selected.get("P196.OriginalMotifTwoCellGrowth"),overrides=[];
 must(equal(H.textPin(successor.raw),successor.pin),"Whole exact additive parent-successor bytes");
 must(q.status==="CURRENT_SOURCE_TYPE_PEER_CLOSED_SUBJECT_EXPLICIT_UNINVOKED"&&equal(q.findings,[])&&equal(q.subject.source,primitive.source.pin)&&equal(q.subject.driver,primitive.driver.pin)&&equal(q.subject.API,primitive.API.pin),"Exact unchanged Primitive subject and parent qualification");
 must(equal(q.retained_whole_subject_peer,primitive.peer.pin)&&equal(q.retained_closure_snapshot,d.closures[primitive.key].pin),"Historical complete peer and closure retained");
 for(const [k,pin]of [["source",growth.source.pin],["driver",growth.driver.pin],["API",growth.API.pin],["peer",growth.peer.pin]])must(equal(q.local_parent[k],pin),"Exact selected parent "+k);
 must(equal(H.textPin(q.local_parent.whole_source_utf8),growth.source.pin),"Whole repaired parent source");
 must(q.used_imported_contract_successors.length===1,"One exact imported endpoint successor");
 for(const x of q.used_imported_contract_successors){const a=x.old_contract,b=x.current_contract;must(a.source.git_blob==="2151affd8d3aab0393bd4a2a0f0189010e9ea305"&&equal(b.source,growth.source.pin)&&a.full_header===b.full_header&&a.full_declaration===b.full_declaration&&equal(H.textPin(b.full_header),b.header_identity)&&equal(H.textPin(b.full_declaration),b.declaration_identity)&&growth.source.raw.slice(b.source_start_utf16,b.source_end_utf16)===b.full_declaration,"Literal complete used endpoint under exact new owner");must(equal(x.current_owner_API,growth.API.pin)&&equal(x.current_owner_peer,growth.peer.pin),"Closed current endpoint owner");}
 must(equal(q.current_authority.providers,d.actual162.pin)&&q.retained_qualified_scopes.length===40,"Forty unchanged exact historical162 ancestor scopes");
 for(const x of q.retained_qualified_scopes){const p=byPrior.get(x.module);must(p&&equal(x.complete_original_scope,p.r)&&equal(x.source,p.r.source)&&equal(x.object,p.r.object),"Whole retained scope "+x.module);}
 function currentNode(n,t,c){
  if(t!==primitive||n.module!==growth.API.data.subject.module)return n;
  must(equal(c.pin,q.retained_closure_snapshot)&&n.source.git_blob==="2151affd8d3aab0393bd4a2a0f0189010e9ea305","Only exact historical TwoCell parent node");
  overrides.push({consumer:t.API.data.subject.module,module:n.module,historical_source:n.source,current_source:growth.source.pin,current_API:growth.API.pin,current_peer:growth.peer.pin,qualification:successor.pin});
  return{...n,source:growth.source.pin};
 }

 for(const t of d.targets){
  must(["SUBJECT","TOP_LEVEL"].includes(t.peer_identity_layout),"Explicit peer identity layout");
  const ps=t.peer_identity_layout==="TOP_LEVEL"?t.peer.data:t.peer.data.subject;
  must(t.peer&&["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(t.peer.data.status)&&equal(ps.source,t.source.pin)&&equal(ps.driver,t.driver.pin)&&equal(ps.API,t.API.pin)&&equal(at(t.peer.data,t.peer_findings_check.path),t.peer_findings_check.expected),"Final closed whole source/type peer");
  const c=d.closures[t.key],cone=at(c.data,t.closure_nodes_path).map(n=>currentNode(n,t,c));
  for(const n of cone){
   const own=selected.get(n.module),p=byPrior.get(n.module);must(own||p,"Closed exact current dependency "+n.module);
   const source=own?own.source.pin:p.r.source,imports=own?[...own.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)):p.r.imports;
   must(equal(n.source,source)&&equal(n.imports,imports),"Current exact source/import owner "+n.module);
   if(!own&&n.object)must(equal(n.object,p.r.object),"Exact retained qualified object "+n.module);all.add(n.module);
  }
  roots.push({module:t.API.data.subject.module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,historical_API_closure:c.pin,full_current_source_cone:cone.map(n=>n.module)});
 }
 must(overrides.length===1,"Exactly one explicit historical parent source is rebound");
 const nodes=[...all].sort().map(module=>{
  const t=selected.get(module);
  if(t)return{module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,imports:[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),status:"SELECTED_FRESH_SOURCE_DISTINCT_PEER_CLOSED_NATIVE_PENDING",object:null};
  const {r,i}=byPrior.get(module);
  return{module,source:r.source,object:r.object,imports:r.imports,status:"EXACT_CURRENT163_QUALIFIED_PROVIDER",qualification:{document:d.actual163.pin,path:["providers",i]},original_scope_fields:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>[k,r[k]])),scope:"Complete original provider row remains authoritative at its exact locator; no source/type scope is enlarged."};
 });
 return{schema:"P196_NATIVE24_CURRENT_QUALIFIED_SOURCE_OWNER_JOIN_V1",status:"COMPLETE_EXACT_CURRENT163_PLUS_SELECTED_FRESH_SOURCE_CLOSURE",authority:{providers:d.actual163.pin,current:d.current1080.pin,adoption:d.native23_adoption.pin,ratification:d.native23_ratification.pin,publication_checkpoint:d.authority_checkpoint},roots,nodes,parent_successor:successor.pin,historical_owner_overrides:overrides,counts:{project_modules:nodes.length,qualified:nodes.filter(n=>n.object!==null).length,selected_fresh:nodes.filter(n=>n.object===null).length},qualification:"Original API snapshots and closure texts remain unchanged. Exact current owners are joined to actual163; selected sources remain native pending. Held BaseSafety's distinct source/type origins are preserved by its whole row.",native_invocations:0,provider_recompilations:0,source_edits:0};
}