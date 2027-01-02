function buildNative31CurrentParentQualification(d,H){
 const equal=H.equal,at=(o,p)=>p.reduce((v,k)=>v[k],o),must=(v,m)=>{if(!v)throw Error(m)};
 const prior=d.actual185.data.providers,byPrior=new Map(prior.map((r,i)=>[r.module,{r,i}])),selected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),all=new Set(),roots=[];
 must(prior.length===185&&d.current1114.data.count===1114,"Exact current185/current1114 authority");
 must(d.targets.length===5&&selected.size===5,"Exactly five selected source identities");
 const productive=selected.get("P196.OriginalMotifNineProductiveContraction"),q=d.productive_parent_qualification,qd=q.data;
 must(equal(H.textPin(q.raw),q.pin)&&equal([qd.subject.source,qd.subject.driver,qd.subject.API],[productive.source.pin,productive.driver.pin,productive.API.pin]),"Whole exact ProductiveContraction source/type/API authority qualification");
 must(equal(qd.current_authority,{providers:d.actual180.pin,current:d.current1108.pin,adoption:d.native29_adoption.pin,ratification:d.native29_ratification.pin})&&equal(qd.current_closure,d.closures.productive.pin),"Literal historical actual180 qualification and complete current closure");
 must(equal(d.actual185.data.providers.slice(0,180),d.actual180.data.providers),"All historical actual180 whole provider rows retained literally");
 const historical=d.historical_closures.productive;
 must(equal(historical.pin,productive.API.data.dependency_closure.document)&&equal(H.textPin(historical.raw),historical.pin),"Original ProductiveContraction API closure retained exactly");
 must(equal(historical.data.nodes.map(n=>({module:n.module,source:n.source,imports:n.imports})),d.closures.productive.data.nodes.map(n=>({module:n.module,source:n.source,imports:n.imports}))),"Current qualification changes no original supplier source or import identity");
 for(const key of ["right_alias","productive"]){
  const t=d.targets.find(x=>x.key===key),w=d.current185_qualifications[key],wq=w.data,cw=d.current185_closures[key];
  must(equal(H.textPin(w.raw),w.pin)&&equal(H.textPin(cw.raw),cw.pin),"Whole exact current185 supplier qualification "+key);
  must(equal([wq.subject.source,wq.subject.driver,wq.subject.API,wq.subject.peer],[t.source.pin,t.driver.pin,t.API.pin,t.peer.pin]),"Exact current185 source/driver/API/peer subject "+key);
  must(equal(wq.current_authority,{providers:d.actual185.pin,current:d.current1114.pin,adoption:d.native30_adoption.pin,ratification:d.native30_ratification.pin})&&equal(wq.current_closure,cw.pin)&&equal(wq.prior_current180_closure,d.closures[key].pin),"Exact current185 and retained180 closure pins "+key);
  must(wq.retained_source_API_driver===true&&equal(wq.counts,{qualified_imports:key==="right_alias"?35:43,pending_imports:0,own:1}),"Full unchanged supplier count "+key);
  must(equal(cw.data.nodes.map(n=>({module:n.module,source:n.source,imports:n.imports})),d.closures[key].data.nodes.map(n=>({module:n.module,source:n.source,imports:n.imports}))),"No current185 supplier source or import substitution "+key);
  for(const row of wq.qualified_parent_rows){
   const p=byPrior.get(row.module);
   must(!!p&&equal([row.source,row.object,row.qualification.authority,row.qualification.path,row.qualification.complete_original_scope],[p.r.source,p.r.object,d.actual185.pin,["providers",p.i],p.r]),"Whole literal current185 supplier scope "+key+" "+row.module);
  }
 }
 for(const t of d.targets){
  must(["SUBJECT","TOP_LEVEL"].includes(t.peer_identity_layout),"Explicit peer identity layout");
  const ps=t.peer_identity_layout==="TOP_LEVEL"?t.peer.data:t.peer.data.subject;
  must(t.peer&&["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(t.peer.data.status)&&equal(ps.source,t.source.pin)&&equal(ps.driver,t.driver.pin)&&equal(ps.API,t.API.pin)&&equal(at(t.peer.data,t.peer_findings_check.path),t.peer_findings_check.expected),"Final closed whole source/type peer");
  const c=d.closures[t.key],cone=at(c.data,t.closure_nodes_path);
  must(equal(H.textPin(c.raw),c.pin),"Whole current closure bytes");
  must(t.key==="productive"||equal(c.pin,t.API.data.dependency_closure.document),"Each unchanged API closure is exact");
  for(const n of cone){
   const own=selected.get(n.module),p=byPrior.get(n.module);must(own||p,"Closed exact current dependency "+n.module);
   const source=own?own.source.pin:p.r.source,imports=own?[...own.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)):p.r.imports;
   must(equal(n.source,source),"Exact immutable current supplier source "+n.module);
   must(equal(n.imports,imports),"Current exact imported module owner "+n.module);
   if(!own&&n.object)must(equal(n.object,p.r.object),"Exact retained qualified object "+n.module);all.add(n.module);
  }
  roots.push({module:t.API.data.subject.module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,historical_API_closure:t.API.data.dependency_closure.document,complete_current_closure:c.pin,closure_qualification:t.key==="productive"?q.pin:null,full_current_source_cone:cone.map(n=>n.module)});
 }
 const nodes=[...all].sort().map(module=>{
  const t=selected.get(module);
  if(t)return{module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,imports:[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),status:"SELECTED_FRESH_SOURCE_DISTINCT_PEER_CLOSED_NATIVE_PENDING",object:null};
  const {r,i}=byPrior.get(module);
  return{module,source:r.source,object:r.object,imports:r.imports,status:"EXACT_CURRENT185_QUALIFIED_PROVIDER",qualification:{document:d.actual185.pin,path:["providers",i]},original_scope_fields:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>[k,r[k]])),scope:"Complete original provider row remains authoritative at its exact locator; no source/type scope is enlarged."};
 });
 must(nodes.filter(n=>n.object===null).length===5,"Five fresh roots remain source-only");
 return{schema:"P196_NATIVE31_CURRENT_QUALIFIED_SOURCE_OWNER_JOIN_V1",status:"COMPLETE_EXACT_CURRENT185_PLUS_SELECTED_FRESH_SOURCE_CLOSURE",authority:{providers:d.actual185.pin,current:d.current1114.pin,adoption:d.native30_adoption.pin,ratification:d.native30_ratification.pin,publication_checkpoint:d.authority_checkpoint},roots,nodes,closure_qualifications:[q.pin,...Object.values(d.current185_qualifications).map(w=>w.pin)],historical_owner_overrides:[],counts:{project_modules:nodes.length,qualified:nodes.filter(n=>n.object!==null).length,selected_fresh:nodes.filter(n=>n.object===null).length},qualification:"All original API snapshots and complete closure texts remain unchanged. Exact current suppliers join to actual185 with no source-owner override. ProductiveContraction retains its exact original API closure and explicit complete actual180 qualification; all180 whole historical provider rows are literal in actual185. ReturnedBirthSign's two selected parents bind their exact closed peers and remain native pending. Held BaseSafety's distinct source/type origins stay in its unchanged whole provider row.",native_invocations:0,provider_recompilations:0,source_edits:0};
}