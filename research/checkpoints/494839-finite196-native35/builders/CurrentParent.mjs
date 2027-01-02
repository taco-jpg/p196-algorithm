function buildNative35CurrentParentQualification(d,H){
 const equal=H.equal,at=(o,p)=>p.reduce((v,k)=>v[k],o),must=(v,m)=>{if(!v)throw Error(m)},imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const prior=d.actual195.data.providers,byPrior=new Map(prior.map((r,i)=>[r.module,{r,i}])),selected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),all=new Set(),roots=[],checks=[];
 const ck=(name,v)=>{checks.push({name,pass:!!v});must(v,name);};
 ck("Actual adopted195/current1130",prior.length===195&&d.current1130.data.count===1130&&prior.reduce((n,r)=>n+r.object.bytes,0)===105690600);
 ck("Complete first192 provider rows literal",equal(prior.slice(0,192),d.actual192.data.providers));
 ck("Exactly nine final peer-closed source identities",d.selection_closed===true&&d.targets.length===9&&selected.size===9);
 ck("Actual physical authority checkpoint",typeof d.authority_checkpoint==="string"&&/^[0-9a-f]{40}$/.test(d.authority_checkpoint)&&d.authority_checkpoint_readback.data.commit===d.authority_checkpoint&&d.authority_checkpoint_readback.data.mismatches===0);
 for(const t of d.targets){
  const ps=t.peer_identity_layout==="TOP_LEVEL"?t.peer.data:t.peer.data.subject,module=t.API.data.subject.module;
  ck(module+" peer layout",["SUBJECT","TOP_LEVEL"].includes(t.peer_identity_layout));
  ck(module+" complete closed source/type/API peer",["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(t.peer.data.status)&&equal(ps.source,t.source.pin)&&equal(ps.driver,t.driver.pin)&&equal(ps.API,t.API.pin)&&equal(at(t.peer.data,t.peer_findings_check.path),t.peer_findings_check.expected));
  ck(module+" fresh source absent current1130",!d.current1130.data.excluded_source_ids.includes(t.source.pin.git_blob)&&!byPrior.has(module));
  const historical=d.closures[t.key],apiClosure=at(t.API.data,t.api_closure_path);
  ck(module+" whole immutable historical closure",equal(H.textPin(historical.raw),historical.pin)&&equal(historical.pin,apiClosure));
  const c=t.current_closure_key?d[t.current_closure_key]:historical;
  ck(module+" whole selected closure",equal(H.textPin(c.raw),c.pin));
  if(t.current_closure_key){
   const q=d[t.closure_qualification_key];
   ck(module+" exact additive current closure subject",equal(q.data.subject.source,t.source.pin)&&equal(q.data.subject.driver,t.driver.pin)&&equal(q.data.API,t.API.pin)&&equal(q.data.previous_closure,historical.pin)&&equal(q.data.current_closure,c.data));
   ck(module+" exact additive195 authority",equal(q.data.current_authority,{providers:d.actual195.pin,current:d.current1130.pin,adoption:d.native34_adoption.pin,ratification:d.native34_ratification.pin})&&equal(q.data.findings,[])&&q.data.first192_rows_literal===true);
  }
  const cone=[...at(c.data,t.closure_nodes_path)];if(t.closure_own_path){const own=at(c.data,t.closure_own_path);ck(module+" distinct complete own closure row",!cone.some(n=>n.module===own.module));cone.push(own);}
  ck(module+" unique complete closure modules",new Set(cone.map(n=>n.module)).size===cone.length&&cone.some(n=>n.module===module));
  const coneNames=new Set(cone.map(n=>n.module));
  for(const n of cone){
   const own=selected.get(n.module),p=byPrior.get(n.module);
   ck(module+" resolves "+n.module,!!(own||p));
   const source=own?own.source.pin:p.r.source,im=own?imports(own.source.raw):p.r.imports;
   ck(module+" exact supplier source "+n.module,equal(n.source,source));
   ck(module+" exact import owners "+n.module,equal(n.imports,im)&&im.every(x=>coneNames.has(x)||d.prior_manifest.data.official_sdk_modules.includes(x)));
   if(n.full_source_utf8!==undefined)ck(module+" whole supplier bytes "+n.module,equal(H.textPin(n.full_source_utf8),source));
   if(!own){
    if(n.object)ck(module+" exact copied object "+n.module,equal(n.object,p.r.object));
    const q=n.qualification||{},record=q.row||q.record||q.complete_original_scope;
    if(record)ck(module+" complete historical supplier scope "+n.module,equal(record,p.r));
   }
   all.add(n.module);
  }
  roots.push({module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,historical_API_closure:historical.pin,complete_current_closure:c.pin,closure_qualification:t.closure_qualification_key?d[t.closure_qualification_key].pin:null,full_current_source_cone:cone.map(n=>n.module),selected_pending_parents:cone.filter(n=>n.module!==module&&selected.has(n.module)).map(n=>n.module)});
 }
 const nodes=[...all].sort().map(module=>{const t=selected.get(module);if(t)return{module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,imports:imports(t.source.raw),status:"SELECTED_FRESH_SOURCE_DISTINCT_PEER_CLOSED_NATIVE_PENDING",object:null};
  const {r,i}=byPrior.get(module);return{module,source:r.source,object:r.object,imports:r.imports,status:"EXACT_CURRENT195_QUALIFIED_PROVIDER",qualification:{document:d.actual195.pin,path:["providers",i]},original_scope_fields:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>[k,r[k]])),scope:"The full original provider row at the exact locator is authoritative; no statement, body, type, axiom or source/type provenance is enlarged."};});
 ck("Nine fresh roots remain source-only",nodes.filter(n=>n.object===null).length===9);
 return{schema:"P196_NATIVE35_CURRENT_QUALIFIED_SOURCE_OWNER_JOIN_V1",status:"COMPLETE_EXACT_CURRENT195_PLUS_SELECTED_FRESH_SOURCE_CLOSURE",authority:{providers:d.actual195.pin,current:d.current1130.pin,adoption:d.native34_adoption.pin,ratification:d.native34_ratification.pin,publication_checkpoint:d.authority_checkpoint},roots,nodes,additive_history:(d.metadata_adjuncts||[]).map(w=>w.pin),counts:{project_modules:nodes.length,qualified:nodes.filter(n=>n.object!==null).length,selected_fresh:9},comparisons:checks.length,checks,findings:[],qualification:"Every original source/API/closure snapshot is retained. All dependency identities and full available supplier scopes join actual195 or the exact selected fresh peer-closed source. First192 complete provider rows and held BaseSafety distinct source/type origins remain literal. MinimumStockReset precedes Normalization; corrected CapWindow precedes one-site repaired Resetf4d077. Inward reuses admitted Contraction27b7 without replay. Native32 observer2/complete2/valid1 and Native33 zero-entry/no-adoption remain historical, separate from actual34.",execution:{native:0,source:0,driver:0,provider:0,observer:0,adopter:0,original_endpoints:0,publisher:0,refs:0}};
}
