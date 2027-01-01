function checkCurrent37OwnerBase(H,input){
 const out=[];const eq=(label,a,b)=>out.push({label,ok:H.equal(a,b)}),id=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const {targets,graph,apis,peers,oldTargets,oldGraph,context,actual59,repairInverses}=input;
 eq("target count",targets.length,18);eq("graph count",graph.modules.length,77);
 eq("actual qualified provider count",actual59.providers.length,59);
 eq("exact qualified object bytes",actual59.providers.reduce((s,x)=>s+x.object.bytes,0),38932776);
 eq("current context count",context.count,962);eq("context status",context.status,"CURRENT_AFTER_COMPLETE_ORIGINAL36_PARTITION");
 eq("excluded source cardinality",new Set(context.excluded_source_ids).size,962);
 eq("source bytes",targets.reduce((s,x)=>s+x.source.bytes,0),222415);
 eq("driver bytes",targets.reduce((s,x)=>s+x.driver.bytes,0),93577);
 eq("full public types",targets.reduce((s,x)=>s+x.public_types,0),70);
 eq("ordered audits",targets.reduce((s,x)=>s+x.ordered_audits.length,0),57);
 const nodes=new Map(graph.modules.map(x=>[x.module,x])),pos=new Map(graph.topological_order.map((m,i)=>[m,i]));
 const qualified=new Map(actual59.providers.map(x=>[x.module,x])),byTarget=new Map(targets.map(x=>[x.module,x]));
 eq("unique module ownership",nodes.size,77);eq("unique target ownership",byTarget.size,18);
 for(const node of graph.modules){
  const old=oldGraph.modules.find(x=>x.module===node.module),q=qualified.get(node.module),t=byTarget.get(node.module);
  eq(node.module+" exactly provider or selected",Number(!!q)+Number(!!t),1);
  if(q){eq(node.module+" qualified source",id(node.source),id(q.source));eq(node.module+" qualified object",id(node.object),id(q.object));eq(node.module+" qualified imports",node.imports,q.imports);}
  if(old&&!H.equal(id(old.source),id(node.source))){
   const inverse=repairInverses.find(v=>H.equal(id(v.before),id(old.source))&&H.equal(id(v.after),id(node.source)));
   eq(node.module+" changed source complete inverse exists",!!inverse,true);
   if(inverse){eq(node.module+" inverse old whole pin",H.textPin(inverse.before_utf8),id(old.source));eq(node.module+" inverse fresh whole pin",H.textPin(inverse.after_utf8),id(node.source));}
  }
  if(old)eq(node.module+" immutable import edges",node.imports,old.imports);
  for(const imp of node.imports)if(imp.startsWith("P196."))eq(node.module+" topological import "+imp,nodes.has(imp)&&pos.get(imp)<pos.get(node.module),true);
 }
 function at(x,p){for(const k of p||[])x=x?.[k];return x;}
 for(const t of targets){
  const a=apis.find(x=>x.index===t.index)?.api,body=a?.complete_public_type_driver;
  eq(t.module+" complete author API available",!!a,true);if(!a)continue;
  const txtKey=["whole_utf8","full_utf8","utf8","text"].find(k=>typeof body?.[k]==="string");
  eq(t.module+" source author binding",id(a.subject.source),id(t.source));eq(t.module+" driver author binding",id(a.subject.driver),id(t.driver));
  eq(t.module+" whole source bytes",H.textPin(a.whole_source_utf8),id(t.source));eq(t.module+" whole driver bytes",H.textPin(body[txtKey]),id(t.driver));
  eq(t.module+" current graph source",id(nodes.get(t.module).source),id(t.source));eq(t.module+" import edges",nodes.get(t.module).imports,t.imports);
  eq(t.module+" unconsumed source identity",context.excluded_source_ids.includes(t.source.git_blob),false);
  eq(t.module+" complete type count",a.counts.public_types,t.public_types);
  eq(t.module+" ordered audits",a.ordered_audits.map(x=>typeof x==="string"?x:x.qualified_name),t.ordered_audits);
  const old=oldTargets.find(x=>x.module===t.module);
  if(old&&H.equal(id(old.source),id(t.source))){
   eq(t.module+" unchanged driver",id(old.driver),id(t.driver));
   eq(t.module+" unchanged full public type count",old.public_types,t.public_types);
   eq(t.module+" unchanged audit sequence",old.ordered_audits,t.ordered_audits);
  }
  const p=peers.find(x=>x.pin.git_blob===t.peer?.git_blob);
  if(p){
   eq(t.module+" peer closed",(p.data.status.startsWith("CLOSED")||p.data.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"),true);
   eq(t.module+" source peer status",p.data.status,t.source_authority_binding?.peer_status);
   eq(t.module+" driver peer status",p.data.status,t.driver_authority?.peer_status);
   eq(t.module+" current peer source",id(at(p.data,t.source_authority_binding?.peer_source_path)),id(t.source));
   eq(t.module+" current peer driver",id(at(p.data,t.driver_authority?.peer_driver_path)),id(t.driver));
  }else{
   eq(t.module+" literal inherited peer identity",id(t.peer),id(old?.peer));
   eq(t.module+" literal inherited source authority",t.source_authority_binding,old?.source_authority_binding);
   eq(t.module+" literal inherited driver authority",t.driver_authority,old?.driver_authority);
   eq(t.module+" inherited proof source unchanged",id(t.source),id(old?.source));
  }
  eq(t.module+" selected source authority is exact",id(at(a,t.source_authority_binding?.api_source_path)),id(t.source));
  eq(t.module+" selected driver authority is exact",id(at(a,t.driver_authority?.api_driver_path)),id(t.driver));
  eq(t.module+" selected whole driver authority is exact",at(a,t.driver_authority?.api_driver_text_path),body[txtKey]);
 }
 return {schema:"P196_ROOT_CURRENT37_OWNER_BASE_CHECKS_V1",comparisons:out.length,checks:out,findings:out.filter(x=>!x.ok),execution:0};
}
function checkCurrent37Owner(H,input){
 const result=checkCurrent37OwnerBase(H,input),out=result.checks;
 const eq=(label,a,b)=>out.push({label,ok:H.equal(a,b)}),id=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 eq("Prior58 full provider rows unchanged",input.actual59.providers.slice(0,58),input.priorActual58.providers);
 eq("Prior960 exclusions unchanged prefix",input.context.excluded_source_ids.slice(0,960),input.priorContext.excluded_source_ids);
 eq("Exactly original36 consumed identities appended",input.context.excluded_source_ids.slice(960),input.adoption.consumed.map(x=>x.source.git_blob));
 eq("Actual36 exactly one admission",input.adoption.source_and_type_admissions.length,1);
 eq("Actual36 exactly one rejection",input.adoption.rejected_sources.length,1);
 eq("Actual36 exactly seventeen uninvoked",input.adoption.uninvoked.length,17);
 eq("Source0 exact saved admission",id(input.actual59.providers[58].source),id(input.adoption.source_and_type_admissions[0].source));
 eq("Source0 exact saved object",id(input.actual59.providers[58].object),id(input.adoption.source_and_type_admissions[0].object));
 eq("Seven current proof successors",input.repairInverses.length,7);
 for(const t of input.targets){
  const old=input.oldTargets.find(x=>x.module===t.module);
  eq(t.module+" exact selected reindex",t.index,t.prior36_index-1);
  eq(t.module+" all drivers unchanged",id(t.driver),id(old.driver));
  eq(t.module+" all public type counts unchanged",t.public_types,old.public_types);
  eq(t.module+" all ordered audits unchanged",t.ordered_audits,old.ordered_audits);
  const a=input.apis.find(x=>x.index===t.index);
  eq(t.module+" current complete API pin",id(a.pin),id(t.API));
 }
 eq("All18 API closure references resolved",input.closureReferences.length,18);
 for(const d of input.historicalDifferences){
  eq(d.module+" approved historical source path exists",Array.isArray(d.approved_successor_path)&&d.approved_successor_path.length>0,true);
  let at=d.historical;
  for(const edge of d.approved_successor_path||[]){eq(d.module+" historical source path edge",id(edge.before),id(at));at=edge.after;}
  eq(d.module+" historical source path reaches current graph",id(at),id(d.current));
 }
 return{schema:"P196_ROOT_CURRENT37_OWNER_CHECKS_V1",comparisons:out.length,checks:out,findings:out.filter(x=>!x.ok),execution:0};
}
