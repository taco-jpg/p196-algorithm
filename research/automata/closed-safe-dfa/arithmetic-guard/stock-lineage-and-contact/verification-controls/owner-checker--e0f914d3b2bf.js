function checkCurrent35Owner(H,input){
 const out=[];const eq=(label,a,b)=>out.push({label,ok:H.equal(a,b)}),id=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const {targets,graph,apis,peers,oldTargets,oldGraph,context,actual58,repairInverses}=input;
 eq("target count",targets.length,19);eq("graph count",graph.modules.length,77);
 eq("actual qualified provider count",actual58.providers.length,58);
 eq("exact qualified object bytes",actual58.providers.reduce((s,x)=>s+x.object.bytes,0),38653904);
 eq("current context count",context.count,960);eq("context status",context.status,"CURRENT_AFTER_COMPLETE_ORIGINAL34_PARTITION");
 eq("excluded source cardinality",new Set(context.excluded_source_ids).size,960);
 eq("source bytes",targets.reduce((s,x)=>s+x.source.bytes,0),232165);
 eq("driver bytes",targets.reduce((s,x)=>s+x.driver.bytes,0),99038);
 eq("full public types",targets.reduce((s,x)=>s+x.public_types,0),75);
 eq("ordered audits",targets.reduce((s,x)=>s+x.ordered_audits.length,0),61);
 const nodes=new Map(graph.modules.map(x=>[x.module,x])),pos=new Map(graph.topological_order.map((m,i)=>[m,i]));
 const qualified=new Map(actual58.providers.map(x=>[x.module,x])),byTarget=new Map(targets.map(x=>[x.module,x]));
 eq("unique module ownership",nodes.size,77);eq("unique target ownership",byTarget.size,19);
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
   eq(t.module+" peer closed",p.data.status.startsWith("CLOSED"),true);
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
 return {schema:"P196_ROOT_CURRENT35_OWNER_CHECKS_V1",comparisons:out.length,checks:out,findings:out.filter(x=>!x.ok),execution:0};
}