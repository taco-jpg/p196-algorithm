function checkCurrent34Owner(H,input){
 const out=[];const equal=(label,a,b)=>out.push({label,ok:H.equal(a,b)});
 const id=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const {targets,oldTargets,graph,oldGraph,apis,newPeers,oldManifest,context,types}=input;
 equal("target count",targets.length,19);equal("graph count",graph.modules.length,73);
 equal("context count",context.count,955);equal("context status",context.status,"CURRENT_AFTER_COMPLETE_ORIGINAL33_PARTITION");
 equal("context excluded cardinality",new Set(context.excluded_source_ids).size,955);
 equal("source bytes",targets.reduce((s,x)=>s+x.source.bytes,0),216161);
 equal("driver bytes",targets.reduce((s,x)=>s+x.driver.bytes,0),92556);
 equal("public types",targets.reduce((s,x)=>s+x.public_types,0),75);
 equal("audits",targets.reduce((s,x)=>s+x.ordered_audits.length,0),60);
 const nodes=new Map(graph.modules.map(x=>[x.module,x])),pos=new Map(graph.topological_order.map((m,i)=>[m,i]));
 for(const node of graph.modules){
  const old=oldGraph.modules.find(x=>x.module===node.module);
  equal(node.module+" immutable source",id(node.source),id(old.source));
  equal(node.module+" immutable import edges",node.imports,old.imports);
  equal(node.module+" immutable object",node.object??null,old.object??null);
  for(const imp of node.imports)if(imp.startsWith("P196."))equal(node.module+" import "+imp,nodes.has(imp)&&pos.get(imp)<pos.get(node.module),true);
 }
 for(const t of targets){
  const a=apis.find(x=>x.index===t.index).api,body=a.complete_public_type_driver;
  const txtKey=["whole_utf8","full_utf8","utf8","text"].find(k=>typeof body[k]==="string");
  equal(t.module+" fixed source",id(t.source),id(oldTargets[t.index].source));
  equal(t.module+" fixed driver",id(t.driver),id(oldTargets[t.index].driver));
  equal(t.module+" API source",id(a.subject.source),id(t.source));
  equal(t.module+" API driver",id(a.subject.driver),id(t.driver));
  equal(t.module+" whole source bytes",H.textPin(a.whole_source_utf8),id(t.source));
  equal(t.module+" whole driver bytes",H.textPin(body[txtKey]),id(t.driver));
  equal(t.module+" current source node",id(nodes.get(t.module).source),id(t.source));
  equal(t.module+" current import edges",nodes.get(t.module).imports,t.imports);
  equal(t.module+" unconsumed source",context.excluded_source_ids.includes(t.source.git_blob),false);
  equal(t.module+" full type count",a.counts.public_types,t.public_types);
  equal(t.module+" ordered audits",a.ordered_audits.map(x=>typeof x==="string"?x:x.qualified_name),t.ordered_audits);
  for(const audit of a.ordered_audits)if(typeof audit!=="string"){equal(t.module+" audit source label "+audit.source_label,a.subject.namespace+"."+audit.source_label,audit.qualified_name);equal(t.module+" audit driver label "+audit.source_label,audit.driver_label,audit.qualified_name);}
  equal(t.module+" table source",id(types.modules[t.index].source),id(t.source));
  equal(t.module+" table driver",id(types.modules[t.index].driver),id(t.driver));
  equal(t.module+" table type count",types.modules[t.index].public_type_count,t.public_types);
  equal(t.module+" table audits",types.modules[t.index].ordered_qualified_audits,t.ordered_audits);
  if(t.index>=2&&t.index<=13){const old=oldManifest.build_order[t.index];
   equal(t.module+" unchanged whole source authority",t.source_authority_binding,old.source_authority_binding);
   equal(t.module+" unchanged whole type authority",t.driver_authority,old.driver_authority);
  }else{const p=newPeers.find(x=>x.index===t.index);
   equal(t.module+" current peer source",id(p.data.subject.source),id(t.source));
   equal(t.module+" current peer driver",id(p.data.subject.driver),id(t.driver));
   equal(t.module+" peer closed",p.data.status.startsWith("CLOSED"),true);
  }
 }
 return {schema:"P196_ROOT_CURRENT34_OWNER_CHECKS_V1",comparisons:out.length,findings:out.filter(x=>!x.ok),checks:out};
}