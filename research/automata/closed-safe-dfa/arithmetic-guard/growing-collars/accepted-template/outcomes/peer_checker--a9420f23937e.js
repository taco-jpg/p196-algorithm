function reviewAcceptedTemplate(input,H){
const rows=[]; const ck=(id,condition,details)=>rows.push({id,pass:!!condition,...(condition?{}:{details})});
const eq=(id,a,b)=>ck(id,H.equal(a,b),{actual:a,expected:b});
const norm=s=>s.replace(/\s+/g," ").trim();
const {source,driver,api,index,closure,contracts,inverse,providerGraph,selection,sources,map,append}=input;
eq("source.pin",H.textPin(source),api.source);eq("source.embedded",source,api.source_text);
eq("driver.pin",H.textPin(driver),api.imported_type_driver.source);eq("driver.embedded",driver,api.imported_type_driver.source_text);
eq("index.source",index.source,api.source);eq("index.driver",index.driver,api.imported_type_driver.source);
const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
eq("source.imports",imports(source),api.imports);
eq("source.options",[...source.matchAll(/^set_option\s+(.+)$/gm)].map(m=>m[1]),api.options);
ck("source.no_admission_or_execution",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b|^#eval\b/m.test(source.replace(/\/-[\s\S]*?-\//g,"")));
ck("source.namespace",source.includes("namespace "+api.module+"\n")&&source.endsWith("end "+api.module+"\n"));
const starts=[...source.matchAll(/^(def|theorem)\s+([A-Za-z0-9_]+)/gm)];
eq("own.count",starts.length,13);eq("own.ordered_names",starts.map(m=>api.module+"."+m[2]),api.declarations.map(d=>d.name));
const driverExamples=[...driver.matchAll(/^example\s*:\s*([\s\S]*?)\s*:=\s*\n\s*@([A-Za-z0-9_.]+)/gm)];
eq("driver.count",driverExamples.length,13);eq("driver.ordered_targets",driverExamples.map(m=>m[2]),api.declarations.map(d=>d.name));
ck("driver.noncomputable",driver.includes("noncomputable section"));
ck("driver.all_word_types_qualified",![...driver.matchAll(/\bWord\b/g)].some(m=>driver.slice(Math.max(0,m.index-26),m.index)!=="Agent107.FoldedTransducer."));
for(let i=0;i<starts.length;i++){
 const m=starts[i],d=api.declarations[i],end=source.indexOf(":=",m.index);
 const header=source.slice(m.index,end).trimEnd();
 eq("own."+i+".header",header,d.header);eq("own."+i+".start",m.index,d.source_start_utf16);eq("own."+i+".body_start",end,d.body_start_utf16);
 ck("own."+i+".whole_interval",source.slice(d.source_start_utf16,d.source_start_utf16+d.complete_declaration.length)===d.complete_declaration);
 const rest=header.slice((m[1]+" "+m[2]).length).trim();let dep=0,cut=-1;
 for(let j=0;j<rest.length;j++){const ch=rest[j];if("({[".includes(ch))dep++;else if(")}]".includes(ch))dep--;else if(ch===":"&&dep===0){cut=j;break;}}
 ck("own."+i+".result_separator",cut>=0);
 const binders=rest.slice(0,cut).trim(),result=rest.slice(cut+1).trim(),type=binders?"∀ "+binders+",\n  "+result:result;
 eq("own."+i+".binders",binders,d.binders);eq("own."+i+".return",result,d.return_type);eq("own."+i+".full_type",norm(type),norm(d.full_type));
 eq("driver."+i+".full_type",norm(driverExamples[i][1]),norm(type));
}
const audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1].includes(".")?m[1]:api.module+"."+m[1]);
eq("source.audit_count",audits(source).length,11);eq("source.audit_order",audits(source),api.ordered_audits);eq("driver.audit_order",audits(driver),api.ordered_audits);
eq("inverse.before",inverse.before.source_text,"");eq("inverse.after",inverse.after.source_text,source);
eq("inverse.operation_count",inverse.operations.length,1);eq("inverse.forward",inverse.before.source_text+inverse.operations[0].after,source);
eq("inverse.reverse",source.slice(inverse.operations[0].after.length),inverse.operations[0].before);
eq("inverse.existing_sources_unchanged",inverse.existing_source_bytes_modified,0);
eq("contracts.api",api.direct_contracts,contracts.contracts);eq("contracts.count",contracts.contracts.length,46);
const nodes=new Map(closure.nodes.map(n=>[n.module,n]));
for(let i=0;i<contracts.contracts.length;i++){
 const d=contracts.contracts[i],raw=sources[d.module];
 ck("contract."+i+".source_present",typeof raw==="string");
 eq("contract."+i+".source",d.source,nodes.get(d.module)?.source);
 eq("contract."+i+".interval",raw.slice(d.source_start_utf16,d.source_end_utf16),d.complete_declaration);
 ck("contract."+i+".header",d.complete_declaration.startsWith(d.header));
 eq("contract."+i+".imports",imports(raw),d.imports);
 ck("contract."+i+".defining_body",d.defining_body_included===true);
}
eq("closure.module_count",closure.nodes.length,71);eq("closure.unique_modules",nodes.size,71);eq("closure.source_count",Object.keys(sources).length,71);
const edges=[],sdk=new Set(),status={};
const providers=new Map(providerGraph.providers.map(p=>[p.module,p]));
const selected=new Map(selection.build_order.map(p=>[p.module,p]));
for(const n of closure.nodes){
 const raw=sources[n.module];eq("node."+n.module+".pin",H.textPin(raw),n.source);
 eq("node."+n.module+".imports",imports(raw),n.imports);
 status[n.status]=(status[n.status]||0)+1;
 for(const p of imports(raw))if(p.startsWith("P196.")){edges.push({consumer:n.module,provider:p});ck("edge."+n.module+"."+p+".present",nodes.has(p));}else sdk.add(p);
 if(n.status==="ACTUAL_ORIGINAL_GUARD_PASS_PROVIDER"){
  const p=providers.get(n.module);ck("provider."+n.module+".authority",!!p);
  eq("provider."+n.module+".source",n.source,p?.source);eq("provider."+n.module+".object",n.object,p?.object);
  ck("provider."+n.module+".status",["PASS_COPIED_NO_REENTRY","ACTUAL_ORIGINAL_GUARD10_SOURCE_AND_IMPORTED_TYPES_PASS"].includes(p?.status));
 }
 if(n.status==="SELECTED_GUARD11_UNCOMPILED"){
  const p=selected.get(n.module);eq("selected."+n.module+".source",n.source,p?.source);
  eq("selected."+n.module+".index",n.selected_index,p?.index);ck("selected."+n.module+".no_object",n.object===null);
 }
 if(n.status==="EXACT_SOURCE_AVAILABLE_OBJECT_AUTHORITY_UNRESOLVED")ck("unresolved."+n.module+".no_pass",!n.object&&!providers.has(n.module));
}
eq("closure.edges",edges,closure.project_edges);eq("closure.edge_count",edges.length,95);eq("closure.sdk",[...sdk].sort(),closure.sdk_imports.slice().sort());
eq("closure.statuses",status,closure.counts.statuses);eq("api.closure_counts",api.source_closure.counts,closure.counts);
const topo=closure.topological_order;eq("closure.topological_count",topo.length,71);eq("closure.topological_set",topo.slice().sort(),[...nodes.keys()].sort());
for(const e of edges)ck("topology."+e.consumer+"."+e.provider,topo.indexOf(e.provider)<topo.indexOf(e.consumer));
const reachable=new Set();function visit(m){if(reachable.has(m))return;reachable.add(m);for(const p of nodes.get(m).imports)if(nodes.has(p))visit(p);}visit(api.module);
eq("closure.reachable",reachable.size,71);eq("qualification.actual",status.ACTUAL_ORIGINAL_GUARD_PASS_PROVIDER,28);eq("qualification.selected",status.SELECTED_GUARD11_UNCOMPILED,3);
eq("qualification.unresolved",status.EXACT_SOURCE_AVAILABLE_OBJECT_AUTHORITY_UNRESOLVED,37);
eq("qualification.execution",api.qualification.source_execution,0);eq("qualification.provider_execution",api.qualification.provider_execution,0);
eq("qualification.no_acceptance",api.qualification.actual_native_acceptance,false);
const entries=map.entries.concat(append.entries);eq("map.count",entries.length,19);eq("map.unique_paths",new Set(entries.map(e=>e.path)).size,19);
for(const [i,e]of entries.entries()){eq("map."+i+".sha",e.sha,e.pin.git_blob);eq("map."+i+".mode",e.mode,"100644");eq("map."+i+".type",e.type,"blob");}
return {schema:"P196_ACCEPTED_GROWING_TEMPLATE_SEMANTIC_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows,source_execution:0,provider_execution:0,numerical_evaluation:0};
}