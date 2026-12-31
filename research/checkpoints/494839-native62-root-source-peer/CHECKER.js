function checkNative62Selection(c,H){
const checks=[],check=(name,p)=>checks.push({name,pass:!!p}),canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),same=(a,b)=>canon(a)===canon(b);
const selected=c.selection.subjects,old=new Map(c.old.subjects.map(x=>[x.index,x])),disp=new Map(c.dispositions.dispositions.map(x=>[x.index,x])),bundle=new Map(c.bundle.sources.map(x=>[x.module,x])),reg=new Map(c.registry.rows.map(x=>[x.module,x])),g=new Map(c.graph.nodes.map(x=>[x.module,x])),consumed=new Set(c.consumption.consumed_source_ids),sm=new Map(selected.map(x=>[x.module,x]));
check("authority1073_756",c.registry.count===1073&&c.consumption.count===756&&consumed.size===756);
check("exact_subject_counts",selected.length===71&&sm.size===71&&bundle.size===71&&c.bundle.sources.length===71);
check("inventory_selection_identical",c.inventorySame);
const unresolved=c.dispositions.dispositions.filter(x=>x.classification!=="CONSUMED_COMPLETE_PASS").map(x=>x.index);
check("all56_original_positions_in_order",same(selected.slice(0,56).map(x=>x.original61_index),unresolved));
let unchanged=0,repairs=0,fresh=0,audits=0,bytes=0,privateAudits=0;
for(let i=0;i<selected.length;i++){const s=selected[i],b=bundle.get(s.module);check("index:"+i,s.index===i);check("body:"+i,!!b&&same(H.textPin(b.full_source),s.source));check("bundle_contract:"+i,!!b&&same(b.source,s.source)&&same(b.imports,s.imports)&&same(b.audits,s.audits)&&b.relative_source===s.relative_source);
check("relative_module_path:"+i,s.relative_source===s.module.replaceAll(".","/")+".lean");
check("never_consumed:"+i,!consumed.has(s.source.git_blob)&&!c.registry.rows.some(r=>r.source.git_blob===s.source.git_blob));
const imports=[...b.full_source.matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/)),commands=b.full_source.split("\n").filter(l=>l.startsWith("#print axioms "));
check("source_imports:"+i,same(imports,s.imports));check("literal_audit_commands:"+i,same(commands,s.literal_ordered_audits)&&commands.length===s.audits.length);
privateAudits+=s.audits.filter(x=>x.startsWith("_private.")).length;
if(s.original61_index!==null&&s.original61_index!==undefined){const o=old.get(s.original61_index),d=disp.get(s.original61_index);check("old_module_imports_audits:"+i,!!o&&s.module===o.module&&same(s.imports,o.imports)&&same(s.audits,o.audits)&&s.relative_source===o.relative_source);
if(c.repairs[s.original61_index]){repairs++;check("measured_successor:"+i,s.source.git_blob===c.repairs[s.original61_index]&&d.classification==="CONSUMED_COMPLETE_REJECTED"&&consumed.has(d.source.git_blob)&&s.source.git_blob!==d.source.git_blob);}
else{unchanged++;check("exact_uninvoked_source:"+i,d.classification==="EXPLICIT_UNINVOKED"&&same(s.source,o.source)&&same(s.source,d.source));}}
else{fresh++;const authority=c.newSources[s.source.git_blob];check("closed_new_source_peer:"+i,!!authority&&s.source_review_authority?.independent_peer?.git_blob===authority&&same(s.source_review_authority.source,s.source));}
audits+=s.audits.length;bytes+=s.source.bytes;
for(const dep of s.imports){const q=sm.get(dep);check("selected_topological_order:"+i+"->"+dep,!q||q.index<i);}
}
check("52_4_15_partitions",unchanged===52&&repairs===4&&fresh===15);check("542_audits_1131729_bytes",audits===542&&bytes===1131729);check("four_private_labels",privateAudits===4);
let accepted=0,selectedNodes=0;const expectedEdges=[],expectedSDK=[];
for(const n of c.graph.nodes){const s=sm.get(n.module);if(s){selectedNodes++;check("selected_graph:"+n.module,same(n.source,s.source)&&same(n.imports,s.imports));}else{accepted++;const r=reg.get(n.module);check("accepted_exact_source_object:"+n.module,!!r&&same(n.source,r.source)&&same(n.object,r.object)&&same(n.imports,r.imports));}for(const dep of n.imports){if(g.has(dep))expectedEdges.push(n.module+"->"+dep);else{check("SDK_only:"+n.module+"->"+dep,dep==="Lean"||dep==="Std");expectedSDK.push(n.module+"->"+dep);}}}
check("713_graph_nodes",g.size===713&&c.graph.nodes.length===713&&accepted===642&&selectedNodes===71);
check("1492_project_edges",expectedEdges.length===1492&&same(expectedEdges.sort(),c.graph.project_edges.map(e=>e.from+"->"+e.to).sort()));
check("32_sdk_edges",expectedSDK.length===32&&same(expectedSDK.sort(),c.graph.sdk_edges.map(e=>e.from+"->"+e.to).sort()));
const seen=new Set(),active=new Set();function visit(m){if(seen.has(m))return;if(active.has(m))throw Error("cycle "+m);active.add(m);for(const d of g.get(m).imports)if(g.has(d))visit(d);active.delete(m);seen.add(m);}for(const m of g.keys())visit(m);check("no_cycles_or_missing",seen.size===713&&c.graph.missing.length===0&&c.graph.cycles.length===0);
return{schema:"P196_NATIVE62_ROOT_SELECTION_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_SET_ONLY":"OPEN_FINDINGS",checks,count:checks.length,findings:checks.filter(x=>!x.pass),counts:{subjects:selected.length,audits,source_bytes:bytes,unchanged,repairs,new:fresh,private_audits:privateAudits,closure:g.size,accepted},source_or_provider_invocations:0,control_activation:false};
}
