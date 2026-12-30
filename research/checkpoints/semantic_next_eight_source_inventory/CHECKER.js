function checkEightSourceInventory(C,H){
 const checks=[],add=(name,ok)=>checks.push({name,ok:!!ok});
 const stable=x=>Array.isArray(x)?x.map(stable):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x),eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const norm=n=>({module:n.module,source:n.source,imports:n.imports});
 const key=e=>e[0]+"\0"+e[1],sort=es=>es.sort((a,b)=>key(a).localeCompare(key(b)));
 for(const[k,v]of Object.entries(C.artifacts)){add("artifact_"+k+"_bytes",H.utf8ByteLength(v.raw)===v.identity.bytes);add("artifact_"+k+"_sha256",H.sha256Text(v.raw)===v.identity.sha256);}
 const old=C.old.parsed,ref=C.refined.parsed,noseven=C.noseven.parsed,cur=C.current.parsed,R=C.registry.parsed,L=C.ledger.parsed,N=C.selection.parsed,G=C.graph;
 const oldMap=new Map();
 for(const n0 of [...ref.current_boundary.nodes,...noseven.import_closure.topological_modules]){const n=norm(n0),p=oldMap.get(n.module);add("old_union_consistency_"+n.module,!p||eq(p,n));oldMap.set(n.module,n);}
 const oldNodes=[...oldMap.values()].sort((a,b)=>a.module.localeCompare(b.module));
 const newNodes=cur.current_boundary.nodes.map(norm).sort((a,b)=>a.module.localeCompare(b.module)),newMap=new Map(newNodes.map(n=>[n.module,n]));
 const oldEdges=sort(oldNodes.flatMap(n=>n.imports.map(m=>[n.module,m]))),newEdges=sort(newNodes.flatMap(n=>n.imports.map(m=>[n.module,m])));
 add("old_exact_reconstruction",eq(oldNodes,G.old_nodes)&&eq(oldEdges,G.old_edges));
 add("new_exact_reconstruction",eq(newNodes,G.new_nodes)&&eq(newEdges,G.new_edges));
 add("old_nodes565",oldNodes.length===565);add("new_nodes567",newNodes.length===567);
 add("old_reported_all_edges1211",old.counts.import_edges===oldEdges.length&&oldEdges.length===1211);
 add("old_project_edges1180",oldEdges.filter(e=>e[1].startsWith("P196.")).length===1180);
 add("old_sdk_edges31",oldEdges.filter(e=>!e[1].startsWith("P196.")).length===31);
 add("new_reported_project_edges1185",cur.counts.project_import_edges===1185&&newEdges.filter(e=>e[1].startsWith("P196.")).length===1185);
 add("current_project_explicit_list_exact",eq(sort(cur.current_boundary.edges.slice()),newEdges.filter(e=>e[1].startsWith("P196."))));
 add("new_all_edges1216",newEdges.length===1216);add("new_sdk_edges31",newEdges.filter(e=>!e[1].startsWith("P196.")).length===31);
 add("sdk_edge_set_unchanged",eq(oldEdges.filter(e=>!e[1].startsWith("P196.")),newEdges.filter(e=>!e[1].startsWith("P196."))));
 for(const [sdk,count]of [["Std",5],["Lean",26]])add("sdk_"+sdk+"_count",newEdges.filter(e=>e[1]===sdk).length===count);
 add("old_no_duplicate_edges",new Set(oldEdges.map(key)).size===oldEdges.length);add("new_no_duplicate_edges",new Set(newEdges.map(key)).size===newEdges.length);
 for(const n of oldNodes)add("old_node_exact_"+n.module,eq(n,newMap.get(n.module)));
 add("no_removed_nodes",G.changes.removed_nodes.length===0);add("no_changed_old_nodes",G.changes.changed_old_nodes.length===0);add("exact_two_added_nodes",G.changes.added_nodes.length===2&&G.changes.added_nodes.every(n=>cur.subjects.some(s=>s.module===n.module)));
 const oldSet=new Set(oldEdges.map(key)),newSet=new Set(newEdges.map(key));
 for(const e of oldEdges)add("old_edge_preserved_"+key(e),newSet.has(key(e)));
 add("new_edge_delta_exact",eq(newEdges.filter(e=>!oldSet.has(key(e))),G.changes.added_edges)&&G.changes.added_edges.length===5);
 add("no_removed_edges",oldEdges.every(e=>newSet.has(key(e)))&&G.changes.removed_edges.length===0);
 const expectedNew=sort(cur.subjects.flatMap(s=>s.imports.map(m=>[s.module,m])));
 add("five_additions_are_complete_new_direct_imports",eq(expectedNew,G.changes.added_edges));
 const sourceMap=new Map(cur.whole_sources.map(s=>[s.module,s])),registry=new Map(R.map(s=>[s.module,s])),native=new Map(N.subjects.map(s=>[s.module,s]));
 const subjects=[...old.subjects,...cur.subjects.map((s,i)=>({index:6+i,module:s.module,relative_source:s.relative_source,source:s.source,imports:s.imports,literal_ordered_audits:s.audits,status:"SOURCE_ONLY_REVIEWED_OUTSIDE_NATIVE59",pair:"FourNine"}))];
 add("subjects8",subjects.length===8);add("audit_total62",subjects.reduce((t,s)=>t+s.literal_ordered_audits.length,0)===62);
 const order=new Map(subjects.map((s,i)=>[s.module,i]));
 for(let i=0;i<subjects.length;i++){
  const s=subjects[i],w=sourceMap.get(s.module);
  add(s.module+"_ordered_index",s.index===i);
  add(s.module+"_current_source",!!w&&eq(s.source,w.source)&&eq(s.imports,w.imports));
  add(s.module+"_source_bytes",!!w&&H.utf8ByteLength(w.full_source)===s.source.bytes);
  add(s.module+"_source_sha",!!w&&H.sha256Text(w.full_source)===s.source.sha256);
  add(s.module+"_exact_audits",!!w&&eq(s.literal_ordered_audits,w.full_source.split("\n").filter(l=>/^#print axioms /.test(l))));
  add(s.module+"_outside_frozen74",!native.has(s.module));
  add(s.module+"_not_registry_provider",!registry.has(s.module));
  add(s.module+"_not_consumed_frozen683",!L.consumed_source_ids.includes(s.source.git_blob));
  for(const m of s.imports)if(order.has(m))add(s.module+"_prior_candidate_"+m,order.get(m)<i);
 }
 const counts={accepted:0,pending59:0,candidate:0},pendingDirect=[];
 for(const n of newNodes){
  if(registry.has(n.module)){counts.accepted++;const r=registry.get(n.module);add(n.module+"_canonical_accepted_source",eq(n.source,r.source));add(n.module+"_canonical_accepted_imports",eq(n.imports,r.imports));}
  else if(native.has(n.module)){counts.pending59++;const r=native.get(n.module);add(n.module+"_canonical_pending_source",eq(n.source,r.source));add(n.module+"_canonical_pending_imports",eq(n.imports,r.imports));}
  else{counts.candidate++;add(n.module+"_candidate_node",subjects.some(s=>s.module===n.module&&eq(s.source,n.source)&&eq(s.imports,n.imports)));}
  for(const m of n.imports)add(n.module+"_resolved_import_"+m,m.startsWith("P196.")?newMap.has(m):["Std","Lean"].includes(m));
 }
 add("current_status_counts",counts.accepted===521&&counts.pending59===38&&counts.candidate===8);
 for(const s of subjects)for(const m of s.imports)if(native.has(m))pendingDirect.push({from:s.module,to:m,index:native.get(m).index,source:native.get(m).source});
 add("direct_pending_indices59_61_62",eq([...new Set(pendingDirect.map(p=>p.index))].sort((a,b)=>a-b),[59,61,62]));
 add("baseline_registry",eq(cur.baseline.registry,C.registry.identity)&&R.length===1022);
 add("baseline_consumption",eq(cur.baseline.consumption,C.ledger.identity)&&L.count===683);
 add("baseline_selection",eq(cur.baseline.native59_frozen_selection,C.selection.identity)&&N.subjects.length===74);
 const active=new Set(),done=new Set(),cycles=[];
 function visit(m){if(active.has(m)){cycles.push(m);return;}if(done.has(m))return;active.add(m);for(const t of newMap.get(m).imports)if(newMap.has(t))visit(t);active.delete(m);done.add(m);}
 for(const s of subjects)visit(s.module);
 add("full567_reachable_from8",done.size===567);add("acyclic",cycles.length===0);
 add("new_peer_closed",C.new_peer.parsed.status==="CLOSED_SOURCE_REVIEW_NO_AMENDMENT"&&C.new_peer.parsed.counts.findings===0);
 add("new_peer_exact_pair",eq(C.new_peer.parsed.subjects,cur.subjects.map(s=>({module:s.module,source:s.source}))));
 return {schema:"P196_EIGHT_SOURCE_CONTINUATION_INVENTORY_CHECKS_V1",qualification:"Static identity, source/audit inventory and exact graph comparisons only; no source, theorem, classifier, provider or controller execution.",checks,counts:{checks:checks.length,findings:checks.filter(x=>!x.ok).length},findings:checks.filter(x=>!x.ok),status_counts:counts,pending_direct:pendingDirect,subjects};
}
