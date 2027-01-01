return function build(I,H){
 const old=JSON.parse(I.qualified_basis),module="P196.Direct196Overflow.COneAOneG47PairedHistory",prior=old.pending_providers[module];
 if(!prior||Object.keys(old.pending_providers).length!==1)throw Error("history basis");
 const providers={...old.providers},target={...prior,source:H.pin(I.source)};
 if(JSON.stringify(target.audit)!==JSON.stringify(H.pin(I.full))||JSON.stringify(target.imported_audit)!==JSON.stringify(H.pin(I.imported)))throw Error("audit changed");
 const rows={...providers,[module]:target},graph=Object.fromEntries(Object.entries(rows).map(([m,r])=>[m,r.imports])),seen=new Set(),active=new Set(),order=[];
 function visit(m){if(old.standard_roots.includes(m))return;if(!graph[m]||active.has(m))throw Error("missing/cycle:"+m);if(seen.has(m))return;active.add(m);for(const d of graph[m])visit(d);active.delete(m);seen.add(m);order.push(m);}
 visit(module);if(seen.size!==Object.keys(rows).length)throw Error("unreachable");
 return {schema:"p196-minimal-source-closure-v1",status:"SOURCE_ONLY_UNCOMPILED",
 providers,pending_providers:{},targets:[target],graph,topological_order:order,standard_roots:old.standard_roots,
 original_provider_count:83,accepted_followon_provider_count:4,provider_count:Object.keys(providers).length,pending_provider_count:0,target_count:1,node_count:seen.size,reachable_node_count:seen.size,
 project_import_edges:Object.values(graph).reduce((n,ds)=>n+ds.filter(d=>rows[d]).length,0),ordered_native_events:[3,0,6,3],
 parents:{qualified_basis:H.pin(I.qualified_basis),original_history_plan:H.pin(I.old_plan),source_correction:H.pin(I.correction)},
 measured_failure:JSON.parse(I.correction),
 scope:"Only the four measured proof blocks are repaired. All public declarations and whole audits remain literal. Original failed41c is consumed and has no accepted object; the corrected source is unentered. The87 accepted provider rows are literal; no provider execution or original-source retry is authorized.",
 native_actions:0,provider_replays:0,new_inverse_values:0,new_pruning_rounds:0};
};
