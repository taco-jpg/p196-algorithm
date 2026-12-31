return function build(I,H){
 const old=JSON.parse(I.parent_plan),module="P196.Direct196Overflow.COneAOneG47FirstKTenth",providers={...old.providers},pending={...old.pending_providers};
 for(const t of old.targets)pending[t.module]=t;
 const contracts=JSON.parse(I.contracts),target={module,imports:[...I.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),
 source:H.pin(I.source),audit:H.pin(I.full),imported_audit:H.pin(I.imported),
 query_names:contracts.map(c=>c.name),theorem_endpoints:contracts.map(c=>c.name),definition_endpoints:[],contracts,
 full_theorem_count:1,predicate_bodies:0,full_literal_declarations:1,status:"SOURCE_ONLY_UNCOMPILED",object:null};
 const rows={...providers,...pending,[module]:target},graph=Object.fromEntries(Object.entries(rows).map(([m,r])=>[m,r.imports])),seen=new Set(),active=new Set(),order=[];
 function visit(m){if(old.standard_roots.includes(m))return;if(!graph[m]||active.has(m))throw Error("missing/cycle:"+m);if(seen.has(m))return;active.add(m);for(const d of graph[m])visit(d);active.delete(m);seen.add(m);order.push(m);}
 visit(module);if(seen.size!==Object.keys(rows).length)throw Error("unreachable");
 return {schema:"p196-minimal-source-closure-v1",status:"SOURCE_ONLY_UNCOMPILED",
 providers,pending_providers:pending,targets:[target],graph,topological_order:order,standard_roots:old.standard_roots,
 original_provider_count:83,accepted_followon_provider_count:2,provider_count:Object.keys(providers).length,pending_provider_count:Object.keys(pending).length,target_count:1,
 node_count:seen.size,reachable_node_count:seen.size,project_import_edges:Object.values(graph).reduce((n,ds)=>n+ds.filter(d=>rows[d]).length,0),
 ordered_native_events:[1,0,2,1],parents:{conditional_cap_plan:H.pin(I.parent_plan),conditional_cap_packet:"a858715285ab18857abdca94edd3aefc7e0f790c",conditional_cap_peer:"35117d0dd668f20bd2ebcd6a7bab237ea6293e59"},
 scope:"Actual K head[7,1,4,9,4,9,3] with K7=0 and K8=9 implies K9 in{9,17,18}. The two complete older raw rows are imported unchanged. The SAME L/M canonical rows and full maps give L8=14,8<=L9<=9, then the three exact K9 alternatives. No caller clock/width, new inverse, pruning or occurrence claim.",
 native_actions:0,provider_replays:0,new_inverse_values:0,new_pruning_rounds:0,boundary_evaluations:0};
};
