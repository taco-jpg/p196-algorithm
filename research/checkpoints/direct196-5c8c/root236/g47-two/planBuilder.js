return function build(I,H){
 const plans=I.parent_plans.map(JSON.parse),providers={},pending={};
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const p of plans){
   for(const [m,r]of Object.entries(p.providers)){if(providers[m]&&!equal(providers[m],r))throw Error("provider conflict "+m);providers[m]=r;}
   for(const [m,r]of Object.entries(p.pending_providers)){if(pending[m]&&!equal(pending[m],r))throw Error("pending conflict "+m);pending[m]=r;}
   for(const r of p.targets){if(pending[r.module]&&!equal(pending[r.module],r))throw Error("target conflict");pending[r.module]=r;}
 }
 const promotions=[];
 for(const body of I.qualified_rows){
   const r=JSON.parse(body),old=pending[r.module];if(!old)throw Error("no pending promotion "+r.module);
   for(const k of ["module","imports","source","audit","imported_audit","query_names","contracts","theorem_endpoints","definition_endpoints","full_theorem_count","predicate_bodies"])if(!equal(old[k],r[k]))throw Error("promotion changes "+k);
   if(r.status!=="LEAN_VERIFIED_ORIGINAL_ACCEPTED_OBJECT_COPY_ONLY"||!r.object||r.authority.provider_replay_allowed!==false)throw Error("unqualified row");
   providers[r.module]=r;delete pending[r.module];
   promotions.push({module:r.module,qualified_row:H.pin(body),old_source:old.source,object:r.object,authority:r.authority});
 }
 const module="P196.Direct196Overflow.COneAOneG47TwoParents",contracts=JSON.parse(I.contracts);
 const target={module,imports:[...I.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),source:H.pin(I.source),audit:H.pin(I.full),imported_audit:H.pin(I.imported),
 query_names:contracts.map(c=>c.name),definition_endpoints:contracts.filter(c=>c.kind==="definition").map(c=>c.name),theorem_endpoints:contracts.filter(c=>c.kind==="theorem").map(c=>c.name),
 full_theorem_count:2,predicate_bodies:2,full_literal_declarations:4,contracts,status:"SOURCE_ONLY_UNCOMPILED",object:null};
 const all={...providers,...pending,[module]:target},graph=Object.fromEntries(Object.entries(all).map(([m,r])=>[m,r.imports])),standard_roots=["Lean","Std"],seen=new Set(),active=new Set(),topo=[];
 function visit(m){if(standard_roots.includes(m))return;if(!graph[m])throw Error("missing "+m);if(active.has(m))throw Error("cycle "+m);if(seen.has(m))return;active.add(m);for(const d of graph[m])visit(d);active.delete(m);seen.add(m);topo.push(m);}
 visit(module);if(seen.size!==Object.keys(graph).length)throw Error("unreachable");
 return{schema:"p196-minimal-source-closure-v1",status:"SOURCE_ONLY_UNCOMPILED",providers,pending_providers:pending,targets:[target],graph,topological_order:topo,standard_roots,
 original_provider_count:83,accepted_followon_provider_count:4,provider_count:Object.keys(providers).length,pending_provider_count:Object.keys(pending).length,target_count:1,node_count:seen.size,reachable_node_count:seen.size,
 project_import_edges:Object.values(graph).reduce((n,ds)=>n+ds.filter(d=>graph[d]).length,0),ordered_native_events:[4,0,8,4],
 parents:{same_three_plan:H.pin(I.parent_plans[0]),last_head_cap_plan:H.pin(I.parent_plans[1]),same_three_packet:"c7d9f7a506630be1222eb7076c8555d6e3a3d812",last_head_cap_packet:"d3342b1433317de896ac78933a1b4f6d3bf03316"},promotions,
 scope:"Retains the entire SAME G47ThreeParentHistoryAt, including all old G/H/J state and three actual ancestors. Removes only third head using exact coefficient7=1,8=9 contradiction; preserves both remaining heads and all supplied forward R/P/current fields.",
 native_actions:0,provider_replays:0,object_acquisitions:0,new_inverse_values:0,new_pruning_rounds:0,boundary_evaluations:0};
};
