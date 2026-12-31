return function build(I,H){
 const old=JSON.parse(I.basis),module="P196.Direct196Overflow.COneAOneG47FirstKZero";
 const providers={...old.providers},pending={...old.pending_providers};
 const contracts=JSON.parse(I.contracts),target={
  module,imports:[...I.source.matchAll(/^import (P196\.\S+)$/gm)].map(m=>m[1]),
  source:H.pin(I.source),audit:H.pin(I.full),imported_audit:H.pin(I.imported),
  query_names:contracts.map(c=>c.name),definition_endpoints:[],
  theorem_endpoints:contracts.map(c=>c.name),full_theorem_count:1,
  predicate_bodies:0,full_literal_declarations:1,contracts,
  status:"SOURCE_ONLY_UNCOMPILED",object:null
 };
 const rows={...providers,...pending,[module]:target},
 graph=Object.fromEntries(Object.entries(rows).map(([m,r])=>[m,r.imports])),
 seen=new Set(),active=new Set(),order=[];
 function visit(m){if(old.standard_roots.includes(m))return;if(active.has(m)||!graph[m])throw Error("cycle or missing "+m);if(seen.has(m))return;active.add(m);for(const d of graph[m])visit(d);active.delete(m);seen.add(m);order.push(m);}
 visit(module);if(seen.size!==Object.keys(rows).length)throw Error("unreachable");
 return {
  schema:"p196-minimal-source-closure-v1",status:"SOURCE_ONLY_UNCOMPILED",
  providers,pending_providers:pending,targets:[target],graph,topological_order:order,
  standard_roots:old.standard_roots,
  original_provider_count:83,accepted_followon_provider_count:2,
  provider_count:Object.keys(providers).length,pending_provider_count:Object.keys(pending).length,
  target_count:1,node_count:seen.size,reachable_node_count:seen.size,
  project_import_edges:Object.values(graph).reduce((n,ds)=>n+ds.filter(d=>rows[d]).length,0),
  ordered_native_events:[1,0,2,1],
  parents:{same_basis:H.pin(I.basis),first_cap_peer:"a231bada3830c0502a3b345b04b0cd29cf808a24",
    saved_rows:H.pin(I.data)},
  private_reuse:{
   first_cap_source:"aaa7ab06133679fb256099f5fc4a21eb1324c5bd",
   names:["previous_raw","one_fifteen_five_absent","flat_one_zero_cannot_emit_zero"],
   original_source:"0627fd8413ed702cf77112898a4be969d1be6e7b",
   original_names:["take_prefix"],
   accepted_lift_source:"24c2d96d2f94ab7010a120ce8f84b99c00ba695d",
   accepted_lift_names:["growing_emission"]
  },
  scope:"Actual canonical head[7,1,4,9,4,9,3] and coefficient7=0 imply coefficient8<=12. Width13 and clock19 are derived. Both complete first predecessors and all10 older raw alternatives are retained; two old-invariant alternatives are rejected on the actual clock. No saved mask, occurrence, unconditional head exclusion, or later-column bound is claimed.",
  native_actions:0,provider_replays:0,object_acquisitions:0,
  new_inverse_values:0,new_pruning_rounds:0,boundary_evaluations:0
 };
};
