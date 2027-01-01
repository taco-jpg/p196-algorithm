return function build(input,H){
  const plans=input.parent_plans.map(JSON.parse), providers={}, pending={}, graph={};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  for(const p of plans){
    for(const [m,r] of Object.entries(p.providers)){
      if(providers[m]&&!equal(providers[m],r))throw Error("provider conflict "+m);
      providers[m]=r;
    }
    for(const [m,r] of Object.entries(p.pending_providers)){
      if(pending[m]&&!equal(pending[m],r))throw Error("pending conflict "+m);
      pending[m]=r;
    }
    for(const r of p.targets){
      if(pending[r.module]&&!equal(pending[r.module],r))throw Error("target conflict "+r.module);
      pending[r.module]=r;
    }
  }
  const module="P196.Direct196Overflow.COneAOneG47ThreeParents";
  const contracts=JSON.parse(input.contracts);
  const imports=[...input.source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  const target={module,imports,source:H.pin(input.source),audit:H.pin(input.full),
    imported_audit:H.pin(input.imported),query_names:contracts.map(c=>c.name),
    definition_endpoints:contracts.filter(c=>c.kind==="definition").map(c=>c.name),
    theorem_endpoints:contracts.filter(c=>c.kind==="theorem").map(c=>c.name),
    full_theorem_count:2,predicate_bodies:2,full_literal_declarations:4,contracts,
    status:"SOURCE_ONLY_UNCOMPILED",object:null};
  for(const [m,r]of Object.entries({...providers,...pending,[module]:target}))graph[m]=r.imports;
  const standard_roots=[...new Set(plans.flatMap(p=>p.standard_roots))].sort();
  const seen=new Set(),active=new Set(),topological_order=[];
  function visit(m){
    if(standard_roots.includes(m))return;
    if(!graph[m])throw Error("missing module "+m);
    if(active.has(m))throw Error("cycle "+m);
    if(seen.has(m))return;
    active.add(m);for(const dep of graph[m])visit(dep);
    active.delete(m);seen.add(m);topological_order.push(m);
  }
  visit(module);
  if(seen.size!==Object.keys(graph).length)throw Error("unreachable row");
  return {schema:"p196-minimal-source-closure-v1",status:"SOURCE_ONLY_UNCOMPILED",
    providers,pending_providers:pending,targets:[target],graph,topological_order,standard_roots,
    original_provider_count:83,accepted_followon_provider_count:2,
    provider_count:Object.keys(providers).length,pending_provider_count:Object.keys(pending).length,
    target_count:1,node_count:Object.keys(graph).length,reachable_node_count:seen.size,
    project_import_edges:Object.values(graph).reduce((n,ds)=>n+ds.filter(d=>graph[d]).length,0),
    ordered_native_events:[4,0,8,4],
    parents:{same_history:H.pin(input.parent_plans[0]),finite_four:H.pin(input.parent_plans[1]),
      first_live_actual_cap:H.pin(input.parent_plans[2]),
      same_history_peer:"b32c883c1d18b183bbacaa3fd0f31a36b7bbfad2",
      finite_four_peer:"9c9f1c2488aa59ef6cb3523586cd61635a8cd5e6",
      first_live_mem_nil_delta:"ed6b735e6ef43d6ff0f83afeadc48f7d674b8469"},
    scope:"Retains the complete SAME G/H/J paired-history predicate and all supplied R/P/current premises; adds three SAME earlier canonical rows and exact maps; keeps precisely three of the four finite J heads. No new inverse or boundary computation.",
    supplier_status_qualification:"Original parent source rows remain literal pending descriptors. Later reported native PASS for ffb9/e8 is not promoted here without its exact qualified receipt/object row. This is a source-closure record, not a denial of that reported outcome.",
    native_actions:0,provider_replays:0,object_acquisitions:0,new_inverse_values:0,boundary_kernel_evaluations:0,new_pruning_rounds:0};
};
