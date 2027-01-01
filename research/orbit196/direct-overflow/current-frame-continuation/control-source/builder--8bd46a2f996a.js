return function(I,H){
 const base=JSON.parse(I.parent_plan),repaired=JSON.parse(I.repair_plan),contracts=JSON.parse(I.contracts);
 const module="P196.Direct196Overflow.COneAOneG42MiddleKNext",parent="P196.Direct196Overflow.COneAOneG42MiddleKPorts";
 const target={module,imports:[parent],source:H.pin(I.source),audit:H.pin(I.full),imported_audit:H.pin(I.imported),contracts,query_names:contracts.map(x=>x.name),definition_endpoints:contracts.filter(x=>x.kind==="definition").map(x=>x.name),theorem_endpoints:contracts.filter(x=>x.kind==="theorem").map(x=>x.name),full_theorem_count:1,predicate_bodies:1,full_literal_declarations:2,status:"SOURCE_ONLY_UNCOMPILED",object:null};
 const pending=JSON.parse(JSON.stringify(base.pending_providers));
 pending[parent]={...base.targets[0],source_review:{packet:"d4179935468f0154fd78bc17845efe976c1ad29a",status:"CLOSED_SOURCE_API_UNCOMPILED"}};
 const repairModule="P196.Direct196Overflow.COneAOneG47FirstLiveEighth",oldRepair=pending[repairModule],newRepair=repaired.pending_providers[repairModule];
 if(!oldRepair||!newRepair||newRepair.source.git_blob!=="4d26395b9cae139a60713d151d7dd2d7a865fe62")throw new Error("exact FirstLive repair missing");
 pending[repairModule]=newRepair;
 const graph={...base.graph,[module]:[parent]},top=[...base.topological_order,module],standard=new Set(base.standard_roots),seen=new Set();
 const visit=n=>{if(standard.has(n)||seen.has(n))return;if(!graph[n])throw new Error("missing "+n);seen.add(n);graph[n].forEach(visit)};visit(module);
 const projectEdges=Object.values(graph).flat().filter(x=>!standard.has(x)).length;
 return {schema:"P196_G42_MIDDLE_NEXT_BOUNDS_MINIMAL_SOURCE_PLAN_V1",status:"SOURCE_ONLY_UNCOMPILED",
 providers:base.providers,pending_providers:pending,targets:[target],graph,topological_order:top,standard_roots:base.standard_roots,
 original_provider_count:base.original_provider_count,accepted_followon_provider_count:base.accepted_followon_provider_count,
 provider_count:Object.keys(base.providers).length,pending_provider_count:Object.keys(pending).length,target_count:1,node_count:Object.keys(graph).length,reachable_node_count:seen.size,project_import_edges:projectEdges,
 ordered_native_events:[2,0,4,2],parents:{middle_ports_plan:H.pin(I.parent_plan),middle_ports_peer:"d4179935468f0154fd78bc17845efe976c1ad29a",middle_selector_peer:"e6b1c26b8ce39ece32c859e6537e6a18534ce595",nat_draft:"8d0f64385a078ef34411e3a550817ad1990c254b",dual_layout_source:"abf90171511651260ad4fe257018df7400adbdf1",dual_layout_peer:"51d35db08cd4ca9635d1c0e81a394115922333e4"},
 first_live_repair_rebind:{module:repairModule,old_binding:oldRepair,new_binding:newRepair,old_source_status:"CONSUMED_FAILED",new_source_status:"SOURCE_ONLY_UNCOMPILED",author_packet:"731b1410e40662dff5f91df4f1a6a6fa1406084c",distinct_peer:"7b64c6d2244fb08cea2031635a3cbfa012c5dd01",public_audits_unchanged:true},
 scope:"Retain every original SAME actual middle-K L/M/N field and port. Attach next-J bounds to nextColumns of that exact K. A finite dual-nine state with low0,far1,targetFar1 contradicts the growing carry at the physical end. No earlier N exclusion, Profile premise, raw inverse computation, pruning, attained branch or strict return.",
 native_calls:0,provider_replays:0,inverse_calls:0,pruning_calls:0,scalar_enumerations:0};
};