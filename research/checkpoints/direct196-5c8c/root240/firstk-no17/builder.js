return function build(I,H){
const p=JSON.parse(I.parent_plan),q=JSON.parse(JSON.stringify(p)),module="P196.Direct196Overflow.COneAOneG47FirstKSeventeen";
q.schema="P196_G47_FIRST_K_SEVENTEEN_MINIMAL_PLAN_V1";
q.status="SOURCE_ONLY_UNCOMPILED";
q.pending_providers[p.targets[0].module]=JSON.parse(JSON.stringify(p.targets[0]));
q.pending_providers[p.targets[0].module].source_review={author_packet:"31f3ddbd6b80413f8c25a46779feee3d32493bce",status:"DISTINCT_PEER_PENDING_SOURCE_ONLY"};
const names=I.contracts.map(c=>c.name);
const target={module,imports:[p.targets[0].module],source:H.pin(I.source),audit:H.pin(I.full),imported_audit:H.pin(I.imported),query_names:names,theorem_endpoints:names,definition_endpoints:[],contracts:I.contracts,full_theorem_count:2,predicate_bodies:0,full_literal_declarations:2,status:"SOURCE_ONLY_UNCOMPILED",object:null};
q.targets=[target];q.graph[module]=target.imports;
q.topological_order=q.topological_order.concat([module]);
q.provider_count=Object.keys(q.providers).length;q.pending_provider_count=Object.keys(q.pending_providers).length;q.target_count=1;q.node_count=Object.keys(q.graph).length;
const nodes=new Set(Object.keys(q.graph)),reach=new Set;function visit(n){if(reach.has(n)||!nodes.has(n))return;reach.add(n);for(const d of q.graph[n])visit(d);}visit(module);q.reachable_node_count=reach.size;
q.project_import_edges=Object.values(q.graph).reduce((a,ds)=>a+ds.filter(d=>nodes.has(d)).length,0);
q.ordered_native_events=[2,0,4,2];q.parents={older:H.pin(I.parent_plan),older_author:"31f3ddbd6b80413f8c25a46779feee3d32493bce"};
q.scope="Same actual first-K head and K7/8=0/9 exclude K9=17 by finite growing M-to-L nine-tail induction and M endpoint symmetry; with K9>=15 the existing 9/17/18 set reduces to18. No new inverse data.";
q.native_actions=0;q.provider_replays=0;q.new_inverse_values=0;q.new_pruning_rounds=0;q.boundary_evaluations=0;q.scalar_enumerations=0;
return q;
};