return function build(I,H){
const p=JSON.parse(I.parent_plan),q=JSON.parse(JSON.stringify(p)),module="P196.Direct196Overflow.COneAOneG47FirstKOlder";
q.schema="P196_G47_FIRST_K_OLDER_MINIMAL_PLAN_V1";
q.status="SOURCE_ONLY_UNCOMPILED";
q.pending_providers[p.targets[0].module]=JSON.parse(JSON.stringify(p.targets[0]));
q.pending_providers[p.targets[0].module].source_review={packet:"c974a0077ef15415016881feb26a7c65034ecb63",status:"CLOSED_SOURCE_API_UNCOMPILED"};
const target={module,imports:["Lean",p.targets[0].module],source:H.pin(I.source),audit:H.pin(I.full),imported_audit:H.pin(I.imported),query_names:[I.contracts[0].name],theorem_endpoints:[I.contracts[0].name],definition_endpoints:[],contracts:I.contracts,full_theorem_count:1,predicate_bodies:0,full_literal_declarations:1,status:"SOURCE_ONLY_UNCOMPILED",object:null};
q.targets=[target];q.graph[module]=target.imports;
q.topological_order=q.topological_order.concat([module]);
q.provider_count=Object.keys(q.providers).length;q.pending_provider_count=Object.keys(q.pending_providers).length;q.target_count=1;q.node_count=Object.keys(q.graph).length;
const nodes=new Set(Object.keys(q.graph)),reach=new Set;function visit(n){if(reach.has(n)||!nodes.has(n))return;reach.add(n);for(const d of q.graph[n])visit(d);}visit(module);q.reachable_node_count=reach.size;
q.project_import_edges=Object.values(q.graph).reduce((a,ds)=>a+ds.filter(d=>nodes.has(d)).length,0);q.ordered_native_events=[1,0,2,1];
q.parents={tenth:H.pin(I.parent_plan),tenth_peer:"c974a0077ef15415016881feb26a7c65034ecb63",older_scalar_checkpoint:{source:"f5125716437168326a0de3c2bce054a9db5e530d",checkpoint:"6052ec17fa8e32d6f7265ae655ebfdfbe8235307"}};
q.scope="Same actual K7/8=0/9,K9>=15 retains actual L/M rows, complete maps and raw M membership; both M7=5/14 kept. No N-row exclusion.";
q.native_actions=0;q.provider_replays=0;q.new_inverse_values=0;q.new_pruning_rounds=0;q.scalar_enumerations=0;
return q;
};