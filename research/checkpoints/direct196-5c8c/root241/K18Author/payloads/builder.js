return function build(I,H){
const root=JSON.parse(I.root_plan),cap=JSON.parse(I.cap_plan),repair=JSON.parse(I.repair_plan),q=JSON.parse(JSON.stringify(root)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const core=r=>Object.fromEntries(Object.entries(r).filter(([k])=>k!=="source_review"));
for(const [n,row]of Object.entries(cap.providers))if(!eq(q.providers[n],row))throw Error("qualified provider conflict "+n);
const reviewOnly=[];
for(const [n,row]of Object.entries(cap.pending_providers)){
 if(q.pending_providers[n]){
  if(!eq(core(q.pending_providers[n]),core(row)))throw Error("pending provider conflict "+n);
  if(!eq(q.pending_providers[n],row))reviewOnly.push(n);
 }else q.pending_providers[n]=JSON.parse(JSON.stringify(row));
}
for(const [n,ds]of Object.entries(cap.graph)){
 if(q.graph[n]&&!eq(q.graph[n],ds))throw Error("graph conflict "+n);
 q.graph[n]=JSON.parse(JSON.stringify(ds));
}
q.pending_providers[root.targets[0].module]=JSON.parse(JSON.stringify(root.targets[0]));
q.pending_providers[cap.targets[0].module]=JSON.parse(JSON.stringify(cap.targets[0]));
const repairModule=repair.targets[0].module,oldRepair=JSON.parse(JSON.stringify(q.pending_providers[repairModule]));
if(oldRepair.source.git_blob!=="aaa7ab06133679fb256099f5fc4a21eb1324c5bd")throw Error("wrong old repair binding");
if(!eq(oldRepair.imports,repair.targets[0].imports)||!eq(oldRepair.audit,repair.targets[0].audit)||!eq(oldRepair.imported_audit,repair.targets[0].imported_audit)||!eq(oldRepair.contracts,repair.targets[0].contracts))throw Error("repair public API mismatch");
q.pending_providers[repairModule]=JSON.parse(JSON.stringify(repair.targets[0]));
const module="P196.Direct196Overflow.COneAOneG47FirstKEighteen",names=I.contracts.map(c=>c.name);
const target={module,imports:[root.targets[0].module,cap.targets[0].module],source:H.pin(I.source),audit:H.pin(I.full),imported_audit:H.pin(I.imported),query_names:names,theorem_endpoints:I.contracts.filter(c=>c.kind==="theorem").map(c=>c.name),definition_endpoints:I.contracts.filter(c=>c.kind==="definition").map(c=>c.name),contracts:I.contracts,full_theorem_count:2,predicate_bodies:1,full_literal_declarations:2,status:"SOURCE_ONLY_UNCOMPILED",object:null};
q.targets=[target];q.graph[module]=target.imports;
q.topological_order=root.topological_order.concat(cap.topological_order.filter(n=>!root.topological_order.includes(n)),[module]);
q.schema="P196_G47_FIRST_K_EIGHTEEN_MINIMAL_PLAN_V1";q.status="SOURCE_ONLY_UNCOMPILED";
q.provider_count=Object.keys(q.providers).length;q.original_provider_count=cap.original_provider_count;q.accepted_followon_provider_count=q.provider_count-q.original_provider_count;q.pending_provider_count=Object.keys(q.pending_providers).length;q.target_count=1;q.node_count=Object.keys(q.graph).length;
const nodes=new Set(Object.keys(q.graph)),reach=new Set;function visit(n){if(reach.has(n)||!nodes.has(n))return;reach.add(n);for(const d of q.graph[n])visit(d);}visit(module);q.reachable_node_count=reach.size;
q.project_import_edges=Object.values(q.graph).reduce((a,ds)=>a+ds.filter(d=>nodes.has(d)).length,0);q.ordered_native_events=[2,0,4,2];
q.parents={root_correlated:H.pin(I.root_plan),k17:H.pin(I.cap_plan),first_live_repair:H.pin(I.repair_plan)};
q.first_live_repair_rebind={module:repairModule,old_binding:oldRepair,new_binding:repair.targets[0],old_source_status:"CONSUMED_FAILED",new_source_status:"UNCOMPILED_UNENTERED",author_packet:"731b1410e40662dff5f91df4f1a6a6fa1406084c",distinct_peer:"7b64c6d2244fb08cea2031635a3cbfa012c5dd01",public_audits_unchanged:true};
q.review_overlays={root_correlated:"4b0acd496bb17b60be3e359ab3e12521b853c7c0",older_and_k17:"51d35db08cd4ca9635d1c0e81a394115922333e4",first_live_repair:"7b64c6d2244fb08cea2031635a3cbfa012c5dd01"};
q.overlap_review_only_differences=reviewOnly;
q.scope="Retains the whole supplied first-K successor, selects K18, appends SAME actual L/M ancestors and all27 original Older fields, and derives four correlated coordinate10 states. R/P advance only through10; R11 remains1..4or9.";
q.native_actions=0;q.provider_replays=0;q.new_inverse_values=0;q.new_pruning_rounds=0;q.boundary_evaluations=0;q.scalar_enumerations=0;
return q;
};