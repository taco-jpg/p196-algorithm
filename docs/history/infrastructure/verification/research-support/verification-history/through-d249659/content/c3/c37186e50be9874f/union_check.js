/* Exact metadata inputs only. Pure V8; no I/O or proof execution. */
function checkUnion(texts) {
 const ids=["653a0d5ec741a8c5470dc270e41245a184e15fd6","8c8d9e68af52571b9cf81a71ed7697521f449e91","42ee6091b84a7f2f3f893d10a502a50f2133474d"];
 const sourceIds=["d8078ebab3bf814a1587f8b88053fb543d2924b3","af655d0b5206008aecc6da4421c93cb7f6d7033f","2417f58c10f8d2da11d66f6ecbb54166e6fd1cdb"];
 const byteCounts=[526583,190954,203612], ps=ids.map(id=>JSON.parse(texts[id])), checks=[];
 const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const test=(id,pass)=>checks.push({id,pass:!!pass}), bid=p=>p.git_blob===undefined?p.blob:p.git_blob;
 const triple=p=>p===null?null:[p.bytes,p.sha256,bid(p)];
 const valid=p=>p&&Number.isSafeInteger(p.bytes)&&p.bytes>0&&/^[0-9a-f]{64}$/.test(p.sha256)&&/^[0-9a-f]{40}$/.test(bid(p))&&!(own(p,"blob")&&own(p,"git_blob")&&p.blob!==p.git_blob);
 const pend=p=>[...Object.entries(p.pending_providers),...p.targets.map(r=>[r.module,r])];
 const rows=p=>[...Object.entries(p.providers),...pend(p)];
 const edges=g=>Object.values(g).reduce((n,a)=>n+a.filter(d=>own(g,d)).length,0);
 const reach=(g,start)=>{const s=new Set();function f(m){if(s.has(m))return;s.add(m);for(const d of g[m])if(own(g,d))f(d);}f(start);return s;};
 const inputFacts=[],pairs=[];
 ps.forEach((p,i)=>{
  const rs=rows(p), nodes=Object.keys(p.graph), set=new Set(rs.map(([m])=>m)), pos=new Map(p.topological_order.map((m,j)=>[m,j]));
  test("input"+i+".exact_utf8_bytes",unescape(encodeURIComponent(texts[ids[i]])).length===byteCounts[i]);
  test("input"+i+".partition",set.size===rs.length&&set.size===nodes.length&&nodes.every(m=>set.has(m)));
  test("input"+i+".whole_row_imports",rs.every(([m,r])=>m===r.module&&eq(r.imports,p.graph[m])));
  test("input"+i+".identity_pin_shapes",rs.every(([m,r])=>valid(r.source)&&(r.object===null||valid(r.object))));
  test("input"+i+".qualified_objects_present",Object.values(p.providers).every(r=>r.object!==null));
  test("input"+i+".pending_states",pend(p).every(([m,r])=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
  test("input"+i+".topological_order",pos.size===p.topological_order.length&&pos.size===nodes.length&&nodes.every(m=>pos.has(m))&&nodes.every(m=>p.graph[m].every(d=>!own(p.graph,d)||pos.get(d)<pos.get(m))));
  test("input"+i+".declared_counts",p.node_count===nodes.length&&p.project_import_edges===edges(p.graph));
  test("input"+i+".selected_source",p.targets.length===1&&bid(p.targets[0].source)===sourceIds[i]);
  test("input"+i+".standard_roots",eq(p.standard_roots,["Lean","Std"]));
  const c=reach(p.graph,p.targets[0].module), dc=p.minimal_closure?p.minimal_closure.modules:p.minimal_target_closures&&p.minimal_target_closures[p.targets[0].module];
  if(dc)test("input"+i+".declared_closure",dc.length===c.size&&dc.every(m=>c.has(m))&&(p.reachable_node_count===undefined||p.reachable_node_count===c.size));
  inputFacts.push({plan:ids[i],bytes:byteCounts[i],qualified:Object.keys(p.providers).length,pending:Object.keys(p.pending_providers).length,targets:p.targets.length,nodes:nodes.length,project_edges:edges(p.graph),reachable_nodes:c.size});
 });
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
  const a=ps[i],b=ps[j],sh=Object.keys(a.providers).filter(m=>own(b.providers,m)),gs=Object.keys(a.graph).filter(m=>own(b.graph,m)),bp=new Set(pend(b).map(([m])=>m));
  const dif=sh.filter(m=>!eq(a.providers[m],b.providers[m])),sd=sh.filter(m=>!eq(triple(a.providers[m].source),triple(b.providers[m].source))),od=sh.filter(m=>!eq(triple(a.providers[m].object),triple(b.providers[m].object))),gd=gs.filter(m=>!eq(a.graph[m],b.graph[m])),po=pend(a).map(([m])=>m).filter(m=>bp.has(m));
  test("pair"+i+j+".whole_rows",sh.length===124&&!dif.length);
  test("pair"+i+j+".three_pins",!sd.length&&!od.length);
  test("pair"+i+j+".graph",gs.length===124&&!gd.length);
  test("pair"+i+j+".pending_disjoint",!po.length);
  pairs.push({a:ids[i],b:ids[j],shared_qualified:sh.length,whole_equal:sh.length-dif.length,source_pin_differences:sd,object_pin_differences:od,shared_graph:gs.length,graph_differences:gd,pending_overlap:po});
 }
 const providers=ps[0].providers,pending={},origins={},graph={},conflicts=[];
 ps.forEach((p,i)=>{
  test("input"+i+".qualified_subset_root",Object.keys(p.providers).every(m=>own(providers,m)));
  for(const[m,a]of Object.entries(p.graph)){if(own(graph,m)&&!eq(graph[m],a))conflicts.push(m);if(!own(graph,m))graph[m]=a.slice();}
  for(const[m,r]of pend(p)){if(own(pending,m)&&!eq(pending[m],r))conflicts.push(m);if(!own(pending,m)){pending[m]=r;origins[m]={plan:ids[i],row:own(p.pending_providers,m)?"/pending_providers/"+m:"/targets/0",source:r.source};}}
 });
 const fresh="__FRESH_ACTUAL59101599_ATTACHMENT_TARGET__",standard=new Set(["Lean","Std"]);
 graph[fresh]=["Lean",...ps.map(p=>p.targets[0].module)];
 const keys=Object.keys(graph),dangling=keys.flatMap(m=>graph[m].filter(d=>!own(graph,d)&&!standard.has(d)).map(d=>[m,d]));
 const done=new Set();let changed=true;while(changed){changed=false;for(const m of keys)if(!done.has(m)&&graph[m].every(d=>!own(graph,d)||done.has(d))){done.add(m);changed=true;}}
 const cl=reach(graph,fresh),min=Object.fromEntries([...cl].map(m=>[m,graph[m]])),excluded=keys.filter(m=>!cl.has(m));
 const counts={qualified:Object.keys(providers).length,pending:Object.keys(pending).length,target:1,nodes:keys.length,project_edges:edges(graph),standard_edges:Object.values(graph).reduce((n,a)=>n+a.filter(d=>standard.has(d)).length,0),reachable_qualified:[...cl].filter(m=>own(providers,m)).length,reachable_pending:[...cl].filter(m=>own(pending,m)).length,reachable_target:1,reachable_nodes:cl.size,reachable_project_edges:edges(min)};
 test("union.whole_root_table",eq(providers,ps[0].providers));
 test("union.no_conflicts",!conflicts.length);
 test("union.pending_literal",Object.entries(pending).every(([m,r])=>{const p=ps[ids.indexOf(origins[m].plan)];return eq(r,own(p.pending_providers,m)?p.pending_providers[m]:p.targets[0]);}));
 test("union.pending_states",Object.values(pending).every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
 test("union.partition",keys.length===Object.keys(providers).length+Object.keys(pending).length+1&&Object.keys(pending).every(m=>!own(providers,m))&&keys.every(m=>m===fresh||own(providers,m)||own(pending,m)));
 test("union.closed_acyclic",!dangling.length&&done.size===keys.length&&keys.every(m=>new Set(graph[m]).size===graph[m].length));
 test("union.counts",eq(counts,{qualified:153,pending:11,target:1,nodes:165,project_edges:251,standard_edges:16,reachable_qualified:152,reachable_pending:11,reachable_target:1,reachable_nodes:164,reachable_project_edges:250}));
 test("union.retained_unreachable",eq(excluded,["P196.Actual196FiveFamilyFinalFReuse"]));
 test("union.low11_excluded",keys.every(m=>!m.startsWith("P196.Direct196Nongrowth."))&&Object.values(pending).every(r=>!["30b254337ee06cd15ef9db83b78e62ed3fab3f10","7d4d5acc5f8ad0f60447c29dce4764ac7240c9ad"].includes(bid(r.source))));
 const pinSchemas={git_blob:0,blob:0};Object.values(providers).forEach(r=>{if(own(r.source,"git_blob"))pinSchemas.git_blob++;if(own(r.source,"blob"))pinSchemas.blob++;});
 return {schema:"p196-actual59101599-bounded-metadata-union-v1",status:checks.every(x=>x.pass)?"PASS_METADATA_ONLY_SOURCE_ONLY_UNCOMPILED":"FAIL",inputs:inputFacts,pairs,counts,retained_unreachable:excluded,selected_qualified_table:{plan:ids[0],row:"/providers",literal_rows:153},pending_origins:origins,fresh_symbolic_target:{module:fresh,imports:graph[fresh],source:null,object:null},schema_variants:{qualified_pin_keys:pinSchemas,root_pending_theorem_count_key:"full_theorem_count",baseline_coupled_theorem_count_key:"full_theorems",action:"preserve literal rows; no normalization"},checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,actions:{native:0,object_payload_reads:0,parent_proof_replays:0,source_body_reads:0,metadata_checker_runs:1}};
}
