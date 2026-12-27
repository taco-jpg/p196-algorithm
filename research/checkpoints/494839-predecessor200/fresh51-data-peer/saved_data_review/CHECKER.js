function auditFresh51Saved(result,input,execution,transport){
 const checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,ok,detail)=>{checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});};
 const sorted=x=>[...new Set(x)].sort((a,b)=>a-b);
 const depths=[10,9,9,9,9,8,8,8,8,7];
 check("execution_adoptable",execution.status==="COMPLETE_ORIGINAL_ADOPTABLE"&&execution.adoptable===true&&execution.entered===true&&execution.original_calls===1&&execution.retries===0&&execution.finalization_failure===null);
 check("complete_boundary",result.status==="COMPLETE"&&result.progress.last_complete_phase===45&&eq(result.progress.pending_layer,[])&&result.progress.failure===null);
 check("retained_scope",result.scope.source_phase===36&&result.scope.terminal_phase===45&&result.scope.roots===51&&result.scope.linked_contexts===51&&result.scope.upstream_context_incidences===66&&eq(result.scope.inlets,[0,1])&&eq(result.scope.limits,input.limits));
 check("provenance_exact",eq(result.provenance,input.provenance));
 check("contexts_exact",eq(result.context_table,input.context_table)&&eq(result.original_context_table,input.original_context_table));
 check("transport_exact",eq(execution.result,transport.original_identity)&&transport.parts.length===22&&transport.standalone_blob_created===false);
 const nodes=result.nodes,edges=result.edges,roots=input.roots;
 const nodeById=new Map(nodes.map(n=>[n.id,n]));
 const edgeById=new Map(edges.map(e=>[e.id,e]));
 check("distinct_ids",nodeById.size===nodes.length&&edgeById.size===edges.length);
 check("consecutive_ids",nodes.every((n,j)=>n.id===j)&&edges.every((e,j)=>e.id===j));
 const physical=new Set(), incoming=new Map(nodes.map(n=>[n.id,new Set()])), outgoing=new Map(nodes.map(n=>[n.id,[]]));
 for(const n of nodes){
  const k=n.phase+"|"+JSON.stringify(n.prefix);
  check("node/"+n.id+"/shape",n.phase>=36&&n.phase<=45&&n.prefix.length===depths[n.phase-36]&&n.prefix.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&eq(n.context_ids,sorted(n.context_ids))&&n.context_ids.length>0&&n.context_ids.every(c=>Number.isInteger(c)&&c>=0&&c<51));
  check("node/"+n.id+"/physical_unique",!physical.has(k));physical.add(k);
 }
 check("layer_count",result.layers.length===10);
 for(let p=36;p<=45;p++){
  const ls=result.layers[p-36],expected=nodes.filter(n=>n.phase===p).map(n=>n.id);
  check("layer/"+p,ls.phase===p&&eq(ls.node_ids,expected));
 }
 for(const r of roots){
  const n=nodeById.get(r.id),c=input.context_table[r.id];
  check("initial/"+r.id,n?.phase===36&&eq(n.prefix,r.prefix)&&eq(n.context_ids,r.context_ids)&&eq(r.context_ids,[r.id])&&c.id===r.id&&c.root===r.id&&c.endpoint_index===r.endpoint_index&&eq(c.prefix,r.prefix)&&eq(c.original_context_ids,r.original_context_ids)&&c.original_query_index===r.original_query_index&&c.original_node_id===r.original_node_id);
  for(const cid of r.context_ids)incoming.get(n.id).add(cid);
 }
 let carried=0;
 for(const e of edges){
  const src=nodeById.get(e.source_id),dst=e.target_id===null?null:nodeById.get(e.target_id);
  check("edge/"+e.id+"/source_pair",!!src&&src.phase===e.phase&&e.phase>=36&&e.phase<=44&&(e.eta===0||e.eta===1));
  if(src)outgoing.get(src.id).push(e);
  const c=e.partial_edge.checks;
  const conjunction=Object.values(c).every(x=>x===true);
  const g=e.target_guard;
  check("edge/"+e.id+"/stored_edge_conjunction",Object.keys(c).length===8&&Object.values(c).every(x=>typeof x==="boolean")&&e.partial_edge.value===conjunction);
  check("edge/"+e.id+"/stored_guard_conjunction",[g.head_ok,g.restriction_terminal_ok,g.excluded_prefix_ok,g.target_terminal_ok,g.value].every(x=>typeof x==="boolean")&&g.value===(g.head_ok&&g.restriction_terminal_ok&&g.excluded_prefix_ok&&g.target_terminal_ok));
  check("edge/"+e.id+"/stored_source_context",eq(e.source_context_ids,src?.context_ids));
  const accepted=e.partial_edge.value&&g.value;
  check("edge/"+e.id+"/accepted_target_presence",accepted?(dst!==null&&dst!==undefined):(e.target_id===null));
  check("edge/"+e.id+"/context_implication",eq(e.carried_context_ids,accepted?src?.context_ids:[]));
  check("edge/"+e.id+"/literal_shapes",e.raw.length===src?.prefix.length&&e.raw.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&e.destination.length===depths[e.phase+1-36]&&e.destination.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&eq(g.base,e.destination.slice(0,-1))&&eq(g.prefix4,g.base.slice(0,4))&&g.head===(g.base[0]??0));
  if(accepted&&dst){
   carried++;
   check("edge/"+e.id+"/destination_join",dst.phase===e.phase+1&&eq(dst.prefix,e.destination));
   for(const cid of e.carried_context_ids)incoming.get(dst.id).add(cid);
  }
 }
 for(const n of nodes){
  const es=outgoing.get(n.id);
  check("node/"+n.id+"/both_bits",n.phase===45?es.length===0:es.length===2&&eq(es.map(e=>e.eta).sort(),[0,1]));
  check("node/"+n.id+"/complete_context_union",eq(n.context_ids,sorted(incoming.get(n.id))));
 }
 const terminals=nodes.filter(n=>n.phase===45),dead=[],live=[];
 check("root_summaries_count",result.root_summaries.length===51);
 for(let id=0;id<51;id++){
  const rs=result.root_summaries[id],r=roots[id],ns=nodes.filter(n=>n.context_ids.includes(id)),ts=ns.filter(n=>n.phase===45).map(n=>n.id),last=Math.max(...ns.map(n=>n.phase));
  check("root/"+id+"/identities",rs.root===id&&rs.endpoint_index===r.endpoint_index&&eq(rs.prefix,r.prefix)&&eq(rs.context_ids,[id])&&rs.original_query_index===r.original_query_index&&rs.original_node_id===r.original_node_id&&eq(rs.original_context_ids,r.original_context_ids));
  check("root/"+id+"/saved_graph_classification",eq(rs.terminal_ids,ts)&&rs.last_reachable_phase===last&&rs.status===(ts.length?"SURVIVES_THROUGH45":"DEAD_BY45"));
  (ts.length?live:dead).push(id);
 }
 const expectedPairs=new Set(terminals.flatMap(n=>n.context_ids.map(c=>c+"|"+n.id))),seenPairs=new Set();
 for(let j=0;j<result.witnesses.length;j++){
  const w=result.witnesses[j],r=roots[w.root],ctx=input.context_table[w.context_id],t=nodeById.get(w.terminal_id),key=w.context_id+"|"+w.terminal_id;
  check("witness/"+j+"/identity",w.root===w.context_id&&w.endpoint_index===r?.endpoint_index&&w.code===null&&w.code_constraint===ctx?.code_constraint&&w.source_data===ctx?.source_data&&w.selection_result===ctx?.selection_result&&w.original_query_index===r?.original_query_index&&w.original_node_id===r?.original_node_id&&eq(w.original_context_ids,r?.original_context_ids)&&eq(w.terminal_prefix,t?.prefix));
  check("witness/"+j+"/pair_unique",expectedPairs.has(key)&&!seenPairs.has(key));seenPairs.add(key);
  let cursor=r?.id,valid=w.edge_ids.length===9;
  for(let p=36;p<=44;p++){
   const e=edgeById.get(w.edge_ids[p-36]);
   if(!e||e.source_id!==cursor||e.phase!==p||e.target_id===null||!e.carried_context_ids.includes(w.context_id))valid=false;
   cursor=e?.target_id;
  }
  check("witness/"+j+"/complete_saved_path",valid&&cursor===w.terminal_id&&t?.phase===45);
 }
 check("witnesses_complete",eq([...seenPairs].sort(),[...expectedPairs].sort()));
 check("counts_exact",eq(result.counts,{physical_nodes:nodes.length,bit_obligations_attempted:edges.length,bit_obligations_completed:edges.length,carried_edges:carried,terminal_nodes:terminals.length,surviving_roots:live.length,dead_roots:dead.length,terminal_context_witnesses:result.witnesses.length}));
 check("scope_bounds",nodes.length<=input.limits.max_nodes&&edges.length<=input.limits.max_bit_obligations&&result.witnesses.length<=input.limits.max_context_witnesses&&execution.elapsed_ms<=input.limits.wall_ms&&transport.original_identity.bytes<=input.limits.max_output_bytes);
 check("reported_live_roots",eq(live,[33,34,35,36,37,38,39,40,41,42,47]));
 check("reported_dead_last44",dead.every(id=>result.root_summaries[id].last_reachable_phase===44));
 check("original55_live_ids",eq(live.map(id=>roots[id].original_query_index),[37,38,39,40,41,42,43,44,45,46,51]));
 const deadSet=new Set(dead);
 const deadLayers=result.layers.map(l=>({phase:l.phase,node_ids:l.node_ids.filter(id=>nodeById.get(id).context_ids.some(c=>deadSet.has(c)))}));
 for(const e of edges){
  if(e.target_id!==null&&nodeById.get(e.source_id).context_ids.some(c=>deadSet.has(c))){
   check("dead_closure/edge/"+e.id,nodeById.get(e.target_id).context_ids.some(c=>deadSet.has(c)));
  }
 }
 check("dead_terminal_empty",deadLayers[9].node_ids.length===0);
 const report={schema:"p196-fresh51-saved-graph-audit-v1",status:checks.every(x=>x.pass)?"CLOSED_SAVED_GRAPH_SOURCE_CERTIFICATES_PENDING":"BLOCKED",scope:"Saved records only: no partialRaw, norm, partialEdgeB, guard or transition is evaluated; recorded boolean conjunctions, literal joins, both-bit coverage, context unions and exact witnesses are checked.",counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,nodes:nodes.length,bit_records:edges.length,carried_edges:carried,terminal_rows:terminals.length,terminal_context_witnesses:result.witnesses.length,dead_roots:dead.length,live_roots:live.length},dead_root_ids:dead,live_root_ids:live,dead_layers:deadLayers,layers:result.layers,checks,qualification:{mathematical_predicate_replay:false,new_feasibility_search:false,original_calls_added:0,native_invocations:0,lean_status:"NOT_INVOKED",old_shorter4238:"CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED",all_terminal45_rows:"UNRESOLVED_BEYOND45"}};
 return report;
}
