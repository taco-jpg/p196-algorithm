function projectSavedLiveRoot(v, originalPin, context=485) {
  const start=v.nodes.find(n=>n.phase===53&&n.context_ids.includes(context));
  if(!start||start.id!==118)throw Error("root identity");
  const reachable=new Set([start.id]), reachableEdges=[];
  for(const e of v.edges)if(reachable.has(e.source_id)&&e.carried_context_ids.includes(context)&&e.target_id!==null&&e.target_id!==undefined){
    reachable.add(e.target_id);reachableEdges.push(e.id);
  }
  const ends=v.layers.find(x=>x.phase===69).node_ids.filter(id=>reachable.has(id));
  const co=new Set(ends), retainedEdges=new Set();
  for(const e of [...v.edges].reverse())if(reachable.has(e.source_id)&&e.carried_context_ids.includes(context)&&co.has(e.target_id)){
    co.add(e.source_id);retainedEdges.add(e.id);
  }
  const profile=v.layers.map(l=>({
    phase:l.phase,
    reachable:l.node_ids.filter(id=>reachable.has(id)).map(id=>({id,prefix:v.nodes[id].prefix})),
    successful:l.node_ids.filter(id=>co.has(id)).map(id=>({id,prefix:v.nodes[id].prefix})),
    successful_edges:v.edges.filter(e=>e.phase===l.phase&&retainedEdges.has(e.id)).map(e=>({
      id:e.id,source:e.source_id,eta:e.eta,target:e.target_id,raw:e.raw,destination:e.destination,
      high_exit:e.partial_edge.high_exit,required_high_exit:e.partial_edge.required_high_exit
    }))
  }));
  return {schema:"p196-root118-saved-dag-profile-v1",status:"SAVED_DATA_PROJECTION_ONLY_NOT_LEAN",
    source:originalPin,context,root:118,source_node:start.id,terminal_nodes:ends,
    reachable_nodes:reachable.size,coreachable_nodes:co.size,
    reachable_edges:reachableEdges.length,coreachable_edges:retainedEdges.size,profile,
    operations:{transition_evaluations:0,guard_evaluations:0,query_invocations:0}};
}
