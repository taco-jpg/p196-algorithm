/* Cached relations only. This function performs no transition calculation or network call. */
export function affineFourContinuation(cache, points) {
  const known = new Map(cache.known);
  const result = {status:"CACHED_ONLY_FOUR_COLUMN_CONTINUATION",
    from_depth:19,to_depth:23,original_transition_queries:0,
    recorded_edge_count_unchanged:cache.recorded_edges,points:[]};
  for (const p of points) {
    let layer = new Map([[p.state,[]]]);
    const unknown = new Map(), levels = [];
    for (let j=0;j<4;j++) {
      const next=new Map();
      let complete=0,dead=0,missing=0,edgeUses=0;
      for (const [state,path] of layer) {
        const edges=known.get(state);
        if (edges===undefined) {missing++;unknown.set(state,19+j);continue;}
        complete++;
        if (!edges.length) dead++;
        edges.forEach((edge,index)=>{
          edgeUses++;
          if (!next.has(edge.to)) next.set(edge.to,[...path,{
            column:19+j,source:state,target:edge.to,
            coefficients:edge.coefficients,cached_edge_index:index}]);
        });
      }
      levels.push({source_depth:19+j,sources:layer.size,complete_sources:complete,
        dead_sources:dead,unknown_sources:missing,
        represented_edge_uses:edgeUses,targets:next.size});
      layer=next;
    }
    result.points.push({feature:p.p,state:p.state,levels,
      complete_four_step_witness:layer.size?{target:layer.keys().next().value,
        path:layer.values().next().value}:null,
      represented_depth23_targets:layer.size,
      unknown_boundaries:[...unknown].map(([state,depth])=>({state,depth})),
      absence_claim:layer.size?"not applicable":unknown.size?
        "No saved four-step witness; unknown outgoing rows prevent a nonexistence conclusion.":
        "No four-step continuation exists in these complete cached relations."});
  }
  return result;
}
