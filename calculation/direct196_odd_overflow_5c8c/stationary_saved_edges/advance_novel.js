function advanceSavedStationaryLayer(data, cache, deadlineMs=20000) {
  const startTime=Date.now(), growth=[1,1,0,0,0,0,1,0,1,0];
  const current=data.stages[data.stages.length-1], known=new Map(cache.known);
  if(!current.complete||data.limited)throw Error("Cannot continue an incomplete retained layer");
  if(current.width<data.m+5)throw Error("Fixed prefix or Route interval remains");
  const next=new Map(), edges=[];let limited=false, reason=null, newQueries=0;
  function outgoing(from){
    const key=JSON.stringify(from);
    if(known.has(key))return known.get(key);
    const out=[];
    for(let a=0;a<=18;a++){
      const rec=(j,q,ports,columns)=>{
        if(j===10){if(q===0||q===11)out.push({to:JSON.stringify(ports),coefficients:columns});return;}
        const [low,high,delay]=from[j];
        for(let nh=0;nh<=1;nh++){
          if(Math.floor((q+nh)/10)!==high)continue;
          const y=(q+low)%10+(growth[j]?delay:(q+nh)%10);
          rec(j+1,y,ports.concat([[Math.floor((q+low)/10),nh,growth[j]?(q+nh)%10:0]]),columns.concat(y));
        }
      };rec(0,a,[],[a]);
    }
    const canonical=[...new Map(out.map(e=>[JSON.stringify(e),e])).values()]
      .sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)));
    if(cache.old_saved_edge_count+cache.new_edges+canonical.length>cache.edgeLimit){
      limited=true;reason="original edge budget";return null;
    }
    known.set(key,canonical);cache.new_queries.push({state:key,edges:canonical});
    cache.new_edges+=canonical.length;newQueries++;return canonical;
  }
  outer:for(const node of current.states){
    if(Date.now()-startTime>deadlineMs){limited=true;reason="20-second action bound";break;}
    const out=outgoing(node.states);if(out===null)break;
    for(const edge of out){
      const target={states:JSON.parse(edge.to),route:node.route}, k=JSON.stringify(target);
      if(!next.has(k)){if(next.size>=cache.stateLimit){limited=true;reason="1000-state frontier bound";break outer;}next.set(k,target);}
      edges.push({from:JSON.stringify(node),to:k,coefficients:edge.coefficients});
    }
  }
  cache.known=[...known];
  const stage={width:current.width+1,states:[...next.values()],edges,complete:!limited,
    novel_original_state_queries:newQueries,limit_reason:reason};
  return {data:{...data,stages:data.stages.concat(stage),maxDepth:stage.width,
    edgeCount:data.edgeCount+edges.length,limited,exhausted:!limited&&next.size===0,
    continuation:{method:"Novel homogeneous outgoing states only; all saved outgoing relations reused",
      previous_complete_width:current.width,new_width:stage.width,stateLimit:cache.stateLimit,edgeLimit:cache.edgeLimit}},
    cache,summary:{m:data.m,b:data.b,width:stage.width,states:next.size,edges:edges.length,
      newQueries,limited,reason,new_unique_edges:cache.new_edges,total_recorded_original_edges:cache.old_saved_edge_count+cache.new_edges}};
}
