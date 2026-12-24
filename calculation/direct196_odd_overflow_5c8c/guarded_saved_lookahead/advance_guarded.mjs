// Preserved bounded research implementation. The original transition budget is exhausted.
// Do not invoke outgoing queries again for this checkpoint.

function extendMasksOnly(data, result, deltas) {
  let states=data.stages[data.stages.length-1].states;
  let masks=result.masked_stages[result.masked_stages.length-1].state_masks;
  let depth=data.stages.length;const retained=[];
  for(const st of deltas){
    if(!st.complete)break;
    if(st.width!==depth+1)throw Error("Nonconsecutive saved extension");
    const fi=new Map(states.map((s,i)=>[JSON.stringify(s),i])),ti=new Map(st.states.map((s,i)=>[JSON.stringify(s),i]));
    const next=st.states.map(()=>new Set()), pointers=[];
    for(let ei=0;ei<st.edges.length;ei++){
      const e=st.edges[ei],a=fi.get(e.from),b=ti.get(e.to);
      if(a===undefined||b===undefined)throw Error("Extension edge outside saved layer");
      const bit=(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);
      for(const m of masks[a]){const nm=m|bit;if(!next[b].has(nm))pointers.push([b,nm,a,m,ei]);next[b].add(nm);}
    }
    if(next.some(s=>s.size===0))throw Error("Saved extension has unreachable node");
    masks=next.map(s=>[...s].sort((a,b)=>a-b));states=st.states;depth=st.width;
    retained.push({width:depth,masks,witness_predecessors:pointers});
  }
  return {m:data.m,b:data.b,depth,frontier:states.map((s,i)=>({state:JSON.stringify(s.states),route:s.route,masks:masks[i],source_index:i})),
    extension_masks:retained,stages:[],initial_pruned:false,status:"READY_CONDITIONAL_ON_R_WIDTH_GE47"};
}

function advanceLookaheadCase(input, inputCache, mode="advance", deadlineMs=20000) {
  const start=Date.now(), growth=[1,1,0,0,0,0,1,0,1,0];
  const cache={...inputCache,known:inputCache.known.slice(),novel:inputCache.novel.slice(),partial:inputCache.partial.slice()};
  const known=new Map(cache.known),beforeNovel=cache.novel.length,beforeEdges=cache.recorded_edges;
  const c={...input,stages:input.stages.slice()};
  const out={mode,from_depth:c.depth,width:mode==="prune"?c.depth:c.depth+1,
    complete:false,input_states:c.frontier.length,frontier:[],edges:[],discarded_dead:[],query_events:[],stop:null};
  const targets=new Map(),dead=new Set();
  const expired=()=>Date.now()-start>=deadlineMs;
  function outgoing(key){
    if(known.has(key))return known.get(key);
    if(cache.stop)return null;
    const ports=JSON.parse(key),found=[],unique=new Set();let stop=null,last={a:-1,j:-1};
    function rec(j,x,next,cols){
      if(stop)return;
      last={a:cols[0],j};
      if(expired()){stop="20-second action bound";return;}
      if(j===10){
        if(x===0||x===11){
          const edge={to:JSON.stringify(next),coefficients:cols},ek=JSON.stringify(edge);
          if(!unique.has(ek)){
            if(cache.recorded_edges>=cache.edge_limit){stop="20000 recorded-edge bound";return;}
            unique.add(ek);found.push(edge);cache.recorded_edges++;
          }
        }
        return;
      }
      const [lo,hi,de]=ports[j];
      for(let nh=0;nh<=1;nh++){
        if(Math.floor((x+nh)/10)!==hi)continue;
        const y=(x+lo)%10+(growth[j]?de:(x+nh)%10);
        rec(j+1,y,next.concat([[Math.floor((x+lo)/10),nh,growth[j]?(x+nh)%10:0]]),cols.concat(y));
        if(stop)return;
      }
    }
    for(let a=0;a<=18&&!stop;a++)rec(0,a,[],[a]);
    found.sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)));
    const record={state:key,edges:found,complete:!stop,last_cursor:last,
      purpose:"Unknown outgoing relation queried for guarded live-column lookahead",mode,case:[c.m,c.b],boundary:out.width};
    if(stop){
      cache.partial.push(record);cache.stop=stop;out.query_events.push({state:key,status:"partial",edges:found.length,reason:stop});return null;
    }
    known.set(key,found);cache.novel.push(record);
    out.query_events.push({state:key,status:"complete",edges:found.length});
    return found;
  }
  function admit(key){
    if(out.width<23){
      const es=outgoing(key);if(es===null)return null;
      if(es.length===0){dead.add(key);return false;}
    }
    return true;
  }
  if(cache.stop){out.stop=cache.stop;}
  else if(out.width>23){out.stop="Guarded lookahead ends at boundary23";}
  else outer:for(let fi=0;fi<c.frontier.length;fi++){
    if(expired()){out.stop="20-second action bound";break;}
    const source=c.frontier[fi];
    if(mode==="prune"){
      const ok=admit(source.state);if(ok===null){out.stop=cache.stop;break;}
      if(!ok)continue;
      if(!targets.has(source.state)&&targets.size>=cache.frontier_limit){out.stop="1000 retained-frontier bound";break;}
      targets.set(source.state,JSON.parse(JSON.stringify(source)));
      continue;
    }
    const es=outgoing(source.state);if(es===null){out.stop=cache.stop;break;}
    for(let ei=0;ei<es.length;ei++){
      const edge=es[ei],ok=admit(edge.to);
      if(ok===null){out.stop=cache.stop;break outer;}
      if(!ok)continue;
      if(!targets.has(edge.to)){
        if(targets.size>=cache.frontier_limit){out.stop="1000 retained-frontier bound";break outer;}
        targets.set(edge.to,{state:edge.to,masks:[],witnesses:[]});
      }
      const t=targets.get(edge.to),maskBits=(edge.coefficients[3]>=10?1:0)|(edge.coefficients[5]>=10?2:0)|(edge.coefficients[7]>=10?4:0);
      for(const mask of source.masks){
        const nm=mask|maskBits;
        if(!t.masks.includes(nm)){t.masks.push(nm);t.witnesses.push({mask:nm,from_index:fi,from_mask:mask,edge_index:ei});}
      }
      out.edges.push({from:source.state,to:edge.to,coefficients:edge.coefficients,from_index:fi,cached_edge_index:ei});
    }
  }
  out.frontier=[...targets.values()];out.discarded_dead=[...dead];out.complete=out.stop===null;
  out.summary={m:c.m,b:c.b,mode,width:out.width,states:out.frontier.length,edges:out.edges.length,
    discarded_dead:out.discarded_dead.length,new_complete_queries:cache.novel.length-beforeNovel,
    new_recorded_edges:cache.recorded_edges-beforeEdges,total_recorded_edges:cache.recorded_edges,
    complete:out.complete,stop:out.stop,elapsed_ms:Date.now()-start,
    mask_histogram:out.frontier.reduce((h,n)=>{for(const m of n.masks)h[m]++;return h;},Array(8).fill(0))};
  c.stages.push(out);
  if(out.complete){c.depth=out.width;c.frontier=out.frontier;c.initial_pruned=true;c.status=c.frontier.length===0?"EMPTY_BEFORE_REQUIRED_DEPTH":c.depth===23?"REACHED_REQUIRED_DEPTH":"READY";}
  else c.status="PARTIAL_STOP_NO_EXCLUSION";
  cache.known=[...known];
  return {caseData:c,cache,summary:out.summary};
}

function finiteDeadRanks(knownPairs){
  const known=new Map(knownPairs),rev=new Map(),remaining=new Map(),maxChild=new Map(),rank=new Map(),q=[];
  for(const [s,es]of known){
    const next=[...new Set(es.map(e=>e.to))];remaining.set(s,next.length);maxChild.set(s,0);
    if(next.length===0){rank.set(s,0);q.push(s);}
    for(const t of next){if(!rev.has(t))rev.set(t,[]);rev.get(t).push(s);}
  }
  for(let h=0;h<q.length;h++){
    const t=q[h],d=rank.get(t);
    for(const s of rev.get(t)||[]){
      if(rank.has(s))continue;
      remaining.set(s,remaining.get(s)-1);maxChild.set(s,Math.max(maxChild.get(s),d));
      if(remaining.get(s)===0){rank.set(s,maxChild.get(s)+1);q.push(s);}
    }
  }
  return {ranks:[...rank],histogram:[...rank.values()].reduce((h,r)=>(h[r]=(h[r]||0)+1,h),{}),known:known.size};
}

function pruneByCachedFiniteRank(input, ranks) {
  const rank=new Map(ranks),remaining=23-input.depth;
  if(remaining<=0)return input;
  const kept=[],indices=[],removed=[];
  input.frontier.forEach((n,i)=>{
    const r=rank.get(n.state);
    if(r!==undefined&&r<remaining)removed.push({state:n.state,rank:r,input_index:i});
    else{kept.push(n);indices.push(i);}
  });
  const stage={mode:"finite-dead-rank",width:input.depth,complete:true,input_states:input.frontier.length,
    required_further_columns:remaining,kept_source_indices:indices,frontier:kept,discarded:removed,
    summary:{m:input.m,b:input.b,mode:"finite-dead-rank",width:input.depth,states:kept.length,
      removed:removed.length,max_removed_rank:removed.length?Math.max(...removed.map(x=>x.rank)):null,
      original_queries:0,complete:true}};
  return {...input,frontier:kept,stages:input.stages.concat(stage),
    status:kept.length?"READY":"EMPTY_BEFORE_REQUIRED_DEPTH"};
}

export { extendMasksOnly, advanceLookaheadCase, finiteDeadRanks, pruneByCachedFiniteRank };
