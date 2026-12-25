// Saved-data analysis only. No inverse generator, network request, or new row query.
// Direction: target -> predecessor, exactly as the saved prefixPredecessors rows.
const wordKey = w => w.join(",");
const wordOf = k => k.split(",").map(Number);
const encode = w => w.reduce((n,x) => 19*n+x,0);
const compareKeys = (a,b) => encode(wordOf(a))-encode(wordOf(b));
const bitPack = a => a.reduce((n,b,i)=>n+b*2**i,0);
const portKey = p => [encode(p.source),p.carry,bitPack(p.low),bitPack(p.back)].join("/");
const sorted = xs => [...xs].sort(compareKeys);
const widthFivePossible = w => w[0]===w[4] && w[1]===w[3] && w[2]%2===0;
function decodeWord(id) {
  const w=Array(5);
  for(let i=4;i>=0;i--){w[i]=id%19;id=Math.floor(id/19);}
  if(id!==0) throw Error("Packed word exceeds five coefficients");
  return w;
}
function decodePackedNode(row) {
  const [id,depth,width,ports]=row;
  return {target:decodeWord(id),depth,minimum_admissible_width:width,
    rows:ports.map(([s,carry,l,b])=>({source:decodeWord(s),carry,
      low:Array.from({length:6},(_,i)=>(l>>i)&1),
      back:Array.from({length:6},(_,i)=>(b>>i)&1)}))};
}
function assertWord(w) {
  if(!Array.isArray(w)||w.length!==5||w.some(x=>!Number.isInteger(x)||x<0||x>18))
    throw Error("Invalid saved five-prefix word");
}
function validatePort(target,p) {
  assertWord(p.source);
  if(![0,1].includes(p.carry)||p.low.length!==6||p.back.length!==6||
    [...p.low,...p.back].some(x=>x!==0&&x!==1)||
    p.low[0]!==0||p.back[0]!==p.carry) throw Error("Invalid saved carry port");
  for(let i=0;i<5;i++){
    const x=p.source[i];
    if(Math.floor((x+p.low[i])/10)!==p.low[i+1]||
       Math.floor((x+p.back[i+1])/10)!==p.back[i]) throw Error("Saved carry recurrence mismatch");
    const out=p.carry===0?(x+p.low[i])%10+(x+p.back[i+1])%10:
      i===0?x%10+1:(x+p.low[i])%10+(p.source[i-1]+p.back[i])%10;
    if(out!==target[i])throw Error("Saved emitted coefficient mismatch");
  }
}
function assembleSavedGraph(input) {
  const graph=new Map(),provenance=new Map(),duplicates=[],counts=[];
  function add(name,records){
    let added=0;
    for(const node of records){
      assertWord(node.target);for(const p of node.rows)validatePort(node.target,p);
      const key=wordKey(node.target),ports=node.rows.map(portKey).sort();
      if(new Set(ports).size!==ports.length)throw Error("Duplicate identical carry port in "+key);
      if(graph.has(key)){
        const old=graph.get(key);
        if(JSON.stringify(old.rows.map(portKey).sort())!==JSON.stringify(ports)||
           old.minimum_admissible_width!==node.minimum_admissible_width)
          throw Error("Conflicting complete cached row "+key);
        duplicates.push({word:node.target,origins:[...provenance.get(key),name]});
        provenance.get(key).push(name);
      } else {
        const sources=sorted(new Set(node.rows.map(p=>wordKey(p.source))));
        if(node.sources&&JSON.stringify(sorted(new Set(node.sources)))!==JSON.stringify(sources))
          throw Error("Saved deduplicated source list mismatch "+key);
        graph.set(key,{...node,sources});provenance.set(key,[name]);added++;
      }
    }
    counts.push({input:name,rows:records.length,added});
  }
  add("base",input.base.graph.map(decodePackedNode));
  add("delta",input.delta.new_graph.map(decodePackedNode));
  for(const name of ["first256","prior512","first768","ray","prior256","prior4096","latest"])
    add(name,input[name].new_rows);
  return {graph,provenance,duplicates,counts};
}
function reachable(graph,root,stopAtWidthFive=false) {
  const seen=new Set([root]),parent=new Map([[root,null]]),distance=new Map([[root,0]]),queue=[root];
  const missing=new Set(),short=new Set(),empty=new Set();
  for(let head=0;head<queue.length;head++){
    const key=queue[head],node=graph.get(key);
    if(widthFivePossible(wordOf(key))){
      short.add(key);if(stopAtWidthFive)continue;
    }
    if(!node){missing.add(key);continue;}
    if(node.rows.length===0)empty.add(key);
    for(const q of node.sources)if(!seen.has(q)){
      seen.add(q);parent.set(q,key);distance.set(q,distance.get(key)+1);queue.push(q);
    }
  }
  return {seen,parent,distance,missing,short,empty};
}
function pathTo(reach,key) {
  if(!reach.seen.has(key))return null;
  const path=[];for(let k=key;k!==null;k=reach.parent.get(k))path.push(k);
  return path.reverse();
}
function edgeRecords(graph,provenance,path) {
  if(path===null)return null;
  return path.slice(0,-1).map((from,i)=>{
    const to=path[i+1],node=graph.get(from);
    return {target:wordOf(from),source:wordOf(to),origins:provenance.get(from),
      ports:node.rows.filter(p=>wordKey(p.source)===to)};
  });
}
function components(graph,vertices) {
  const cached=sorted([...vertices].filter(k=>graph.has(k))),present=new Set(cached);
  const adjacency=new Map(cached.map(k=>[k,graph.get(k).sources.filter(q=>present.has(q))]));
  const reverse=new Map(cached.map(k=>[k,[]]));
  for(const [p,qs]of adjacency)for(const q of qs)reverse.get(q).push(p);
  const seen=new Set(),finish=[];
  for(const seed of cached)if(!seen.has(seed)){
    seen.add(seed);const stack=[[seed,0]];
    while(stack.length){
      const frame=stack[stack.length-1],qs=adjacency.get(frame[0]);
      if(frame[1]<qs.length){const q=qs[frame[1]++];if(!seen.has(q)){seen.add(q);stack.push([q,0]);}}
      else {finish.push(frame[0]);stack.pop();}
    }
  }
  const assigned=new Set(),parts=[];
  for(const seed of finish.reverse())if(!assigned.has(seed)){
    const members=[],stack=[seed];assigned.add(seed);
    while(stack.length){const p=stack.pop();members.push(p);for(const q of reverse.get(p))
      if(!assigned.has(q)){assigned.add(q);stack.push(q);}}
    parts.push(sorted(members));
  }
  parts.sort((a,b)=>compareKeys(a[0],b[0]));
  const id=new Map();parts.forEach((part,i)=>part.forEach(k=>id.set(k,i)));
  return {parts,id,adjacency,reverse};
}

export function analyzeSavedAdjacency(input, inputPins) {
  const {graph,provenance,duplicates,counts}=assembleSavedGraph(input);
  const roots={S:"9,9,0,17,11",Q:"10,8,10,8,17"};
  const reach=Object.fromEntries(Object.entries(roots).map(([n,k])=>[n,reachable(graph,k)]));
  const stopShort=Object.fromEntries(Object.entries(roots).map(([n,k])=>[n,reachable(graph,k,true)]));
  const union=reach.Q.seen;
  if([...reach.S.seen].some(k=>!union.has(k)))throw Error("S not reachable within Q subset");
  const comp=components(graph,union);
  const cyclic=comp.parts.filter(p=>p.length>1||graph.get(p[0]).sources.includes(p[0]));
  const cycle=input.latest.outputs[0].cycle.slice(0,-1);
  if(cycle.length!==9||new Set(cycle).size!==9)throw Error("Expected frozen named nine-cycle");
  const cycleSet=new Set(cycle),cone=reachable(graph,cycle[0]);
  const toId=k=>encode(wordOf(k)),ids=xs=>sorted(xs).map(toId);
  const namedRows=cycle.map((k,i)=>{
    const node=graph.get(k),next=cycle[(i+1)%cycle.length];
    const internal=node.rows.filter(p=>wordKey(p.source)===next);
    if(internal.length===0)throw Error("Frozen named cycle edge absent");
    return {phase:i,target:node.target,named_next:wordOf(next),
      minimum_admissible_width:node.minimum_admissible_width,origins:provenance.get(k),
      complete_ports:node.rows,named_edge_port_indices:node.rows.map((p,j)=>wordKey(p.source)===next?j:-1).filter(j=>j>=0),
      exits:node.sources.filter(q=>q!==next).map(q=>{
        const r=reachable(graph,q),hasCycle=cyclic.some(p=>p.some(k=>r.seen.has(k)));
        return {word:wordOf(q),cached:graph.has(q),port_indices:node.rows.map((p,j)=>wordKey(p.source)===q?j:-1).filter(j=>j>=0),
          cached_descendants:ids([...r.seen].filter(k=>graph.has(k))),missing_descendants:ids(r.missing),
          possible_width5_descendants:ids(r.short),returns_to_named_cycle_in_saved_graph:cycle.some(k=>r.seen.has(k)),
          reaches_any_saved_cyclic_component:hasCycle,
          closed_acyclic_in_saved_graph:r.missing.size===0&&r.short.size===0&&!hasCycle};
      })};
  });
  const exits=namedRows.flatMap(p=>p.exits.map(e=>({phase:p.phase,...e})));
  const incomingMissing=new Map([...reach.Q.missing].map(k=>[k,[]]));
  for(const p of sorted(union))if(graph.has(p))for(const q of graph.get(p).sources)
    if(incomingMissing.has(q))incomingMissing.get(q).push({
      target:toId(p),origin:provenance.get(p),
      port_indices:graph.get(p).rows.map((r,i)=>wordKey(r.source)===q?i:-1).filter(i=>i>=0)});
  const originalBoundary=new Set(input.delta.metadata.boundary);
  const savedShort=new Set([...input.base.shortBoundary,...input.delta.metadata.shortBoundary]);
  for(const name of ["first256","prior512","first768","prior256","prior4096","latest"])
    for(const o of input[name].outputs)
      for(const b of o.boundaries||[])if(b.reason==="possible_width5")savedShort.add(wordKey(b.word));
  const frontier=sorted(reach.Q.missing).map(k=>({
    word:wordOf(k),id:toId(k),complete_cached_row:false,
    reachable_from_S:reach.S.seen.has(k),distance_S:reach.S.distance.get(k)??null,
    distance_Q:reach.Q.distance.get(k),possible_width5:widthFivePossible(wordOf(k)),
    explicitly_saved_short_boundary:savedShort.has(k),
    in_original_R91_boundary:originalBoundary.has(k),
    reachable_from_named_cycle:cone.seen.has(k),
    incoming_cached_rows:incomingMissing.get(k)
  }));
  const rootReports=Object.fromEntries(Object.entries(reach).map(([name,r])=>{
    const cached=[...r.seen].filter(k=>graph.has(k));
    const originCounts={};
    for(const k of cached)for(const origin of provenance.get(k))originCounts[origin]=(originCounts[origin]||0)+1;
    return [name,{root:wordOf(roots[name]),reachable_word_count:r.seen.size,
      complete_cached_target_count:cached.length,missing_target_count:r.missing.size,
      missing_long_prefix_count:[...r.missing].filter(k=>!widthFivePossible(wordOf(k))).length,
      possible_width5_count:r.short.size,empty_complete_row_count:r.empty.size,
      cached_unique_arrows:cached.reduce((n,k)=>n+graph.get(k).sources.length,0),
      cached_port_witnesses:cached.reduce((n,k)=>n+graph.get(k).rows.length,0),
      original_and_continuation_counts:originCounts,
      shortest_named_cycle_entry_edges:r.distance.get(cycle[0]),
      stopping_at_possible_width5_changes_reachable_set:r.seen.size!==stopShort[name].seen.size||
        [...r.seen].some(k=>!stopShort[name].seen.has(k)),
      missing_word_ids:ids(r.missing),empty_row_ids:ids(r.empty),
      reachable_accepted_R91_nine_root_words:[[1,7,15,10,6],[1,7,15,10,7],[1,7,15,10,8],[1,7,15,10,9],
        [1,7,15,11,4],[1,7,15,11,5],[1,7,15,11,6],[1,7,15,11,7],[1,7,15,11,8]].filter(w=>r.seen.has(wordKey(w)))}];
  }));
  // Independent acyclicity cross-check after removing the exact named SCC vertices.
  const outside=sorted([...union].filter(k=>graph.has(k)&&!cycleSet.has(k))),outSet=new Set(outside);
  const indegree=new Map(outside.map(k=>[k,0]));
  for(const p of outside)for(const q of graph.get(p).sources)if(outSet.has(q))indegree.set(q,indegree.get(q)+1);
  const queue=outside.filter(k=>indegree.get(k)===0);
  for(let i=0;i<queue.length;i++)for(const q of graph.get(queue[i]).sources)if(outSet.has(q)){
    indegree.set(q,indegree.get(q)-1);if(indegree.get(q)===0)queue.push(q);
  }
  const coneKnown=sorted([...cone.seen].filter(k=>graph.has(k)));
  const result={
    schema:"p196-r93-saved-sq-adjacency-scc-v1",
    status:"COMPUTATIONAL_SAVED_PREFIX_GRAPH_ONLY",
    input_pins:inputPins,direction:"target -> predecessor",
    encoding:"Word IDs are fixed-length five-coefficient base19 encodings. Port indices refer to the original ordered complete row.",
    actions:{inverse_queries:0,new_complete_rows:0,native_invocations:0,ref_mutations:0},
    merge:{complete_target_count:graph.size,counts,duplicate_complete_rows:duplicates},
    root_reports:rootReports,
    shared_reachability:{S_is_subset_of_Q:true,Q_only_word_ids:ids([...union].filter(k=>!reach.S.seen.has(k)))},
    reachable_cached_adjacency:sorted([...union].filter(k=>graph.has(k))).map(k=>[
      toId(k),graph.get(k).minimum_admissible_width,graph.get(k).sources.map(toId),provenance.get(k)]),
    cached_strong_components:comp.parts.map(p=>[toId(p[0]),ids(p)]),
    cached_cyclic_components:cyclic.map(p=>({
      representative:wordOf(p[0]),members:p.map(wordOf),
      unique_internal_arrows:p.flatMap(k=>graph.get(k).sources.filter(q=>p.includes(q)).map(q=>[toId(k),toId(q)]))
    })),
    independent_acyclicity_check:{removed_named_vertices:cycle.length,remaining_cached_vertices:outside.length,
      topological_elimination_count:queue.length,acyclic:queue.length===outside.length},
    named_cycle:{
      phases:cycle.map(wordOf),rows:namedRows,
      phase_port_counts:namedRows.map(p=>p.complete_ports.length),
      named_edge_port_counts:namedRows.map(p=>p.named_edge_port_indices.length),
      exit_count:exits.length,known_closed_exit_count:exits.filter(e=>e.closed_acyclic_in_saved_graph).length,
      missing_exit_count:exits.filter(e=>!e.cached).length,
      cached_returning_exit_count:exits.filter(e=>e.returns_to_named_cycle_in_saved_graph).length,
      cone:{reachable_words:cone.seen.size,cached_targets:coneKnown.length,missing_targets:cone.missing.size,
        empty_rows:cone.empty.size,possible_width5:cone.short.size},
      complete_cone_rows:coneKnown.map(k=>({target:graph.get(k).target,
        minimum_admissible_width:graph.get(k).minimum_admissible_width,
        rows:graph.get(k).rows,origins:provenance.get(k)})),
      unexpanded_exit_obligations:frontier.filter(x=>cone.seen.has(wordKey(x.word))),
      shortest_entry_paths:{S:edgeRecords(graph,provenance,pathTo(reach.S,cycle[0])),
        Q:edgeRecords(graph,provenance,pathTo(reach.Q,cycle[0]))}
    },
    unexpanded_frontier:frontier,
    limits:[
      "Missing target rows have unknown adjacency. They are not empty or closed rows.",
      "The cyclic-component claim concerns only the reachable graph induced by complete cached targets. Missing rows may enlarge that component or introduce further cycles.",
      "Potential width5 boundaries require a separate physical short-width obligation even if later adjacency becomes available.",
      "The restricted sixth-column lift controls paths following the nine named phases. It does not eliminate phase exits, other routes, or all sixth-column ancestry.",
      "No full-word realization, actual196 membership, orbit nontermination, or new Lean acceptance is inferred."
    ]
  };
  return result;
}
