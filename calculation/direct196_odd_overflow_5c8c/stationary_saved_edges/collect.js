function collectStationaryTailInputs(cases) {
  const known=new Map(), seeds=[];
  for(const data of cases){
    const start=data.m+5;
    const key=n=>JSON.stringify(n.states);
    seeds.push({m:data.m,b:data.b,boundary:start,states:data.stages[start-1].states.map(key)});
    for(let boundary=start;boundary<data.stages.length;boundary++){
      const previous=data.stages[boundary-1], next=data.stages[boundary];
      if(!previous.complete||!next.complete)continue;
      const outgoing=new Map(previous.states.map(n=>[key(n),[]]));
      for(const edge of next.edges){
        const f=key(JSON.parse(edge.from)), t=key(JSON.parse(edge.to));
        outgoing.get(f).push({to:t,coefficients:edge.coefficients});
      }
      for(const [from,edges] of outgoing){
        const canonical=[...new Map(edges.map(e=>[JSON.stringify(e),e])).values()]
          .sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)));
        const old=known.get(from);
        if(old && JSON.stringify(old)!==JSON.stringify(canonical))
          throw Error("Inconsistent complete homogeneous outgoing relation");
        known.set(from,canonical);
      }
    }
  }
  const reached=new Set(seeds.flatMap(s=>s.states)), queue=[...reached], unknown=new Set();
  for(let i=0;i<queue.length;i++){
    const from=queue[i], edges=known.get(from);
    if(!edges){unknown.add(from);continue;}
    for(const edge of edges)if(!reached.has(edge.to)){reached.add(edge.to);queue.push(edge.to);}
  }
  return {status:"SAVED_EDGES_ONLY_NO_NEW_ENUMERATION",known:[...known],seeds,
    reachable:[...reached],unknown:[...unknown]};
}
