export function inspectTenSavedSix(graph, cases, old6, old5, elevenRanks) {
  const starts=[...new Set(cases.flatMap(c=>c[3].map(w=>w.join(","))))];
  const memo=new Map(),active=new Set();
  function rank(k) {
    if(memo.has(k))return memo.get(k);
    const row=graph[k];if(!row||active.has(k))return null;
    active.add(k);let r=0;
    for(const child of row.sources){const c=rank(child);if(c===null){r=null;break;}r=Math.max(r,c+1);}
    active.delete(k);memo.set(k,r);return r;
  }
  const reports=starts.map(start=>{
    const depth=start.split(",")[1]==="7"?2:4;let paths=[[start]];
    for(let d=0;d<depth;d++)paths=paths.flatMap(path=>{
      const node=graph[path.at(-1)];if(!node)throw Error("Missing chain "+path.at(-1));
      return node.sources.map(s=>path.concat(s));
    });
    return{start,ng_steps:depth,paths:paths.map(path=>({
      words:path.map(k=>k.split(",").map(Number)),
      edge_carries:path.slice(0,-1).map(k=>[...new Set(graph[k].rows.map(r=>r.carry))]),
      at_end_rank:rank(path.at(-1)),
      fork:graph[path.at(-1)].sources.map(k=>({word:k.split(",").map(Number),rank:rank(k)}))
    }))};
  });
  const forks=[...new Set(reports.flatMap(r=>r.paths.flatMap(p=>p.fork.map(x=>x.word.join(",")))))];
  const roots=[...new Set(reports.flatMap(r=>r.paths.flatMap(p=>[
    ...(p.at_end_rank!==null?[p.words.at(-1).join(",")]:[]),
    ...p.fork.filter(z=>z.rank!==null).map(z=>z.word.join(","))
  ])))],closed={};
  function collect(k){if(closed[k])return;if(rank(k)===null)throw Error("Incomplete "+k);
    closed[k]=graph[k];graph[k].sources.forEach(collect);}
  roots.forEach(collect);
  const b6=Object.keys(closed).filter(k=>old6[k]!==undefined);
  const b5=Object.keys(closed).filter(k=>old5[k.split(",").slice(0,5).join(",")]!==undefined);
  const be=Object.keys(closed).filter(k=>elevenRanks[k]!==undefined);
  const fresh=Object.keys(closed).filter(k=>!b6.includes(k)&&!b5.includes(k)&&!be.includes(k));
  const chains=[...new Set(reports.flatMap(r=>r.paths.flatMap(p=>p.words.map(w=>w.join(",")))))];
  chains.forEach(rank);
  const transitionCases=chains.filter(k=>rank(k)===null).map(k=>{
    const row=graph[k],opts=row.sources.filter(q=>rank(q)===null);
    const carries=[...new Set(row.rows.filter(p=>opts.includes(p.source.join(","))).map(p=>p.carry))];
    if(carries.length!==1)throw Error("Mixed survivor growth "+k);
    return[k.split(",").map(Number),carries[0],opts.map(q=>q.split(",").map(Number))];
  });
  const open=forks.filter(k=>rank(k)===null);
  function missingPath(start){const queue=[[start]],seen=new Set([start]);
    for(let j=0;j<queue.length;j++){const path=queue[j],row=graph[path.at(-1)];
      if(!row)return path;for(const c of row.sources)if(!seen.has(c)){seen.add(c);queue.push(path.concat(c));}}
    return null;}
  return{schema:"p196-r91-ten-six-lift-saved-v1",status:"COMPUTATIONAL_ONLY",
    summary:{distinct_F6:starts.length,correlated_F6:cases.reduce((n,c)=>n+c[3].length,0),
      chain_paths:reports.reduce((n,r)=>n+r.paths.length,0),chain_nodes:chains.length,
      distinct_forks:forks.length,closed_forks:forks.length-open.length,open_forks:open.length,
      closed_union:Object.keys(closed).length,borrowed_earlier_six:b6.length,
      borrowed_earlier_five:b5.length,borrowed_pending_eleven:be.length,
      new_rank_rows:fresh.length,max_rank:Math.max(...roots.map(rank)),
      new_inverse_queries:0,new_orbit_queries:0,native_processes:0},
    reports,transition_cases:transitionCases,chain_rank:Object.fromEntries(chains.map(k=>[k,rank(k)])),complete_nodes:Object.fromEntries([...new Set([...Object.keys(closed),...chains])].map(k=>[k,graph[k]])),
    rank:Object.fromEntries(Object.keys(closed).map(k=>[k,rank(k)])),
    closed_roots:roots.map(k=>({word:k.split(",").map(Number),rank:rank(k)})),
    open_words:open.map(k=>k.split(",").map(Number)),borrow_earlier_six:b6,
    borrow_earlier_five:b5,borrow_pending_eleven:be,new_rank_keys:fresh,
    boundaries:open.map(k=>{const path=missingPath(k);return{start:k,missing:path?.at(-1)??null,path,
      records:path?path.slice(0,-1).map(p=>graph[p]):[]};})};
}
