return (function (input) {
  const key = w => JSON.stringify(w);
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const rows = new Map(input.saved.rows.map(r => [key(r.target), r]));
  const ranks = new Map(input.saved.ranked.map(r => [key(r.word), r]));
  if (rows.size !== 778 || ranks.size !== 334) throw Error("saved source counts");
  const Ls = [[7,13,12,11,14,8], [7,13,12,11,14,9]];
  const correlated = Ls.map(L => {
    const row = rows.get(key(L)); if (!row) throw Error("missing L row");
    const inspected = input.saved.inspection.find(x => same(x.target,L));
    if (!inspected || !same(row.predecessors, inspected.parents.map(x=>x.word))) throw Error("inspection row differs");
    return {L, allM:row.predecessors, excluded:row.predecessors.filter(w=>ranks.has(key(w))),
      surviving:row.predecessors.filter(w=>!ranks.has(key(w)))};
  });
  const roots = [...new Map(correlated.flatMap(x=>x.excluded).map(w=>[key(w),w])).values()];
  const selected = new Map(); const queue = roots.slice();
  while (queue.length) {
    const word = queue.shift(), k = key(word);
    if (selected.has(k)) continue;
    const node = ranks.get(k), row = rows.get(k);
    if (!node || !row) throw Error("saved closure node missing " + k);
    if (!same(node.predecessors,row.predecessors)) throw Error("saved rank row differs " + k);
    for (const child of node.predecessors) {
      const cn = ranks.get(key(child));
      if (!cn || !(cn.rank < node.rank)) throw Error("saved rank inequality fails " + k);
      queue.push(child);
    }
    selected.set(k,{word,rank:node.rank,predecessors:node.predecessors});
  }
  const oldBlock=input.rank78_source.slice(input.rank78_source.indexOf("def rankTree"),input.rank78_source.indexOf("private theorem row_"));
  const oldNodes=[...oldBlock.matchAll(/RankTree\.node\s+(\d+)\s+(\[[^\]]*\])\s+(\d+)/g)].map(m=>({pivot:Number(m[1]),word:JSON.parse(m[2]),rank:Number(m[3])}));
  if(oldNodes.length!==78) throw Error("old78 parser");
  const oldMap=new Map(oldNodes.map(n=>[key(n.word),n]));
  const nodes=[...selected.values()].sort((a,b)=>key(a.word).localeCompare(key(b.word)));
  const reused=nodes.filter(n=>oldMap.has(key(n.word)));
  for (const n of reused) if (oldMap.get(key(n.word)).rank!==n.rank) throw Error("old rank differs");
  const maxRootRank=Math.max(...roots.map(w=>ranks.get(key(w)).rank));
  return {schema:"support388-M-selected-saved-closure-v1", status:"SAVED_DATA_SELECTION_NO_NEW_INVERSE_OR_RANK",
    source_rows:778,source_ranks:334,twoLTargets:Ls,correlated,
    excludedM:roots.map(w=>({word:w,rank:ranks.get(key(w)).rank})),
    survivingLMPairs:correlated.flatMap(x=>x.surviving.map(M=>[x.L,M])),
    nodes,old_rank78_reuse:reused,maxRootRank,public_time_bound:51+maxRootRank,
    selection_counts:{roots:roots.length,nodes:nodes.length,edges:nodes.reduce((s,n)=>s+n.predecessors.length,0),
      reused78:reused.length,new_nodes:nodes.length-reused.length,correlated_survivors:correlated.reduce((s,x)=>s+x.surviving.length,0)},
    inverse_executions:0,rank_recomputations:0,native_executions:0};
})(input);