function savedClosedRanks(graph) {
  const need={}, parents={}, rank={}, queue=[];
  for (const [p,row] of Object.entries(graph)) {
    const sources=[...new Set(row.sources)]; need[p]=sources.length;
    for(const q of sources)(parents[q]??=[]).push(p);
    if(sources.length===0){rank[p]=0;queue.push(p);}
  }
  for(let i=0;i<queue.length;i++){
    const q=queue[i];
    for(const p of parents[q]??[])if(--need[p]===0){
      rank[p]=1+Math.max(...graph[p].sources.map(k=>rank[k]));queue.push(p);
    }
  }
  return rank;
}
export { savedClosedRanks };
