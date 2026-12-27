function selectNewImplications(data,result,corpus,limit){
 const existing=new Set(corpus.implications.map(e=>JSON.stringify([e.input.pairs,e.input.center,e.output.pairs,e.output.center])));
 const out=[];const K=11,T=result.candidate.terminals;
 for(const imp of result.relation.implications){
  if(!T[Math.floor(imp.from/K)][imp.from%K]||T[Math.floor(imp.to/K)][imp.to%K])continue;
  let i=imp.productIndex;const path=[];while(result.relation.parent[i]!==-1){path.push(data.edges[result.relation.parentEdge[i]]);i=result.relation.parent[i];}path.reverse();const t=data.terminalRows[imp.terminalIndex];
  const input={pairs:path.map(e=>e.input),center:t.center},output={pairs:path.map(e=>e.output).concat(t.extra===null?[]:[t.extra]),center:t.outputCenter};
  const key=JSON.stringify([input.pairs,input.center,output.pairs,output.center]);if(existing.has(key))continue;
  existing.add(key);out.push({input,output,provenance:"new current-candidate product counterexample",productIndex:imp.productIndex,terminalIndex:imp.terminalIndex,fromSlot:imp.from,toSlot:imp.to});if(out.length===limit)break;
 }
 return out;
}