function assembleSavedSuccessorCache(data,analyses,physicalTuples,newEdges){
 const key=w=>JSON.stringify([w.pairs,w.center]),map=new Map();let inserted=0,matched=0;
 function put(input,output){const k=key(input),old=map.get(k);if(old){if(key(old.output)!==key(output))throw Error("Retained successor disagreement");matched++;return;}map.set(k,{input,output});inserted++;}
 for(const e of physicalTuples)put({pairs:e[0],center:e[1]},{pairs:e[2],center:e[3]});for(const e of newEdges)put(e.input,e.output);
 for(const a of analyses){const paths=[];for(let i=0;i<a.relation.parent.length;i++){const p=a.relation.parent[i];paths.push(p===-1?[]:paths[p].concat(data.edges[a.relation.parentEdge[i]]));}
  for(const imp of a.relation.implications){const path=paths[imp.productIndex],t=data.terminalRows[imp.terminalIndex];put({pairs:path.map(e=>e.input),center:t.center},{pairs:path.map(e=>e.output).concat(t.extra===null?[]:[t.extra]),center:t.outputCenter});}}
 return{tuples:[...map.values()].map(e=>[e.input.pairs,e.input.center,e.output.pairs,e.output.center]).sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b))),counts:{unique_successors:inserted,duplicate_equal_data_records:matched},physical_evaluations:0,product_search_replays:0};
}