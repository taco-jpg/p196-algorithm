function appendNewAnalysisSuccessors(parent,data,analysis,newEdges){
 const key=w=>JSON.stringify([w.pairs,w.center]),map=new Map(parent.tuples.map(t=>[JSON.stringify([t[0],t[1]]),t])),delta=[];let matches=0;
 function put(input,output){const k=key(input),t=[input.pairs,input.center,output.pairs,output.center],old=map.get(k);if(old){if(JSON.stringify(old)!==JSON.stringify(t))throw Error("Exact saved successor disagreement");matches++;return;}map.set(k,t);delta.push(t);}
 for(const e of newEdges)put(e.input,e.output);
 const paths=[];for(let i=0;i<analysis.relation.parent.length;i++){const p=analysis.relation.parent[i];paths.push(p<0?[]:paths[p].concat(data.edges[analysis.relation.parentEdge[i]]));}
 for(const e of analysis.relation.implications){const p=paths[e.productIndex],t=data.terminalRows[e.terminalIndex];put({pairs:p.map(x=>x.input),center:t.center},{pairs:p.map(x=>x.output).concat(t.extra===null?[]:[t.extra]),center:t.outputCenter});}
 return {cache:{tuples:[...map.values()],counts:{unique_successors:map.size},physical_evaluations:0,product_search_replays:0},delta:{schema:"append-only-saved-successor-cache-delta-v1",prior_entries:parent.tuples.length,added_entries:delta.length,exact_existing_matches:matches,total_entries:map.size,tuples:delta,physical_evaluations:0,old_product_replays:0}};
}
