function extendHornCorpusWithSavedFailures(current,analysis,data){
 const corpus=JSON.parse(JSON.stringify(current)),children=Array.from({length:corpus.nodes.length},()=>({})),key=e=>JSON.stringify([e.input.pairs,e.input.center,e.output.pairs,e.output.center]);
 for(let i=1;i<corpus.nodes.length;i++){const n=corpus.nodes[i];children[n.parent][n.symbol]=i;}
 function insert(w){let node=0;for(const q of w.pairs){if(children[node][q]===undefined){children[node][q]=corpus.nodes.length;corpus.nodes.push({parent:node,symbol:q});children.push({});}node=children[node][q];}return{...w,node,slot:w.center===null?0:w.center/2+1};}
 const seen=new Set(corpus.implications.map(key)),paths=[],added=[];let currentFailures=0;
 for(let i=0;i<analysis.relation.parent.length;i++){const p=analysis.relation.parent[i];paths.push(p<0?[]:paths[p].concat(data.edges[analysis.relation.parentEdge[i]]));}
 for(const e of analysis.relation.implications){if(!analysis.candidate.terminals[Math.floor(e.from/11)][e.from%11]||analysis.candidate.terminals[Math.floor(e.to/11)][e.to%11])continue;currentFailures++;const p=paths[e.productIndex],t=data.terminalRows[e.terminalIndex],edge={input:{pairs:p.map(x=>x.input),center:t.center},output:{pairs:p.map(x=>x.output).concat(t.extra===null?[]:[t.extra]),center:t.outputCenter},provenance:{kind:"SAVED_42_STATE_CLOSURE_FAILURE_AS_CONDITIONAL_HORN",source_commit:"827b524888611aa425093a7414b3331bc35f4c18",from_state_slot:e.from,to_state_slot:e.to,product_index:e.productIndex,terminal_index:e.terminalIndex}};
  if(!seen.has(key(edge))){seen.add(key(edge));const row={...edge,input:insert(edge.input),output:insert(edge.output)};corpus.implications.push(row);added.push(row);}
 }
 if(currentFailures!==analysis.candidateClosureViolationCount||currentFailures!==3173)throw Error("Saved current failure count mismatch");
 corpus.state_count_policy="protected initial class and complete one-step-Bad language exclusion; all prior obligations retained; no fixed upper bound";
 return{corpus,added,coverage:{prior_Horns:current.implications.length,current_failed_Horns:currentFailures,new_Horns:added.length,total_Horns:corpus.implications.length,positive_words:corpus.positives.length,negative_words:corpus.negatives.length,prefix_nodes:corpus.nodes.length,positive_promotions:0,all_prior_obligations_retained:true,physical_evaluations:0,old_product_replays:0}};
}
