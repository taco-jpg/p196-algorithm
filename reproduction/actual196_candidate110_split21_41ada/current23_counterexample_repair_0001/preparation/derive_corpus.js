function addCurrentViolationsAndBadChains(prior,analysis,data,chains){
 const wk=w=>JSON.stringify([w.pairs,w.center]),ek=e=>JSON.stringify([e.input.pairs,e.input.center,e.output.pairs,e.output.center]),negative=new Map(prior.negatives.map(w=>[wk(w),w])),edge=new Map(prior.implications.map(e=>[ek(e),e]));
 const paths=[];for(let i=0;i<analysis.relation.parent.length;i++){const p=analysis.relation.parent[i];paths.push(p<0?[]:paths[p].concat(data.edges[analysis.relation.parentEdge[i]]));}
 const newNegatives=[],newEdges=[],violations=[];let violationDuplicates=0;
 for(const e of analysis.relation.implications){if(!analysis.candidate.terminals[Math.floor(e.from/11)][e.from%11]||analysis.candidate.terminals[Math.floor(e.to/11)][e.to%11])continue;
  const p=paths[e.productIndex],t=data.terminalRows[e.terminalIndex],x={input:{pairs:p.map(z=>z.input),center:t.center},output:{pairs:p.map(z=>z.output).concat(t.extra===null?[]:[t.extra]),center:t.outputCenter},provenance:{kind:"SAVED_CURRENT23_GLOBAL_VIOLATION",productIndex:e.productIndex,terminalIndex:e.terminalIndex}};
  violations.push(x);if(!edge.has(ek(x))){edge.set(ek(x),x);newEdges.push(x);}else violationDuplicates++;
 }
 if(violations.length!==analysis.candidateClosureViolationCount)throw Error("Current violation count mismatch");
 for(let i=0;i<chains.length;i++)for(let j=0;j<chains[i].words.length;j++){
  const w=chains[i].words[j],provenance={kind:"NEW_UNCOMPILED_EXACT_BAD_CHAIN",source_commit:chains[i].source_commit,position:j},v={...w,provenance};
  if(!negative.has(wk(w))){negative.set(wk(w),v);newNegatives.push(v);}
  if(j+1<chains[i].words.length){const e={input:w,output:chains[i].words[j+1],provenance};if(!edge.has(ek(e))){edge.set(ek(e),e);newEdges.push(e);}}
 }
 for(const p of prior.positives)if(negative.has(wk(p)))throw Error("Positive contradicts new necessary rejection");
 const corpus={states:null,state_count_policy:"inferred, no fixed upper bound",alphabet:19,terminalSlots:11,nodes:[{parent:-1,symbol:null}],positives:[],negatives:[],implications:[],globalBadPolicy:prior.globalBadPolicy},children=[{}];
 function insert(w){let node=0;for(const q of w.pairs){if(children[node][q]===undefined){children[node][q]=corpus.nodes.length;corpus.nodes.push({parent:node,symbol:q});children.push({});}node=children[node][q];}return {...w,node,slot:w.center===null?0:w.center/2+1};}
 corpus.positives=prior.positives.map(insert);corpus.negatives=[...negative.values()].map(insert);corpus.implications=[...edge.values()].map(e=>({...e,input:insert(e.input),output:insert(e.output)}));
 return {corpus,delta:{schema:"current23-counterexample-guided-corpus-delta-v1",saved_violations:violations.length,already_retained_violation_edges:violationDuplicates,added_negative_words:newNegatives,added_implications:newEdges,counts:{positives:corpus.positives.length,negatives:corpus.negatives.length,implications:corpus.implications.length,trie_nodes:corpus.nodes.length},physical_evaluations:0,old_model_evaluations:0,old_product_searches:0,old_proof_calls:0}};
}
