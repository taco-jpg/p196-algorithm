function makePropagatedNegativeCorpus(prior,propagation){
 const wk=w=>JSON.stringify([w.pairs,w.center]),negatives=propagation.derivation.map(e=>({pairs:e.word.pairs,center:e.word.center,provenance:{kind:"SAVED_GRAPH_COMPUTATIONAL_NEGATIVE",parent_index:e.parent_index,physical_edge_index:e.physical_edge_index,seed_index:e.seed_index,depth:e.depth}})),negativeSet=new Set(negatives.map(wk));
 if(negativeSet.size!==negatives.length)throw Error("Duplicate propagated negatives");
 for(const w of prior.negatives)if(!negativeSet.has(wk(w)))throw Error("Retained negative omitted");
 for(const w of prior.positives)if(negativeSet.has(wk(w)))throw Error("Positive/negative computational conflict");
 const c={states:null,state_count_policy:"inferred; protected initial trie class; no fixed upper bound",alphabet:19,terminalSlots:11,nodes:[{parent:-1,symbol:null}],positives:[],negatives:[],implications:[],globalBadPolicy:prior.globalBadPolicy},children=[{}];
 function insert(w){let node=0;for(const q of w.pairs){if(children[node][q]===undefined){children[node][q]=c.nodes.length;c.nodes.push({parent:node,symbol:q});children.push({});}node=children[node][q];}return{...w,node,slot:w.center===null?0:w.center/2+1};}
 c.positives=prior.positives.map(insert);c.negatives=negatives.map(insert);c.implications=prior.implications.map(e=>({...e,input:insert(e.input),output:insert(e.output)}));return c;
}
