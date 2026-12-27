function buildHardNegativeUpdatedCorpus(base,native,probe){
 const c={states:null,state_count_policy:"inferred, no fixed upper bound",alphabet:19,terminalSlots:11,nodes:[{parent:-1,symbol:null}],positives:[],negatives:[],implications:[],globalBadPolicy:base.globalBadPolicy},children=[{}];
 const wk=w=>JSON.stringify([w.pairs,w.center]),ek=e=>JSON.stringify([e.input.pairs,e.input.center,e.output.pairs,e.output.center]);
 function insert(w){let node=0;for(const q of w.pairs){if(children[node][q]===undefined){children[node][q]=c.nodes.length;c.nodes.push({parent:node,symbol:q});children.push({});}node=children[node][q];}return{...w,node,slot:w.center===null?0:w.center/2+1};}
 c.positives=base.positives.map(insert);const ns=new Map(),es=new Map();
 for(const w of base.negatives.concat(native.negatives))if(!ns.has(wk(w)))ns.set(wk(w),w);
 for(const e of base.implications.concat(native.edges))if(!es.has(ek(e)))es.set(ek(e),e);
 const oldNegatives=ns.size,oldEdges=es.size;let addedHeads=0,addedEdges=0;
 for(const r of probe.records.filter(x=>x.outcome==="NEW_FINITE_BAD_CHAIN_FOUND")){
  if(ns.has(wk(r.start)))throw Error("new hard negative already present");ns.set(wk(r.start),{...r.start,provenance:"new bounded-probe bad-chain head",steps:r.steps});addedHeads++;
  for(let i=0;i+1<r.words.length;i++){const e={input:r.words[i],output:r.words[i+1],provenance:"new fully classified bad-chain physical edge"};if(!es.has(ek(e))){es.set(ek(e),e);addedEdges++;}}
 }
 c.negatives=[...ns.values()].map(insert);c.implications=[...es.values()].map(e=>({...e,input:insert(e.input),output:insert(e.output)}));
 return{corpus:c,derivation:{old_negative_words:oldNegatives,old_physical_edges:oldEdges,new_hard_negative_heads:addedHeads,new_bad_chain_edges:addedEdges,partial_unknown_traces_not_promoted_to_negatives:true,old_candidate_trials_replayed:0}};
}