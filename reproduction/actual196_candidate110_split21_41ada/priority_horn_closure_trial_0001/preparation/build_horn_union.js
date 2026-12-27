function buildPriorityHornCorpus(current,prior,analysis,data,physicalTuples,newChain){
 const wk=w=>JSON.stringify([w.pairs,w.center]),ek=e=>JSON.stringify([e.input.pairs,e.input.center,e.output.pairs,e.output.center]),simple=w=>({pairs:w.pairs,center:w.center});
 if(JSON.stringify(current.positives.map(simple))!==JSON.stringify(prior.positives.map(simple)))throw Error("Retained positive corpus differs");
 const negatives=new Map(current.negatives.map(w=>[wk(w),w]));for(const w of prior.negatives)if(!negatives.has(wk(w)))negatives.set(wk(w),w);
 for(let i=0;i<newChain.words.length;i++){const w=newChain.words[i];if(!negatives.has(wk(w)))negatives.set(wk(w),{...w,provenance:{kind:"NEW_NINE_STEP_NEGATIVE_SOURCE",source_commit:"13bbf83254cd77321e09d8c825eb2d658efcfbbc",position:i}});}
 for(const w of current.positives)if(negatives.has(wk(w)))throw Error("Original positive conflicts with new negative");
 const paths=[];for(let i=0;i<analysis.relation.parent.length;i++){const p=analysis.relation.parent[i];paths.push(p<0?[]:paths[p].concat(data.edges[analysis.relation.parentEdge[i]]));}
 const failures=[];
 for(const e of analysis.relation.implications){if(!analysis.candidate.terminals[Math.floor(e.from/11)][e.from%11]||analysis.candidate.terminals[Math.floor(e.to/11)][e.to%11])continue;const p=paths[e.productIndex],t=data.terminalRows[e.terminalIndex];failures.push({input:{pairs:p.map(x=>x.input),center:t.center},output:{pairs:p.map(x=>x.output).concat(t.extra===null?[]:[t.extra]),center:t.outputCenter},provenance:{kind:"CURRENT_FAILED_HORN_ONLY",from_state:Math.floor(e.from/11),from_slot:e.from%11,to_state:Math.floor(e.to/11),to_slot:e.to%11,source_state_slot:e.from,product_index:e.productIndex,terminal_index:e.terminalIndex}});}
 if(failures.length!==199)throw Error("Current failed Horn count");
 const priority=failures.filter(e=>e.provenance.to_state===1).sort((a,b)=>a.provenance.source_state_slot-b.provenance.source_state_slot||a.provenance.to_slot-b.provenance.to_slot);
 if(priority.length!==22||new Set(priority.map(e=>e.provenance.source_state_slot)).size!==7)throw Error("Sink-route priority count");
 const edges=new Map();function put(e){if(!edges.has(ek(e)))edges.set(ek(e),e);}
 for(const e of priority)put(e);for(const e of failures)put(e);for(const e of prior.implications)put(e);for(const e of current.implications)put(e);
 for(const t of physicalTuples)put({input:{pairs:t[0],center:t[1]},output:{pairs:t[2],center:t[3]},provenance:{kind:"RETAINED_EXPLICIT_PHYSICAL_FACT_AS_HORN"}});
 for(let i=0;i+1<newChain.words.length;i++)put({input:newChain.words[i],output:newChain.words[i+1],provenance:{kind:"NEW_NINE_STEP_CHAIN_AS_HORN",position:i}});
 for(const source of [current,prior])for(const e of source.implications)if(!edges.has(ek(e)))throw Error("Retained Horn omitted");
 const c={states:null,state_count_policy:"protected initial trie class; prioritize current missing successor routes; no fixed upper bound",alphabet:19,terminalSlots:11,nodes:[{parent:-1,symbol:null}],positives:[],negatives:[],implications:[],globalBadPolicy:current.globalBadPolicy},children=[{}];
 function insert(w){let node=0;for(const q of w.pairs){if(children[node][q]===undefined){children[node][q]=c.nodes.length;c.nodes.push({parent:node,symbol:q});children.push({});}node=children[node][q];}return{...w,node,slot:w.center===null?0:w.center/2+1};}
 c.positives=current.positives.map(insert);
 for(const e of priority){insert(e.input);insert(e.output);}
 c.negatives=[...negatives.values()].map(insert);c.implications=[...edges.values()].map(e=>({...e,input:insert(e.input),output:insert(e.output)}));
 return{corpus:c,coverage:{schema:"priority-Horn-union-coverage-v1",positive_count:c.positives.length,positive_words_exact:true,candidate_accepted_words_promoted_to_positive:0,current_prior_Horns:current.implications.length,other_retained_prior_Horns:prior.implications.length,explicit_physical_facts:physicalTuples.length,new_current_failed_Horns:199,sink_route_priority_Horns:22,distinct_priority_state_slot_sources:7,all_prior_Horns_retained:true,negative_words:c.negatives.length,total_Horns:c.implications.length,prefix_nodes:c.nodes.length,priority_prefixes_are_unlabeled:true,physical_evaluations:0,old_product_replays:0},current_failures:failures,priority_Horns:priority};
}
