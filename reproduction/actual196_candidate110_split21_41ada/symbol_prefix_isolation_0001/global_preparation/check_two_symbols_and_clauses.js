function checkTwoInitialSymbolsAndCurrentClauses(candidate,corpus){
 const seed=candidate.transitions[0][7],successor=candidate.transitions[0][15],incoming=[],successorIncoming=[];
 for(let a=0;a<candidate.states;a++)for(let q=0;q<19;q++){if(candidate.transitions[a][q]===seed)incoming.push([a,q]);if(candidate.transitions[a][q]===successor)successorIncoming.push([a,q]);}
 function word(node){const xs=[];while(node!==0){const n=corpus.nodes[node];xs.push(n.symbol);node=n.parent;}return xs.reverse();}
 function run(xs){let a=0;for(const q of xs)a=candidate.transitions[a][q];return a;}
 const clauses=candidate.options.separationClauses.map(c=>({id:c.id,kind:c.kind,pairs:c.pairs.map(([x,y])=>({nodes:[x,y],words:[word(x),word(y)],states:[run(word(x)),run(word(y))]}))}));
 for(const c of clauses)c.pass=c.pairs.some(p=>p.states[0]!==p.states[1]);
 const seedUnique=seed!==0&&incoming.length===1&&incoming[0][0]===0&&incoming[0][1]===7;
 const successorUnique=successor!==0&&successorIncoming.length===1&&successorIncoming[0][0]===0&&successorIncoming[0][1]===15;
 return{schema:"new-emitted-two-initial-symbol-isolation-and-clause-check-v1",seed_state:seed,first_successor_state:successor,incoming_seed_cells:incoming,incoming_first_successor_cells:successorIncoming,seed_prefix_unique_by_transition_graph:seedUnique,first_successor_prefix_unique_by_transition_graph:successorUnique,clauses,pass:seedUnique&&successorUnique&&clauses.every(c=>c.pass),scope:"New candidate finite transition graph only. This does not assert closure, guard correspondence, or acceptance of a candidate-only input."};
}
