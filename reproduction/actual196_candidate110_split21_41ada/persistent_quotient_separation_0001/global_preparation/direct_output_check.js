function checkConcreteOutputOnCorpus(candidate,corpus){
 const run=w=>{let a=0;for(const q of w.pairs)a=candidate.transitions[a][q];return{state:a,accepts:candidate.terminals[a][w.center===null?0:w.center/2+1]};};
 const missingPositive=corpus.positives.filter(w=>!run(w).accepts);
 const acceptedNegative=corpus.negatives.filter(w=>run(w).accepts);
 const violatedEdges=corpus.implications.filter(e=>run(e.input).accepts&&!run(e.output).accepts);
 return{positive_count:corpus.positives.length,negative_count:corpus.negatives.length,edge_count:corpus.implications.length,missingPositive,acceptedNegative,violatedEdges,pass:!missingPositive.length&&!acceptedNegative.length&&!violatedEdges.length,scope:"New concrete emitted DFA tables checked directly against exact finite words, separately from union-find construction."};
}