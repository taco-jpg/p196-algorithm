function checkSeparationOnEmittedModel(c){
 const run=p=>p.reduce((a,q)=>c.transitions[a][q],0),seed=run([7]),input=run([12,17]),output=run([3,11,17]),bad=run([4,6,0]);
 return{seed,input,output,bad,input_seed_equal:input===seed,successor_bad_separate:output!==bad,necessary_disjunction_satisfied:input!==seed||output!==bad,seed_accepted:c.terminals[seed][10],input_accepted:c.terminals[input][10],successor_accepted:c.terminals[output][0],bad_rejected:!c.terminals[bad][0],scope:"Only the current emitted transition/final tables; no universal prefix-state separation is inferred."};
}
