function constructTargetedPairSplit(parent,word){
 if(word.pairs.length!==2)throw Error("Exactly one concrete two-symbol refinement required");
 const n=parent.transitions.length,first=word.pairs[0],second=word.pairs[1],middle=parent.transitions[0][first],terminal=parent.transitions[middle][second],slot=word.center===null?0:word.center/2+1;
 if(!parent.terminals[terminal][slot])throw Error("The saved target does not have the recorded acceptance");
 const transitions=parent.transitions.map(x=>x.slice()),terminals=parent.terminals.map(x=>x.slice()),projection=Array.from({length:n},(_,i)=>i);
 transitions.push(parent.transitions[middle].slice());terminals.push(parent.terminals[middle].slice());projection.push(middle);
 transitions.push(parent.transitions[terminal].slice());terminals.push(parent.terminals[terminal].slice());projection.push(terminal);
 transitions[0][first]=n;transitions[n][second]=n+1;terminals[n+1][slot]=false;
 const transitionCertificate=transitions.every((row,a)=>row.every((b,q)=>projection[b]===parent.transitions[projection[a]][q]));
 const finalCertificate=terminals.every((row,a)=>row.every((yes,c)=>!yes||parent.terminals[projection[a]][c]));
 if(!transitionCertificate||!finalCertificate)throw Error("Concrete projection certificate failed");
 return{schema:"targeted-two-symbol-residual-split-v1",status:"NEW_CONCRETE_TABLE_REQUIRES_FINITE_AND_GLOBAL_CHECKS",parent_states:n,states:n+2,transitions,terminals,projection,target:word,split:{first_symbol:first,second_symbol:second,parent_middle:middle,parent_terminal:terminal,new_middle:n,new_terminal:n+1,removed_final_slot:slot},transition_projection_checked:transitionCertificate,final_subset_checked:finalCertificate,scope:"One new concrete table. The exact 25-to23 transition/final certificates are computational until Lean checked; no global closure or P196 conclusion.",proof_status:"UNCOMPILED"};
}
