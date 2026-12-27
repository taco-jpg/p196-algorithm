function constructTargetedResidualSplits(parent,words){
 const parentN=parent.transitions.length,transitions=parent.transitions.map(x=>x.slice()),terminals=parent.terminals.map(x=>x.slice()),projection=Array.from({length:parentN},(_,i)=>i),history=[];
 for(const word of words){
  if(!word.pairs.length)throw Error("Nonempty concrete target required");
  let state=0;const path=[];for(const q of word.pairs){state=transitions[state][q];path.push(state);}const slot=word.center===null?0:word.center/2+1;
  if(!terminals[state][slot]){history.push({word,status:"ALREADY_REMOVED_BY_CURRENT_REFINEMENT"});continue;}
  const first=transitions.length,copies=path.map(a=>({row:transitions[a].slice(),final:terminals[a].slice(),projection:projection[a]}));
  for(const c of copies){transitions.push(c.row);terminals.push(c.final);projection.push(c.projection);}
  transitions[0][word.pairs[0]]=first;for(let i=0;i+1<word.pairs.length;i++)transitions[first+i][word.pairs[i+1]]=first+i+1;
  terminals[first+word.pairs.length-1][slot]=false;history.push({word,status:"CONCRETE_RESIDUAL_SPLIT",parent_path:path,new_states:copies.map((_,i)=>first+i),removed_final_slot:slot});
 }
 const transitionCertificate=transitions.every((row,a)=>row.every((b,q)=>projection[b]===parent.transitions[projection[a]][q]));
 const finalCertificate=terminals.every((row,a)=>row.every((yes,c)=>!yes||parent.terminals[projection[a]][c]));
 if(!transitionCertificate||!finalCertificate)throw Error("Concrete parent projection certificate failed");
 return{schema:"targeted-negative-residual-splits-v1",status:"NEW_CONCRETE_TABLE_REQUIRES_FINITE_AND_GLOBAL_CHECKS",parent_states:parentN,states:transitions.length,transitions,terminals,projection,history,transition_projection_checked:transitionCertificate,final_subset_checked:finalCertificate,scope:"One new composed residual refinement, with an exact parent projection certificate. No physical evaluation or old search repeated.",proof_status:"UNCOMPILED"};
}
