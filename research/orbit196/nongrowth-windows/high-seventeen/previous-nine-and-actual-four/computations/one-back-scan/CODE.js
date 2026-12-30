function scanExistingOneBackNineRay(input){
 const pairs=[["M","K"],["F","A"],["A","E"],["E","D"],["Q","S"]],names=["M","K","J","C","B","F","A","E","D","U","R","Q","S","V"];
 const out=[];
 for(const data of input.datasets){
  const r=data.result,id=Object.fromEntries(r.columns.map((n,i)=>[n,i])),hits=[],byPair=Object.fromEntries(pairs.map(p=>[p.join("→"),0])),byOrigin={};
  for(let j=0;j<r.rows.length;j++){
   const row=r.rows[j],state=r.states[row[id.parent_state]],hit=[];
   for(const[q,w]of pairs)if(row[id[q]]===9&&row[id[w]]===9&&state.low[names.indexOf(q)]===0&&row[id[q+"back"]]===1&&row[id[w+"back"]]===1){hit.push(q+"→"+w);byPair[q+"→"+w]++;}
   if(hit.length){const origin=state.originF18;byOrigin[origin]=(byOrigin[origin]||0)+1;hits.push({row_index:j,parent_state:row[0],originF18:origin,previousF:state.value[5],previousK:state.value[1],pairs:hit});}
  }
  out.push({dataset:data.name,source:data.source,total_rows:r.rows.length,matched_rows:hits.length,remaining_rows:r.rows.length-hits.length,byPair,byOrigin,hits});
 }
 return{schema:"p196-existing-admitted-one-back-nine-ray-saved-row-application-v1",status:"EXACT_FINITE_PATTERN_MATCHES_REQUIRING_FULL_PHYSICAL_INLETS",theorem:"P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible",source:"1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903",admission:"013d2e9b0ca67af8319e961f829375a7b59cd75c",scope:"Each hit matches exactly q_i=9,w_i=9,carry(q,i)=0,back(q,i)=1,back(w,i)=1. Applying the accepted theorem additionally requires exact admissibilities, growing terminal carry, room, and whole SAME q→w map on r<N. Actual attachments remain separate.",datasets:out,new_transition_enumerations:0,new_native_invocations:0,old_theorem_reproofs:0,global_P196_claim:false};
}
return scanExistingOneBackNineRay(input);
