function scanExistingNineRay(input){
 const pairs=[["M","K"],["F","A"],["A","E"],["E","D"],["Q","S"]],names=["M","K","J","C","B","F","A","E","D","U","R","Q","S","V"];
 const out=[];
 for(const data of input.datasets){
  const r=data.result,id=Object.fromEntries(r.columns.map((n,i)=>[n,i])),hits=[],byPair=Object.fromEntries(pairs.map(p=>[p.join("→"),0])),byOrigin={};
  for(let j=0;j<r.rows.length;j++){
   const row=r.rows[j],state=r.states[row[id.parent_state]],hit=[];
   for(const[q,w]of pairs)if(row[id[q]]===9&&row[id[w]]===9&&state.low[names.indexOf(q)]===1&&row[id[q+"back"]]===0&&row[id[w+"back"]]===0){hit.push(q+"→"+w);byPair[q+"→"+w]++;}
   if(hit.length){const origin=state.originF18;byOrigin[origin]=(byOrigin[origin]||0)+1;hits.push({row_index:j,parent_state:row[0],originF18:origin,previousF:state.value[5],previousK:state.value[1],pairs:hit});}
  }
  out.push({dataset:data.name,source:data.source,total_rows:r.rows.length,matched_rows:hits.length,remaining_rows:r.rows.length-hits.length,byPair,byOrigin,hits});
 }
 return{schema:"p196-existing-admitted-nine-ray-saved-row-application-v1",status:"EXACT_FINITE_PATTERN_MATCHES_REQUIRING_FULL_PHYSICAL_INLETS",theorem:"P196.Direct196Nongrowth.GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible",source:"ad3d3555417ceeebee040853d685087109029643",admission:"66fafd7242b6e1eae74c5fab05f1c870c7fdbf0d",scope:"Each hit matches exactly q_i=9,w_i=9,carry(q,i)=1,back(q,i)=0,back(w,i)=0. Applying the accepted theorem additionally requires exact admissibilities, growing terminal carry, room, and whole SAME q→w map. Actual attachments remain separate.",datasets:out,new_transition_enumerations:0,new_native_invocations:0,old_theorem_reproofs:0,global_P196_claim:false};
}
return scanExistingNineRay(input);
