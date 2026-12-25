function refineSaved010aFourth(original) {
  if(original.join_pairs!==20 || original.links.length!==20) throw new Error("expected-original20");
  const accepted=[], summaries=[];
  let expanded=0, rejectedCut=0, rejectedFinal=0;
  for(let linkIndex=0;linkIndex<original.links.length;linkIndex++){
    const link=original.links[linkIndex];
    const rows=link.earlier_rows.concat(link.future_rows.slice(1));
    const stages=link.earlier_stages.concat(link.future_stages);
    if(rows.length!==10 || stages.length!==9) throw new Error("original-chain-shape");
    if(JSON.stringify(link.earlier_rows[3])!==JSON.stringify(link.future_rows[0])) throw new Error("original-merge");
    let frontier=Array.from({length:19},(_,x)=>({fourths:[x],higherCuts:[]}));
    for(let t=0;t<9;t++){
      const next=[];
      const stage=stages[t];
      for(const node of frontier){
        const x=node.fourths[t];
        for(let b=0;b<=1;b++){
          expanded++;
          if(Math.floor((x+b)/10)!==stage.beta){rejectedCut++;continue;}
          const y=stage.clock===0 ? (x+stage.low[3])%10+(x+b)%10 :
            (x+stage.low[3])%10+(rows[t][2]+stage.hi[3])%10;
          if(y<0||y>18) throw new Error("invalid-column-bound");
          next.push({fourths:node.fourths.concat([y]),higherCuts:node.higherCuts.concat([b])});
        }
      }
      frontier=next;
    }
    const passing=frontier.filter(x=>{if(x.fourths[9]>9){rejectedFinal++;return false;}return true;});
    summaries.push({link_index:linkIndex,earlier_index:link.earlier_index,future_index:link.future_index,
      count:passing.length,initial_fourth:[...new Set(passing.map(x=>x.fourths[0]))].sort((a,b)=>a-b),
      head1199_fourth:[...new Set(passing.map(x=>x.fourths[6]))].sort((a,b)=>a-b)});
    for(const node of passing)accepted.push({link_index:linkIndex,earlier_index:link.earlier_index,
      future_index:link.future_index,rows:rows.map((r,t)=>r.concat(node.fourths[t])),
      higher_cuts:node.higherCuts,original_stages:stages});
  }
  return {status:"COMPUTATIONAL_NECESSARY_FOUR_COLUMN_REFINEMENT_NOT_PHYSICAL_EXISTENCE",
    original20_source:"3753eb1d3c6579768ae520c541851e870f7f6565",
    original20_blob:"a1c38ae5b41ae270eb1dd76e9a0f5e951f24a7fc",
    source_reenumeration:false,clock:"010100100",fourth_values_tested_per_original_link:19,
    final_fourth_bound:9,expanded_assignments:expanded,rejected_high_cut:rejectedCut,
    rejected_final:rejectedFinal,retained_paths:accepted.length,
    retained_original_links:summaries.filter(x=>x.count>0).length,
    head1199_fourth:[...new Set(accepted.map(x=>x.rows[6][3]))].sort((a,b)=>a-b),
    summaries,accepted};
}
