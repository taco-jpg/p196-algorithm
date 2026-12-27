function minimizeCompleteThirdPreimage(state,maxRounds){
  if(state.status!=="COMPLETE_SAVED_TABLE_THIRD_PREIMAGE_DFA"||state.cursor!==state.subsets.length)throw Error("Only a completed frontier may be minimized");
  const rows=state.rows,masks=state.terminalMasks,N=rows.length;
  if(N!==state.subsets.length||masks.length!==N||!Number.isSafeInteger(maxRounds)||maxRounds<1)throw Error("Invalid complete input");
  for(let s=0;s<N;s++){
    if(rows[s].length!==19||!rows[s].every(q=>Number.isSafeInteger(q)&&q>=0&&q<N)||
       !Number.isSafeInteger(masks[s])||masks[s]<0||masks[s]>=2048)throw Error("Incomplete transition or terminal");
  }
  function classify(signatures){
    const ids=new Map();return signatures.map(key=>{if(!ids.has(key))ids.set(key,ids.size);return ids.get(key);});
  }
  let colors=classify(masks),stable=false;
  const rounds=[{round:0,classes:Math.max(...colors)+1}];
  for(let round=1;round<=maxRounds;round++){
    const next=classify(rows.map((row,s)=>masks[s]+"|"+row.map(q=>colors[q]).join(",")));
    const oldClassByNew=new Map();
    for(let s=0;s<N;s++){
      if(oldClassByNew.has(next[s])&&oldClassByNew.get(next[s])!==colors[s])throw Error("Refinement merged an old class");
      oldClassByNew.set(next[s],colors[s]);
    }
    stable=next.every((c,s)=>c===colors[s]);
    colors=next;rounds.push({round,classes:Math.max(...colors)+1,stable});
    if(stable)break;
  }
  if(!stable)return{status:"PARTIAL_MOORE_REFINEMENT",state_map:colors,rounds,full_kernel_acceptance:false};
  const K=Math.max(...colors)+1,reps=Array(K).fill(-1);
  colors.forEach((c,s)=>{if(reps[c]===-1)reps[c]=s;});
  const quotientRows=reps.map(s=>rows[s].map(q=>colors[q])),quotientMasks=reps.map(s=>masks[s]);
  let checkedMasks=0,checkedTransitions=0;
  for(let s=0;s<N;s++){
    if(masks[s]!==quotientMasks[colors[s]])throw Error("Output mask mismatch");
    checkedMasks++;
    for(let a=0;a<19;a++){
      if(colors[rows[s][a]]!==quotientRows[colors[s]][a])throw Error("Transition quotient mismatch");
      checkedTransitions++;
    }
  }
  return{schema:"third-preimage-stable-output-mask-quotient-v1",status:"COMPUTATIONAL_STABLE_OUTPUT_MASK_QUOTIENT",
    original_states:N,quotient_states:K,initial:colors[0],labels:Array.from({length:19},(_,i)=>i),
    terminal_slots:[null,0,2,4,6,8,10,12,14,16,18],
    state_map:colors,representatives:reps,transitions:quotientRows,terminal_masks:quotientMasks,rounds,
    checked_masks:checkedMasks,checked_transitions:checkedTransitions,
    preserves_all_output_bits:true,original_graph_correspondence:false,
    Lean_status:"UNCOMPILED",full_kernel_acceptance:false,P196:"UNRESOLVED",
    old_constructor_replays:0,old_product_replays:0,physical_step_evaluations:0};
}