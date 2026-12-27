function inspectRetainedCertificateSlots(dataRaw,refinement,profile,third,frontier){
  const wordFrom=(pairs,center)=>({pairs:pairs.trim()===""?[]:pairs.split(",").map(x=>Number(x.trim())),center:center==="none"?null:Number(center.slice(5))});
  const ps=dataRaw.match(/def positiveSeed : Word := ⟨\[([0-9, ]*)\], (none|some [0-9]+)⟩/);
  const tail=dataRaw.match(/def positiveTail : List Word :=\n([\s\S]*?)\n\ndef recoveredNegativeWitnesses/);
  const nb=dataRaw.match(/def recoveredNegativeWitnesses : List NegativeWitness := \[([\s\S]*?)\n\]/);
  if(!ps||!tail||!nb)throw Error("Exact retained certificate selectors absent");
  const positives=[wordFrom(ps[1],ps[2]),...Array.from(tail[1].matchAll(/⟨\[([0-9, ]*)\], (none|some [0-9]+)⟩/g),m=>wordFrom(m[1],m[2]))];
  const negatives=Array.from(nb[1].matchAll(/^[ \t]*⟨⟨\[([0-9, ]*)\], (none|some [0-9]+)⟩,/gm),m=>wordFrom(m[1],m[2]));
  if(positives.length!==11||negatives.length!==183||third.quotient_states!==5817)throw Error("Wrong fixed certificate or candidate");
  const run=w=>{
    let b=0,p=0,c=0,t=third.initial;
    for(const a of w.pairs){const parity=refinement.new_partition.state_coordinates[b][2];c=parity===0?(c+a)%11:(c+11-a%11)%11;b=refinement.new_partition.transitions[b][a];p=profile.profile_transitions[p][a];t=third.transitions[t][a];}
    const state=((b*493+p)*11+c)*5817+t,slot=w.center===null?0:w.center/2+1;
    return{word:w,state,terminalSlot:slot,encodedSlot:state*11+slot,third_state:t,third_terminal_mask:third.terminal_masks[t]};
  };
  const p=positives.map(run),n=negatives.map(run),negativeBySlot=new Map();
  n.forEach((r,i)=>{if(!negativeBySlot.has(r.encodedSlot))negativeBySlot.set(r.encodedSlot,[]);negativeBySlot.get(r.encodedSlot).push(i);});
  const forcedSet=new Set(frontier.forced);
  const positive_collisions=p.flatMap((r,i)=>(negativeBySlot.get(r.encodedSlot)||[]).map(j=>({positive_index:i,negative_index:j,slot:r.encodedSlot})));
  const current_forced_negative=frontier.forced.flatMap((slot,i)=>(negativeBySlot.get(slot)||[]).map(j=>({forced_index:i,negative_index:j,slot})));
  return{schema:"p196.retained_certificate.current_coordinate_analysis.v1",status:"COMPUTATIONAL_CURRENT_COORDINATES_ONLY",
    positives:p,negatives:n,positive_collisions,current_forced_negative,
    newly_available_positive_roots:p.map((r,i)=>({...r,positive_index:i})).filter(r=>!forcedSet.has(r.encodedSlot)),
    existing_frontier_batches:frontier.batches,existing_frontier_status:frontier.status,
    proof_suppliers:{positive:"TwentyStateLowerBound.positive_transitions_checked + Core.forwardChain_accepted",negative:"TwentyStateLowerBound.negative_transitions_checked + Core.badChain_rejected"},
    physical_step_evaluations:0,old_proof_replays:0,old_product_replays:0,Lean_status:"UNCOMPILED_CURRENT_CANDIDATE",P196:"UNRESOLVED"};
}