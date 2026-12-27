function auditCurrentThirdProfileKeyRanges(activeSource,stagedSource,state){
  const node='const encode = (t, a, b) => t + "," + a + "," + b;';
  const edge='const key = from + "|" + to;';
  const index='[e.from + "|" + e.to, i]';
  for(const source of [activeSource,stagedSource]){
    if(!source.includes(node)||!source.includes(edge)||!source.includes(index))throw Error("Exact string-key encoder missing");
    if(source.includes("(t * N + a) * N + b")||source.includes("from * slotCount + to")||source.includes("e.from * slotCount + e.to"))throw Error("Unsafe numeric pair encoding present");
  }
  const N=state.states,K=11,maxSafe=BigInt(Number.MAX_SAFE_INTEGER),slotCount=N*K;
  if(!Number.isSafeInteger(N)||!Number.isSafeInteger(slotCount))throw Error("Unsafe individual range");
  let maxPhysical=0,maxInput=0,maxOutput=0,maxSlot=0;
  for(const key of state.queue){
    if(typeof key!=="string")throw Error("Saved product key is not text");
    const pieces=key.split(","),v=pieces.map(Number);
    if(pieces.length!==3||v.some(x=>!Number.isSafeInteger(x))||v[0]<0||v[0]>=46||v[1]<0||v[1]>=N||v[2]<0||v[2]>=N||key!==v.join(","))throw Error("Saved tuple key is not exact and in range");
    maxPhysical=Math.max(maxPhysical,v[0]);maxInput=Math.max(maxInput,v[1]);maxOutput=Math.max(maxOutput,v[2]);
  }
  for(const e of state.implications)for(const q of [e.from,e.to]){if(!Number.isSafeInteger(q)||q<0||q>=slotCount)throw Error("Unsafe saved implication slot");maxSlot=Math.max(maxSlot,q);}
  for(const q of state.forced){if(!Number.isSafeInteger(q)||q<0||q>=slotCount)throw Error("Unsafe forced slot");maxSlot=Math.max(maxSlot,q);}
  return{schema:"p196.third_profile.key_range_audit.v1",status:"PASS_EXACT_TUPLE_KEYS_AND_INDIVIDUAL_SLOTS",state_capacity:N,
    slot_capacity:slotCount,max_individual_state:N-1,max_individual_slot:slotCount-1,max_safe_integer:maxSafe.toString(),
    hypothetical_numeric_pair_max:(BigInt(N)*BigInt(N)-1n).toString(),
    hypothetical_numeric_product_max:(46n*BigInt(N)*BigInt(N)-1n).toString(),
    numeric_pair_encoding_is_not_used:true,node_key_encoder:node,implication_key_encoder:edge,index_key_encoder:index,
    checked_saved_tuple_keys:state.queue.length,checked_implication_slot_fields:2*state.implications.length,checked_forced_slots:state.forced.length,
    observed_maxima:{physical:maxPhysical,input:maxInput,output:maxOutput,slot:maxSlot},
    active_frontier_batch:state.batches,frontier_remains_qualified_as_partial_computation:true,
    graph_traversals:0,physical_evaluations:0,old_proof_replays:0,compiler:0,P196:"UNRESOLVED"};
}