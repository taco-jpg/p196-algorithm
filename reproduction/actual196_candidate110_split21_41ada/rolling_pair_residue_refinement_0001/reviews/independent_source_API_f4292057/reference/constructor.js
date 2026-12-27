function constructRollingPairFocusedCandidate(previous, diagnosis) {
  if (previous.schema !== "p196.focused385_length3_candidate.v1" || diagnosis.schema !== "P196_FOCUSED385_REJECTION_STRUCTURAL_DIAGNOSIS_V1") throw Error("Exact prior candidate and saved rejection diagnosis required");
  if (previous.states !== 36216546689400 || diagnosis.proposed_refinement.registerStates !== 16) throw Error("Frozen coordinate capacity mismatch");
  const states=previous.states*16, slotCount=states*11;
  if (!Number.isSafeInteger(states) || !Number.isSafeInteger(slotCount)) throw Error("Unsafe individual numeric state or slot");
  const cachedTags=new Map();
  for (const a of diagnosis.aliases) {
    cachedTags.set(JSON.stringify(a.acceptedWord.pairs),a.suffix16Accepted);
    cachedTags.set(JSON.stringify(a.physicalInput.pairs),a.suffix16Input);
  }
  let newTags=0,reusedTags=0;
  function tagOf(xs) {
    const key=JSON.stringify(xs);
    if (cachedTags.has(key)) { reusedTags++; return cachedTags.get(key); }
    const a=xs.length>1?xs[xs.length-2]:0, b=xs.length?xs[xs.length-1]:0;
    const t=4*(a%4)+b%4;
    cachedTags.set(key,t);newTags++;return t;
  }
  function extend(r) {
    const suffixTag=tagOf(r.word.pairs),state=16*r.state+suffixTag,encodedSlot=state*11+r.terminalSlot;
    if (!Number.isSafeInteger(encodedSlot) || encodedSlot<0 || encodedSlot>=slotCount) throw Error("New row bound mismatch");
    return {...r,state,encodedSlot,suffixTag,historical_focused385:{state:r.state,encodedSlot:r.encodedSlot},
      coordinate_derivation:"Algebraic outer rolling-memory extension; saved focused385 run retained"};
  }
  const positives=previous.accepted.positives.map(extend),negatives=previous.accepted.negatives.map(extend);
  const negativesAt=new Map();
  negatives.forEach((r,i)=>{if(!negativesAt.has(r.encodedSlot))negativesAt.set(r.encodedSlot,[]);negativesAt.get(r.encodedSlot).push(i);});
  const conflicts=positives.flatMap((r,i)=>negativesAt.has(r.encodedSlot)?[{positive:i,negativeIndices:negativesAt.get(r.encodedSlot),encodedSlot:r.encodedSlot}]:[]);
  const aliases=diagnosis.aliases.map(a=>({...a,oldCommonState:a.commonState,
    acceptedState:16*a.commonState+a.suffix16Accepted,inputState:16*a.commonState+a.suffix16Input}));
  return {
    schema:"p196.rolling_pair_focused_candidate.v1",status:"NEW_CANDIDATE_NOT_YET_SEARCHED",
    states,slotCount,registerStates:16,inheritedFocusedCapacity:previous.states,
    inheritedRegisterCapacity:previous.inheritedRegisterCapacity,inheritedTrieCapacity:previous.inheritedTrieCapacity,
    modulus:3,initial:0,
    rules:{suffix_next:"4 * (tag % 4) + symbol % 4",packing:"16 * focused385Length3State + suffixTag",
      projection:"floor(state / 16)",suffix_initial:0,empty_and_single_padding:"zero"},
    accepted:{...previous.accepted,positives,negatives,existing_frontier_batches:0,current_forced_negative:conflicts,
      historical_focused385_candidate:{status:"REJECTED_BY_FINITE_SEEDED_HORN_WITNESS",commit:diagnosis.failed_commit}},
    observedAliasFamily:aliases,positiveNegativeConflicts:conflicts,
    encoding:{individual_state_safe:true,individual_slot_safe:true,product_keys:"full comma-separated tuples",numeric_pair_packing:false},
    counters:{transported_obligation_rows:positives.length+negatives.length,new_unique_suffix_tags:newTags,
      reused_saved_or_same_word_suffix_tags:reusedTags,physical_evaluations:0,old_candidate_runs:0,old_product_replays:0,old_proof_replays:0},
    Lean_status:"UNCOMPILED",numeric_base_to_typed_DFA_correspondence:"PENDING_INHERITED_GAP",
    full_kernel_acceptance:false,P196:"UNRESOLVED"
  };
}