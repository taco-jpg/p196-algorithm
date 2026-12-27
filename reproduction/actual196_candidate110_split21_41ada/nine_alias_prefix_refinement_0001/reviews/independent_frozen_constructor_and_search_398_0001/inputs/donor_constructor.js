function constructRolling32FocusedCandidate(previous, diagnosis, tupleSlots) {
  if (previous.schema !== "p196.rolling_pair_focused_candidate.v1" ||
      diagnosis.schema !== "P196_ROLLING16_SAVED_ONE_ALIAS_DIAGNOSIS_V1")
    throw Error("Exact saved rolling16 candidate and rejection required");
  if (previous.states !== 579464747030400 ||
      previous.inheritedFocusedCapacity !== 36216546689400)
    throw Error("Frozen inherited capacity mismatch");
  const states = 1158929494060800, slotCountDecimal = "12748224434668800";
  if (tupleSlots.schema !== "p196.state_center_tuple_codec.v1" ||
      tupleSlots.states !== states || tupleSlots.centers !== 11)
    throw Error("Exact tuple-slot codec required");
  const tags = new Map();
  let newTags=0, reusedTags=0, projectionChecks=0;
  function tagOf(xs, oldTag) {
    if (!Number.isInteger(oldTag) || oldTag<0 || oldTag>=16)
      throw Error("Invalid retained rolling16 tag");
    const key=JSON.stringify(xs);
    if (tags.has(key)) {
      const saved=tags.get(key);
      if (saved.oldTag!==oldTag) throw Error("Inconsistent retained tag for one literal word");
      reusedTags++; return saved.newTag;
    }
    const last=xs.length?xs[xs.length-1]:0;
    if (!Number.isInteger(last) || last<0 || last>=19 || last%4!==oldTag%4)
      throw Error("Current last-label extension mismatch");
    const newTag=8*Math.floor(oldTag/4)+last%8;
    if (4*Math.floor(newTag/8)+newTag%4!==oldTag)
      throw Error("New register projection mismatch");
    tags.set(key,{oldTag,newTag}); newTags++; return newTag;
  }
  function extendState(oldState, oldTag, xs) {
    if (!Number.isSafeInteger(oldState) || oldState<0 || oldState>=previous.states ||
        oldState%16!==oldTag) throw Error("Invalid saved rolling16 state");
    const focusedState=Math.floor(oldState/16), newTag=tagOf(xs,oldTag);
    const state=32*focusedState+newTag;
    if (!Number.isSafeInteger(state) || state<0 || state>=states ||
        16*Math.floor(state/32)+4*Math.floor(newTag/8)+newTag%4!==oldState)
      throw Error("New state projection mismatch");
    projectionChecks++;
    return {state,suffixTag:newTag,focusedState};
  }
  function extend(r) {
    const {encodedSlot,...retained}=r;
    const n=extendState(r.state,r.suffixTag,r.word.pairs);
    const expectedCenter=r.word.center===null?0:r.word.center/2+1;
    if (r.terminalSlot!==expectedCenter) throw Error("Center-slot mismatch");
    const slot={state:n.state,centerSlot:r.terminalSlot};
    return {...retained,state:n.state,suffixTag:n.suffixTag,slot,
      slotKey:tupleSlots.make(slot.state,slot.centerSlot),
      historical_rolling16:{state:r.state,encodedSlot,suffixTag:r.suffixTag},
      coordinate_derivation:"Algebraic saved-state transport plus only the new last-label modulo8 coordinate"};
  }
  const positives=previous.accepted.positives.map(extend);
  const negatives=previous.accepted.negatives.map(extend);
  const negativeAt=new Map();
  negatives.forEach((r,i)=>{
    if(!negativeAt.has(r.slotKey))negativeAt.set(r.slotKey,[]);
    negativeAt.get(r.slotKey).push(i);
  });
  const conflicts=positives.flatMap((r,i)=>negativeAt.has(r.slotKey)?
    [{positive:i,negativeIndices:negativeAt.get(r.slotKey),slot:r.slot,slotKey:r.slotKey}]:[]);
  const oldAliases=previous.observedAliasFamily.map(a=>{
    const left=extendState(a.acceptedState,a.suffix16Accepted,a.acceptedWord.pairs);
    const right=extendState(a.inputState,a.suffix16Input,a.physicalInput.pairs);
    if(left.state===right.state)throw Error("A prior suffix distinction was lost");
    return {historical_rolling16:a,acceptedWord:a.acceptedWord,physicalInput:a.physicalInput,
      acceptedState:left.state,inputState:right.state,
      acceptedTag:left.suffixTag,inputTag:right.suffixTag,separated:true};
  });
  const q=diagnosis.retained_tags.state,t=diagnosis.retained_tags.rollingSuffixTag;
  const left=extendState(q,t,diagnosis.words.accepted.pairs);
  const right=extendState(q,t,diagnosis.words.negative_input.pairs);
  if(left.state===right.state || left.suffixTag!==4 || right.suffixTag!==0)
    throw Error("The new saved 12/8 collision was not separated");
  return {
    schema:"p196.rolling_pair32_focused_candidate.v1",
    status:"NEW_CANDIDATE_NOT_YET_SEARCHED",
    states,slotCountDecimal,registerStates:32,initial:0,modulus:3,
    inheritedFocusedCapacity:previous.inheritedFocusedCapacity,
    inheritedRegisterCapacity:previous.inheritedRegisterCapacity,
    inheritedTrieCapacity:previous.inheritedTrieCapacity,
    rules:{packing:"32 * focused385Length3State + tag32",
      next_tag:"8 * (tag % 4) + symbol % 8",
      old_tag_projection:"4 * floor(tag / 8) + tag % 4",
      old_state_projection:"16 * floor(state / 32) + old_tag_projection(tag)",
      terminal_keys:"Canonical state,centerSlot text tuples; no Number slot packing"},
    accepted:{...previous.accepted,schema:"p196.retained_certificate.tuple_coordinate_analysis.v1",
      positives,negatives,existing_frontier_batches:0,current_forced_negative:conflicts,
      historical_rolling16_candidate:{status:"REJECTED_BY_FINITE_SEEDED_HORN_WITNESS",commit:diagnosis.failed_commit}},
    observedAliasFamily:[...oldAliases,{
      historical_rolling16:{state:q,diagnosis_commit:"f56fa9b6e127b6486ce69bef4970e087ff7b6e82"},
      acceptedWord:diagnosis.words.accepted,physicalInput:diagnosis.words.negative_input,
      acceptedState:left.state,inputState:right.state,
      acceptedTag:left.suffixTag,inputTag:right.suffixTag,separated:true}],
    positiveNegativeConflicts:conflicts,
    inactive_pending_evidence:{negative_chain_source:"ada04d29048150d6b557a00837df3ad0d86be57e",
      reason:"Six-row Lean certificate is uncompiled; not added as an accepted negative supplier"},
    encoding:{individual_state_safe:true,individual_slot_Number_safe:false,
      slot_keys:"state,centerSlot",product_keys:"physical,inputState,outputState",numeric_pair_packing:false},
    counters:{transported_obligation_rows:positives.length+negatives.length,
      newly_extended_unique_word_tags:newTags,reused_current_word_tags:reusedTags,
      new_state_projection_checks:projectionChecks,preserved_old_alias_pairs:oldAliases.length,
      newly_separated_saved_alias_pairs:1,physical_evaluations:0,old_DFA_word_runs:0,
      old_product_replays:0,old_proof_replays:0},
    Lean_status:"UNCOMPILED",numeric_base_to_typed_DFA_correspondence:"PENDING_INHERITED_GAP",
    full_kernel_acceptance:false,P196:"UNRESOLVED"
  };
}