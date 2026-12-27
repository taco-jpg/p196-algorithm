function constructNineAlias398Candidate(previous, diagnosis, tupleSlots, acceptedCollision) {
  if (previous.schema !== "p196.rolling_pair32_focused_candidate.v1" ||
      diagnosis.schema !== "P196_ROLLING32_RETIRED_NINE_ALIAS_DIAGNOSIS_V1")
    throw Error("Exact saved rolling32 candidate and nine-alias rejection required");
  if (previous.states !== 1158929494060800 ||
      previous.inheritedTrieCapacity !== 31356317480 ||
      previous.accepted.positives.length !== 11 ||
      previous.accepted.negatives.length !== 257 ||
      diagnosis.aliases.length !== 9)
    throw Error("Frozen inherited capacity or row counts mismatch");
  const states = 1198062178275840, slotCountDecimal = "13178683961034240";
  if (tupleSlots.schema !== "p196.state_center_tuple_codec.v1" ||
      tupleSlots.states !== states || tupleSlots.centers !== 11 ||
      (BigInt(states) * 11n).toString() !== slotCountDecimal)
    throw Error("Exact tuple-slot codec and separate slot cardinality required");
  if (acceptedCollision.status !== "FULL" || acceptedCollision.full_kernel_acceptance !== true ||
      acceptedCollision.module !== "P196.FoldedDFAMonitor.NativeRefinements.RollingPairResidueCollision0001" ||
      acceptedCollision.source.git_blob !== "b4c8af1a4eaa390d170acc90c23cd7e198113375" ||
      acceptedCollision.object.git_blob !== "8054f4c36b3d6c36cb08492f75c40e13945e82d8" ||
      JSON.stringify(acceptedCollision.mathematical_scope.negative_word) !==
        JSON.stringify({pairs:[13,0,13,8,8],center:8}))
    throw Error("Genuine existing six-row negative supplier required");
  const tags = new Map();
  let newTags=0, reusedTags=0, projectionChecks=0;
  function projectTag(t) {
    if (t<385) return t;
    if (t===385) return 383;
    if (t===386) return 381;
    if (t<389) return 180;
    if (t<391) return 144;
    if (t<394) return 340;
    if (t<396) return 267;
    return 100;
  }
  function tagOf(xs, oldTag) {
    if (!Number.isInteger(oldTag) || oldTag<0 || oldTag>=385 || !Array.isArray(xs))
      throw Error("Invalid retained prefix385 tag or word");
    const key=JSON.stringify(xs);
    if (tags.has(key)) {
      const saved=tags.get(key);
      if (saved.oldTag!==oldTag) throw Error("Inconsistent retained tag for one literal word");
      reusedTags++; return saved.newTag;
    }
    if (xs.slice(0,4).some(a=>!Number.isInteger(a)||a<0||a>=19))
      throw Error("New bounded prefix classifier requires 19-label words");
    let newTag=oldTag;
    if (xs.length>=3) {
      const third=xs[2];
      const requiredPrefix = oldTag===383?[17,4] : oldTag===381?[8,12] :
        oldTag===180?[8,8] : oldTag===144?[6,10] : oldTag===340?[16,16] :
        oldTag===267?[13,0] : oldTag===100?[4,4] : null;
      if (requiredPrefix && (xs[0]!==requiredPrefix[0] || xs[1]!==requiredPrefix[1]))
        throw Error("Retained prefix tag disagrees with its selected literal family");
      if (oldTag===383 && third===13) newTag=385;
      else if (oldTag===381 && third===14) newTag=386;
      else if (oldTag===180) newTag=third===4?387:388;
      else if (oldTag===144) newTag=third===3?389:390;
      else if (oldTag===340)
        newTag=third!==4?392 : xs.length===3?391 : xs[3]===9?393:392;
      else if (oldTag===267) newTag=third===11?394:395;
      else if (oldTag===100) newTag=third===7?396:397;
    }
    if (newTag<0 || newTag>=398 || projectTag(newTag)!==oldTag)
      throw Error("New prefix register projection mismatch");
    tags.set(key,{oldTag,newTag}); newTags++; return newTag;
  }
  function extendState(oldState, xs) {
    if (!Number.isSafeInteger(oldState) || oldState<0 || oldState>=previous.states)
      throw Error("Invalid saved rolling32 state");
    const suffixTag=oldState%32, inner=Math.floor(oldState/32);
    const lengthResidue=inner%3, oldRegisterState=Math.floor(inner/3);
    const oldPrefixTag=oldRegisterState%385, trieState=Math.floor(oldRegisterState/385);
    const prefixTag=tagOf(xs,oldPrefixTag), registerState=398*trieState+prefixTag;
    const focusedState=3*registerState+lengthResidue;
    const state=32*focusedState+suffixTag;
    const projected=32*(3*(385*trieState+projectTag(prefixTag))+lengthResidue)+suffixTag;
    if (![trieState,registerState,focusedState,state,projected].every(Number.isSafeInteger) ||
        trieState<0 || trieState>=31356317480 || state<0 || state>=states ||
        projected!==oldState)
      throw Error("New whole-state projection or component bound mismatch");
    projectionChecks++;
    return {state,suffixTag,lengthResidue,oldPrefixTag,prefixTag,trieState,
      registerState,focusedState,oldRegisterState};
  }
  function extend(r) {
    const n=extendState(r.state,r.word.pairs);
    const expectedCenter=r.word.center===null?0:r.word.center/2+1;
    if (r.terminalSlot!==expectedCenter || r.suffixTag!==n.suffixTag ||
        r.prefixTag!==n.oldPrefixTag || r.trieState!==n.trieState ||
        r.lengthResidue!==n.lengthResidue)
      throw Error("Retained component or center-slot mismatch");
    const slot={state:n.state,centerSlot:r.terminalSlot};
    return {...r,state:n.state,prefixTag:n.prefixTag,registerState:n.registerState,slot,
      slotKey:tupleSlots.make(slot.state,slot.centerSlot),
      historical_rolling32:{state:r.state,slot:r.slot,slotKey:r.slotKey,
        prefixTag:r.prefixTag,registerState:r.registerState},
      coordinate_derivation:"Algebraic saved-state transport plus only the selected first-three/four-label classifier"};
  }
  const positives=previous.accepted.positives.map(extend);
  const negatives=previous.accepted.negatives.map(extend);
  const suppliedWord=acceptedCollision.mathematical_scope.negative_word;
  if (negatives.some(r=>JSON.stringify(r.word)===JSON.stringify(suppliedWord)))
    throw Error("New accepted negative head already present; preserve and revise augmentation explicitly");
  const supplierAlias=previous.observedAliasFamily[previous.observedAliasFamily.length-1];
  if (JSON.stringify(supplierAlias.physicalInput)!==JSON.stringify(suppliedWord) ||
      supplierAlias.inputState!==298480037068576)
    throw Error("Exact saved negative-head coordinate unavailable");
  const supplied=extendState(supplierAlias.inputState,suppliedWord.pairs);
  const suppliedSlot={state:supplied.state,centerSlot:5};
  negatives.push({
    word:suppliedWord,state:supplied.state,terminalSlot:5,
    suffixTag:supplied.suffixTag,prefixTag:supplied.prefixTag,
    lengthResidue:supplied.lengthResidue,trieState:supplied.trieState,
    registerState:supplied.registerState,slot:suppliedSlot,
    slotKey:tupleSlots.make(suppliedSlot.state,suppliedSlot.centerSlot),
    historical_rolling32:{state:supplierAlias.inputState,prefixTag:supplied.oldPrefixTag,
      source:"Exact saved observedAliasFamily final physicalInput, not a new word run"},
    supplier:{commit:"d48325d6e750540a47059cb497a0ac2a8afb503c",
      root_record_git:"a682faadd7ab709b2f2b23456192ece0f19098a4",
      endpoint:"Agent104.DFASafety.NativeRefinements.RollingPairResidueCollision0001.negative_rejected",
      requires:["Closed M","Safe M"],original_seed_or_orbit_claim:false},
    coordinate_derivation:"Existing saved coordinate transported through the new prefix projection"}
  });
  const negativeAt=new Map();
  negatives.forEach((r,i)=>{
    if(!negativeAt.has(r.slotKey))negativeAt.set(r.slotKey,[]);
    negativeAt.get(r.slotKey).push(i);
  });
  const conflicts=positives.flatMap((r,i)=>negativeAt.has(r.slotKey)?
    [{positive:i,negativeIndices:negativeAt.get(r.slotKey),slot:r.slot,slotKey:r.slotKey}]:[]);
  const oldAliases=previous.observedAliasFamily.map(a=>{
    const left=extendState(a.acceptedState,a.acceptedWord.pairs);
    const right=extendState(a.inputState,a.physicalInput.pairs);
    if(left.state===right.state)throw Error("A prior whole-state distinction was lost");
    return {historical_rolling32:a,acceptedWord:a.acceptedWord,physicalInput:a.physicalInput,
      acceptedState:left.state,inputState:right.state,
      acceptedTag:left.suffixTag,inputTag:right.suffixTag,
      acceptedPrefixTag:left.prefixTag,inputPrefixTag:right.prefixTag,separated:true};
  });
  const currentAliases=diagnosis.aliases.map(a=>{
    const left=extendState(a.retainedTags.state,a.acceptedWord.pairs);
    const right=extendState(a.retainedTags.state,a.physicalInput.pairs);
    if(left.state===right.state ||
        JSON.stringify([left.prefixTag,right.prefixTag])!==JSON.stringify(a.proposedColors))
      throw Error("A newly retained alias was not separated by its frozen prefix colors");
    return {historical_rolling32:{state:a.retainedTags.state,aliasIndex:a.index,
        beforeImplication:a.beforeImplication,rejectionCommit:diagnosis.rejectedCommit},
      acceptedWord:a.acceptedWord,physicalInput:a.physicalInput,
      acceptedState:left.state,inputState:right.state,
      acceptedTag:left.suffixTag,inputTag:right.suffixTag,
      acceptedPrefixTag:left.prefixTag,inputPrefixTag:right.prefixTag,separated:true};
  });
  return {
    schema:"p196.nine_alias_prefix398_candidate.v1",
    status:"NEW_CANDIDATE_NOT_YET_SEARCHED",
    states,slotCountDecimal,registerStates:32,prefixRegisterStates:398,initial:0,modulus:3,
    inheritedFocusedCapacity:37439443071120,
    inheritedRegisterCapacity:12479814357040,
    inheritedTrieCapacity:previous.inheritedTrieCapacity,
    rules:{packing:"32 * (3 * (398 * trieState + prefixTag398) + lengthMod3) + suffix32",
      old_state_projection:"32 * (3 * (385 * trieState + projectTag398(prefixTag398)) + lengthMod3) + suffix32",
      pending_new_tag:391,completed_new_tags_absorb_except_pending391:true,
      terminal_keys:"Canonical state,centerSlot text tuples; no Number slot packing"},
    accepted:{...previous.accepted,positives,negatives,existing_frontier_batches:0,
      current_forced_negative:conflicts,
      historical_rolling32_candidate:{status:"REJECTED_BY_FINITE_SEEDED_HORN_WITNESS",
        commit:diagnosis.rejectedCommit},
      proof_suppliers:{...previous.accepted.proof_suppliers,
        six_row_negative:{commit:"d48325d6e750540a47059cb497a0ac2a8afb503c",
          root_record_git:"a682faadd7ab709b2f2b23456192ece0f19098a4",
          endpoint:"Agent104.DFASafety.NativeRefinements.RollingPairResidueCollision0001.negative_rejected",
          only_exported_head_added:true}}},
    observedAliasFamily:[...oldAliases,...currentAliases],
    positiveNegativeConflicts:conflicts,
    historical_inactive_pending_evidence:previous.inactive_pending_evidence,
    inactive_pending_evidence:{terminal_chain_source:"a8f89597f5ee73573bb711d85fcf3eb200f9ac97",
      reason:"New seven-row Lean certificate remains uncompiled and is not added as an accepted negative supplier"},
    encoding:{individual_state_safe:true,individual_slot_Number_safe:false,
      slot_keys:"state,centerSlot",product_keys:"physical,inputState,outputState",numeric_pair_packing:false},
    counters:{retained_obligation_rows:268,transported_obligation_rows:positives.length+negatives.length,
      added_accepted_negative_heads:1,newly_extended_unique_word_tags:newTags,
      reused_current_word_tags:reusedTags,new_state_projection_checks:projectionChecks,
      preserved_old_alias_pairs:oldAliases.length,newly_separated_saved_alias_pairs:currentAliases.length,
      physical_evaluations:0,old_DFA_word_runs:0,old_product_replays:0,old_proof_replays:0},
    Lean_status:"UNCOMPILED",numeric_base_to_typed_DFA_correspondence:"PENDING_INHERITED_GAP",
    full_kernel_acceptance:false,P196:"UNRESOLVED"
  };
}
