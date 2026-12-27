function diagnoseRollingPairAlias(savedSummary, construction, refinement, profile, third, trie) {
  const w=savedSummary.witness;
  if (w.aliasLinks.length!==1) throw Error("Expected exact saved one-alias witness");
  const a=w.aliasLinks[0],xs=a.acceptedWord.pairs,ys=a.physicalInput.pairs,q=a.commonState;
  let left=0;while(left<Math.min(xs.length,ys.length)&&xs[left]===ys[left])left++;
  let right=0;while(right<Math.min(xs.length,ys.length)&&xs[xs.length-1-right]===ys[ys.length-1-right])right++;
  const focusedState=Math.floor(q/16),registerState=Math.floor(focusedState/3),trieState=Math.floor(registerState/385);
  const inheritedState=trieState<trie.trieStates?trie.baseRuns[trieState]:trieState-trie.trieStates;
  const oldState=Math.floor(inheritedState/third.quotient_states),profileState=Math.floor(oldState/11)%profile.saved_profile_states;
  const baseIndex=Math.floor(oldState/(profile.saved_profile_states*11)),base=refinement.new_partition.state_coordinates[baseIndex];
  const terminalSlot=a.commonCenter===null?0:a.commonCenter/2+1;
  return {
    schema:"P196_ROLLING16_SAVED_ONE_ALIAS_DIAGNOSIS_V1",
    words:{accepted:a.acceptedWord,negative_input:a.physicalInput},
    lengths:[xs.length,ys.length],centers:[a.acceptedWord.center,a.physicalInput.center],
    first_difference_from_left_one_based:left+1,left_values:[xs[left],ys[left]],
    first_difference_from_right_one_based:right+1,right_values:[xs[xs.length-1-right],ys[ys.length-1-right]],
    exact_mod4_words:[xs.map(x=>x%4),ys.map(x=>x%4)],
    rightmost_mod8:[xs[xs.length-1]%8,ys[ys.length-1]%8],
    retained_tags:{state:q,encodedSlot:q*11+terminalSlot,terminalSlot,rollingSuffixTag:q%16,
      focusedState,lengthResidue:focusedState%3,registerState,focusedPrefixTag:registerState%385,
      trieState,freshPrefix:trieState<trie.trieStates?trie.prefixes[trieState]:null,
      inheritedState,base994Index:baseIndex,base59State:base[0],pairResidueMod9:base[1],
      pairParity:base[2],profile493State:profileState,alternatingChargeMod11:oldState%11,
      third5817State:inheritedState%third.quotient_states},
    classification:"RESIDUE_COARSENING: both complete words agree componentwise modulo4; the different rightmost labels 12 and8 are merged. No length or center difference is involved.",
    saved_table_prefix_implications:a.beforeImplication,
    saved_negative_table_chain:w.chain.slice(a.beforeImplication),
    final_word:w.terminalWord,
    final_constraint:{directBad:w.directBad,mode:w.badMode,violatesUnitGuard:w.violatesUnitGuard,retainedNegativeIndices:w.retainedNegativeIndices},
    qualification:"Saved-table witness, not newly proved canonical physical trajectory. The current direct-Bad terminal is distinct from the retained Negative018 supplier, which remains adopted unchanged.",
    physical_evaluations:0,old_trajectory_replays:0,old_proof_replays:0,
    next_candidate_invocations:0,full_kernel_acceptance:false,P196:"UNRESOLVED"
  };
}