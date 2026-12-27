function buildPersistentLeadingMemory(trie, rejected) {
 if(trie.schema!=="p196.certified_positive_prefix_trie.v1"||trie.trieStates!==26)throw Error("Exact trie required");
 if(rejected.status!=="REJECTED_BY_FINITE_SEEDED_HORN_WITNESS")throw Error("Exact rejected witness required");
 const N=19*trie.states+1;
 if(!Number.isSafeInteger(N*11))throw Error("Unsafe single-state slot");
 const map=r=>{
  const state=r.word.pairs.length===0?0:1+19*r.state+r.word.pairs[0];
  return {...r,state,encodedSlot:state*11+r.terminalSlot,trieState:r.state,leadingPair:r.word.pairs[0]??null};
 };
 const aliases=rejected.witness.aliasLinks.map((a,index)=>{
  const left=a.acceptedWord.pairs[0],right=a.physicalInput.pairs[0];
  if(left===undefined||right===undefined||left<0||left>=19||right<0||right>=19)throw Error("Exact nonempty label domain required");
  const leftState=1+19*a.commonState+left,rightState=1+19*a.commonState+right;
  return {index,left:a.acceptedWord,right:a.physicalInput,oldCommonState:a.commonState,leftState,rightState,separated:leftState!==rightState};
 });
 return {schema:"p196.persistent_leading_pair_candidate.v1",status:"NEW_UNIFORM_ALL_LENGTH_REFINEMENT",
  states:N,trieStates:26,inheritedTrieCapacity:trie.states,tagCount:19,initial:0,
  terminalCenters:trie.terminalCenters,accepted:{...trie.accepted,positives:trie.accepted.positives.map(map),negatives:trie.accepted.negatives.map(map)},
  previousAliasFamily:aliases,allPreviousAliasesCut:aliases.every(a=>a.separated),
  semantics:"Initial state zero; every nonempty run encodes 1 + 19 * trie_state + first_pair_label. The first pair label persists through all later transitions. Center slots are unchanged.",
  domain:"The computational alphabet is exactly 0..18. The Lean generic constructor uses label modulo 19 outside that alphabet and preserves the underlying language for every Nat label.",
  old_product_replays:0,physical_evaluations:0,Lean_status:"UNCOMPILED",full_kernel_acceptance:false,P196:"UNRESOLVED"};
}