function buildPersistentTwoPairMemory(trie,rejected) {
 if(trie.schema!=="p196.certified_positive_prefix_trie.v1"||rejected.status!=="REJECTED_BY_FINITE_SEEDED_HORN_WITNESS")throw Error("Exact current trie and closed witness required");
 const tag=xs=>xs.length===0?0:xs.length===1?1+xs[0]:20+19*xs[0]+xs[1];
 const states=381*trie.states;
 if(!Number.isSafeInteger(states*11))throw Error("Individual slot exceeds safe integer");
 const map=r=>{const t=tag(r.word.pairs),state=381*r.state+t;return{...r,state,encodedSlot:state*11+r.terminalSlot,trieState:r.state,prefixTag:t,firstTwo:r.word.pairs.slice(0,2)};};
 const aliases=rejected.witness.aliasLinks.map((a,index)=>{
  const oldTrieState=Math.floor((a.commonState-1)/19),leftTag=tag(a.acceptedWord.pairs),rightTag=tag(a.physicalInput.pairs);
  return{index,left:a.acceptedWord,right:a.physicalInput,oldTrieState,leftTag,rightTag,leftState:381*oldTrieState+leftTag,rightState:381*oldTrieState+rightTag,separated:leftTag!==rightTag};
 });
 return{schema:"p196.persistent_two_pair_candidate.v1",status:"NEW_UNIFORM_TWO_PAIR_PREFIX_REFINEMENT",states,inheritedTrieCapacity:trie.states,tagCount:381,initial:0,
 accepted:{...trie.accepted,positives:trie.accepted.positives.map(map),negatives:trie.accepted.negatives.map(map)},
 previousAliasFamily:aliases,allPreviousAliasesCut:aliases.every(a=>a.separated),
 encoding:"tag 0 empty, 1+a for one label, 20+19*a+b after two labels; filled tags persist forever. State=381*trieState+tag.",
 distinction:"Whole first-two-label prefix at every suffix length, not unconditional acceptance.",
 physical_evaluations:0,old_product_replays:0,Lean_status:"UNCOMPILED",full_kernel_acceptance:false,P196:"UNRESOLVED"};
}