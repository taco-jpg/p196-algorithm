function buildLengthModuloThree(base,rejected){
 if(base.schema!=="p196.persistent_two_pair_candidate.v1"||rejected.status!=="REJECTED_BY_FINITE_SEEDED_HORN_WITNESS")throw Error("Exact width-two candidate and closed rejection required");
 const states=base.states*3;
 if(!Number.isSafeInteger(states*11))throw Error("Unsafe individual terminal slot");
 const map=r=>{const lengthResidue=r.word.pairs.length%3,state=3*r.state+lengthResidue;return{...r,state,encodedSlot:state*11+r.terminalSlot,twoPairState:r.state,lengthResidue};};
 const aliases=rejected.witness.aliasLinks.map((a,index)=>({index,left:a.acceptedWord,right:a.physicalInput,oldCommonState:a.commonState,leftState:3*a.commonState+a.acceptedWord.pairs.length%3,rightState:3*a.commonState+a.physicalInput.pairs.length%3,separated:a.acceptedWord.pairs.length%3!==a.physicalInput.pairs.length%3}));
 return{schema:"p196.length_mod3_two_pair_candidate.v1",status:"NEW_UNIFORM_LENGTH_REFINEMENT",states,inheritedTwoPairCapacity:base.states,inheritedTrieCapacity:base.inheritedTrieCapacity,modulus:3,initial:0,
 accepted:{...base.accepted,positives:base.accepted.positives.map(map),negatives:base.accepted.negatives.map(map)},
 previousAliasFamily:aliases,allPreviousAliasesCut:aliases.every(a=>a.separated),encoding:"State=3*oldTwoPairState+lengthMod3; the clock increments at every pair label. Centers remain separate.",
 scope:"Cuts this complete saved three-alias family. A period-six repeated-nine loop may still exist; no universal finite-memory sufficiency is claimed.",
 physical_evaluations:0,old_product_replays:0,Lean_status:"UNCOMPILED",full_kernel_acceptance:false,P196:"UNRESOLVED"};
}