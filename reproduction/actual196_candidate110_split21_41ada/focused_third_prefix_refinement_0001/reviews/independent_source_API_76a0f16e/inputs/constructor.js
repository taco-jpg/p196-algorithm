function constructFocused385(refinement, profile, third, trie, donor, negativeRows, aliases, supplier) {
  if(donor.schema!=="p196.length_mod3_two_pair_candidate.v1"||trie.trieStates!==26||profile.saved_profile_states!==493||third.quotient_states!==5817)throw Error("Exact saved constructor inputs required");
  const R=385,T=26,P=493,Q=5817,base=trie.states;
  const bigN=BigInt(base)*385n*3n,bigSlots=bigN*11n;
  if(bigSlots>=(1n<<53n))throw Error("Unsafe individual slots");
  const N=Number(bigN),slotCount=Number(bigSlots);
  function focusedTag(oldTag,w){if(w.pairs.length<3)return oldTag;const a=w.pairs[2];return oldTag===184?(a===5||a===8?382:381):oldTag===347?(a===10?384:383):oldTag;}
  function tagNext(tag,a){return tag===0?1+a:tag<20?20+(tag-1)*19+a:tag===184?(a===5||a===8?382:381):tag===347?(a===10?384:383):tag;}
  function step(q,a){
    if(!Number.isInteger(a)||a<0||a>=19)throw Error("Pair label outside saved alphabet");
    const r=Math.floor(q/3),tag=r%R,t=Math.floor(r/R),old=t<T?trie.baseRuns[t]:t-T;
    let nextTrie;
    if(t<T&&trie.children[t][a]!==null)nextTrie=trie.children[t][a];
    else{
      const z=Math.floor(old/Q),h=old%Q,b=Math.floor(z/(P*11)),g=Math.floor(z/11)%P,charge=z%11,parity=refinement.new_partition.state_coordinates[b][2];
      const nextCharge=parity===0?(charge+a)%11:(charge+11-a%11)%11;
      const nextOld=(refinement.new_partition.transitions[b][a]*P+profile.profile_transitions[g][a])*11+nextCharge;
      nextTrie=T+nextOld*Q+third.transitions[h][a];
    }
    return 3*(R*nextTrie+tagNext(tag,a))+(q%3+1)%3;
  }
  const terminalSlot=w=>w.center===null?0:w.center/2+1;
  const kept=[];
  function inherited(r){
    const {twoPairState,...rest}=r,tag=focusedTag(r.prefixTag,r.word),registerState=R*r.trieState+tag,state=3*registerState+r.lengthResidue;
    const out={...rest,state,encodedSlot:state*11+r.terminalSlot,prefixTag:tag,registerState,oldPrefixTag:r.prefixTag,historical_width2:{state:r.state,encodedSlot:r.encodedSlot,twoPairState},coordinate_derivation:"Algebraic register replacement; old fallback run retained"};
    kept.push(out);return out;
  }
  const positives=donor.accepted.positives.map(inherited),negatives=donor.accepted.negatives.map(inherited),byWord=new Map(negatives.map((r,i)=>[JSON.stringify(r.word),i]));
  let newWordEvaluations=0,existingWordAliases=0;
  for(const row of negativeRows)for(let member=0;member<row.words.length;member++){
    const w=row.words[member],key=JSON.stringify(w),source={row:row.row,member_index:member,checked_theorem:"Negative018."+row.row+"_checked",suffix_theorem:"NativeContinuation.badChain_all_rejected"};
    if(byWord.has(key)){const r=negatives[byWord.get(key)];(r.additional_suppliers||=[]).push(source);existingWordAliases++;continue;}
    let q=0;for(const a of w.pairs)q=step(q,a);newWordEvaluations++;
    const rs=Math.floor(q/3),t=Math.floor(rs/R),tag=rs%R,ts=terminalSlot(w);
    if(!Number.isInteger(ts)||ts<0||ts>=11)throw Error("Exact center slots required");
    const r={word:w,state:q,terminalSlot:ts,encodedSlot:q*11+ts,registerState:rs,trieState:t,prefixTag:tag,lengthResidue:q%3,fallbackState:t<T?trie.baseRuns[t]:t-T,additional_suppliers:[source],coordinate_derivation:"New current-candidate word evaluation over unchanged saved tables"};
    byWord.set(key,negatives.length);negatives.push(r);
  }
  const family=aliases.map(a=>{
    const oldR=Math.floor(a.commonState/3),oldTag=oldR%381,t=Math.floor(oldR/381),clock=a.commonState%3,ta=focusedTag(oldTag,a.acceptedWord),tb=focusedTag(oldTag,a.physicalInput);
    return {acceptedWord:a.acceptedWord,physicalInput:a.physicalInput,oldCommonState:a.commonState,oldTag,newTagA:ta,newTagB:tb,newStateA:3*(R*t+ta)+clock,newStateB:3*(R*t+tb)+clock,separated:ta!==tb,old_fallback_recomputed:false};
  });
  if(!family.every(x=>x.separated))throw Error("Focused colors fail an observed alias");
  const negativeSlots=new Set(negatives.map(r=>r.encodedSlot)),conflicts=positives.filter(r=>negativeSlots.has(r.encodedSlot));
  for(const r of [...positives,...negatives])if(!Number.isSafeInteger(r.state)||r.state<0||r.state>=N||!Number.isSafeInteger(r.encodedSlot)||r.encodedSlot>=slotCount)throw Error("Current coordinate bound");
  const accepted={...donor.accepted,positives,negatives,existing_frontier_batches:0,current_forced_negative:conflicts,historical_prior_metadata:{existing_frontier_batches:donor.accepted.existing_frontier_batches,current_forced_negative:donor.accepted.current_forced_negative},proof_suppliers:{...donor.accepted.proof_suppliers,additional_negative:supplier}};
  return {schema:"p196.focused385_length3_candidate.v1",status:conflicts.length?"REJECTED_FINITE_POSITIVE_NEGATIVE_COLLISION":"NEW_CANDIDATE_NOT_YET_SEARCHED",states:N,slotCount,registerStates:R,inheritedRegisterCapacity:R*base,inheritedTrieCapacity:base,modulus:3,initial:0,rules:{pending184:{prefix:[8,12],specialThirds:[5,8],specialTarget:382,otherTarget:381},pending347:{prefix:[17,4],specialThirds:[10],specialTarget:384,otherTarget:383},absorbing:[381,382,383,384]},accepted,observedAliasFamily:family,positiveNegativeConflicts:conflicts,encoding:"state=3*(385*trieState+registerTag)+lengthResidue; slots=state*11+terminalSlot; product tuples are strings",counters:{retained_coordinate_transports:kept.length,new_current_word_evaluations:newWordEvaluations,existing_word_aliases:existingWordAliases,physical_evaluations:0,old_product_replays:0,old_proof_replays:0},Lean_status:"UNCOMPILED",full_kernel_acceptance:false,P196:"UNRESOLVED"};
}