function buildCertifiedPositivePrefixTrie(refinement, profile, third, accepted) {
  if (accepted.schema !== "p196.retained_certificate.current_coordinate_analysis.v1" ||
      accepted.positives.length !== 11 || accepted.negatives.length !== 183)
    throw Error("Exact accepted certificate word lists required");
  const P=profile.saved_profile_states,Q=third.quotient_states;
  if(P!==493||Q!==5817||refinement.new_partition.states!==994)throw Error("Wrong inherited coordinate");
  const oldCapacity=994*P*11*Q;
  function oldStep(q,a){
    const old=Math.floor(q/Q), t=q%Q, b=Math.floor(old/(P*11)), g=Math.floor(old/11)%P, c=old%11;
    const parity=refinement.new_partition.state_coordinates[b][2];
    const nc=parity===0?(c+a)%11:(c+11-a%11)%11;
    return ((refinement.new_partition.transitions[b][a]*P+profile.profile_transitions[g][a])*11+nc)*Q+third.transitions[t][a];
  }
  const prefixes=[[]],parent=[-1],letter=[-1],baseRuns=[0],children=[Array(19).fill(null)];
  const index=new Map([["",0]]);
  for(const r of accepted.positives){
    let at=0;
    for(const a of r.word.pairs){
      if(!Number.isInteger(a)||a<0||a>=19)throw Error("Invalid pair label");
      if(children[at][a]===null){
        const id=prefixes.length,prefix=prefixes[at].concat(a),key=prefix.join(",");
        if(index.has(key))throw Error("Duplicate trie prefix");
        index.set(key,id);prefixes.push(prefix);parent.push(at);letter.push(a);
        baseRuns.push(oldStep(baseRuns[at],a));children.push(Array(19).fill(null));children[at][a]=id;
      }
      at=children[at][a];
    }
  }
  const T=prefixes.length,N=oldCapacity+T;
  const project=q=>q<T?baseRuns[q]:q-T;
  const step=(q,a)=>q<T&&children[q][a]!==null?children[q][a]:T+oldStep(project(q),a);
  const run=xs=>xs.reduce((q,a)=>{
    if(!Number.isInteger(a)||a<0||a>=19)throw Error("Invalid pair label");
    return step(q,a);
  },0);
  const coordinate=r=>{
    const state=run(r.word.pairs),terminalSlot=r.word.center===null?0:r.word.center/2+1;
    return {word:r.word,state,terminalSlot,encodedSlot:state*11+terminalSlot,
      fallbackState:project(state),freshPrefix:state<T?prefixes[state]:null};
  };
  const positives=accepted.positives.map(coordinate),negatives=accepted.negatives.map(coordinate);
  const terminalMasks=Array(T).fill(0);
  positives.forEach(r=>{if(r.state>=T)throw Error("Certified prefix did not remain fresh");terminalMasks[r.state]|=1<<r.terminalSlot;});
  const conflicts=[];
  for(let i=0;i<positives.length;i++)for(let j=0;j<negatives.length;j++)
    if(positives[i].encodedSlot===negatives[j].encodedSlot)conflicts.push({positive:i,negative:j,slot:positives[i].encodedSlot});
  if(!Number.isSafeInteger(N*11))throw Error("Unsafe single-state slot");
  const separation={
    acceptedWord:{pairs:[9,3],center:10},otherWord:{pairs:[2,3,7,0],center:10},
    acceptedState:run([9,3]),otherState:run([2,3,7,0])
  };
  separation.separated=separation.acceptedState!==separation.otherState;
  return {
    schema:"p196.certified_positive_prefix_trie.v1",status:"NEW_CANDIDATE_CONSTRUCTION_ONLY",
    inheritedCapacity:oldCapacity,trieStates:T,states:N,initial:0,
    alphabetSize:19,terminalCenters:[null,0,2,4,6,8,10,12,14,16,18],
    prefixes,parent,letter,baseRuns,children,certifiedTerminalMasks:terminalMasks,
    accepted:{schema:"p196.retained_certificate.current_coordinate_analysis.v1",positives,negatives,
      existing_frontier_batches:0,current_forced_negative:[],proof_suppliers:accepted.proof_suppliers},
    firstConflictSeparation:separation,positiveNegativeConflicts:conflicts,
    projectionSemantics:"Fresh states 0..T-1 store exact complete pair-list prefixes; old states are shifted by T. Mismatches fall into the unchanged old DFA and never re-enter the trie. Terminal centers remain separate.",
    copiedFinalsLanguageStatus:"Requires the accompanying UNCOMPILED projection/run proof; no repair is claimed if finals are merely copied.",
    physical_evaluations:0,old_product_replays:0,compiler_calls:0,full_kernel_acceptance:false,P196:"UNRESOLVED"
  };
}