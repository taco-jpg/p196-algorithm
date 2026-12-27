function thirdPreimageSubsetStep(data, profile, previous, budget) {
  const Q=profile.saved_profile_states, trans=profile.profile_transitions, masks=profile.profile_terminal_masks;
  if(Q!==493 || trans.length!==493 || masks.length!==493 || data.states.length!==46)throw Error("Exact saved inputs required");
  if(!Number.isSafeInteger(budget.maxActions)||budget.maxActions<1 ||
     !Number.isSafeInteger(budget.maxNewSubsets)||budget.maxNewSubsets<1)throw Error("Positive bounded quotas required");
  const terms=Array.from({length:46},()=>[]);
  const edges=Array.from({length:46},()=>Array.from({length:19},()=>[]));
  data.terminalRows.forEach((t,i)=>terms[t.source].push(i));
  data.edges.forEach((e,i)=>edges[e.source][e.input].push(i));
  const slot=c=>c===null?0:c/2+1;
  const s=previous||{
    schema:"third-preimage-subset-frontier-v1",status:"RUNNING",baseStates:Q,
    subsets:[[0,Q]],rows:[Array(19).fill(-1)],terminalMasks:[-1],
    cursor:0,phase:"terminals",member:0,item:0,symbol:0,destination:[],currentMask:0,
    batches:0,totalActions:0,terminalComparisons:0,transitionComparisons:0,emptyMemberAdvances:0
  };
  if(s.schema!=="third-preimage-subset-frontier-v1"||s.baseStates!==Q||s.status!=="RUNNING")throw Error("Wrong or closed frontier");
  const initialSubsets=s.subsets.length, initialCursor=s.cursor;
  const index=new Map(s.subsets.map((row,i)=>[row.join(","),i]));
  let destinationSet=new Set(s.destination),actions=0;
  while(s.status==="RUNNING"&&actions<budget.maxActions&&s.subsets.length-initialSubsets<budget.maxNewSubsets){
    if(s.cursor===s.subsets.length){s.status="COMPLETE_SAVED_TABLE_THIRD_PREIMAGE_DFA";break;}
    const current=s.subsets[s.cursor];
    if(s.phase==="terminals"){
      if(s.member===current.length){
        s.terminalMasks[s.cursor]=s.currentMask;s.phase="transitions";
        s.member=0;s.item=0;s.symbol=0;s.destination=[];destinationSet=new Set();continue;
      }
      const code=current[s.member],t=Math.floor(code/Q),q=code%Q,list=terms[t];
      if(s.item===list.length){s.member++;s.item=0;continue;}
      const term=data.terminalRows[list[s.item++]];
      const target=term.extra===null?q:trans[q][term.extra];
      if((masks[target][1]&(1<<slot(term.outputCenter)))!==0)s.currentMask|=1<<slot(term.center);
      s.terminalComparisons++;actions++;
    }else{
      if(s.symbol===19){
        s.cursor++;s.phase="terminals";s.member=0;s.item=0;s.currentMask=0;continue;
      }
      if(s.member===current.length){
        const next=s.destination.slice().sort((a,b)=>a-b),key=next.join(",");
        let target=index.get(key);
        if(target===undefined){
          target=s.subsets.length;index.set(key,target);s.subsets.push(next);
          s.rows.push(Array(19).fill(-1));s.terminalMasks.push(-1);
        }
        s.rows[s.cursor][s.symbol]=target;s.symbol++;s.member=0;s.item=0;
        s.destination=[];destinationSet=new Set();continue;
      }
      const code=current[s.member],t=Math.floor(code/Q),q=code%Q,list=edges[t][s.symbol];
      if(s.item===list.length){
        s.member++;s.item=0;s.emptyMemberAdvances++;actions++;continue;
      }
      const edge=data.edges[list[s.item++]],next=edge.target*Q+trans[q][edge.output];
      if(!destinationSet.has(next)){destinationSet.add(next);s.destination.push(next);}
      s.transitionComparisons++;actions++;
    }
  }
  s.batches++;s.totalActions+=actions;
  const summary={
    status:s.status,batch:s.batches,actions,newSubsets:s.subsets.length-initialSubsets,
    newlyCompletedSubsets:s.cursor-initialCursor,
    cumulative:{subsets:s.subsets.length,completed:s.cursor,phase:s.phase,symbol:s.symbol,
      member:s.member,item:s.item,terminalComparisons:s.terminalComparisons,
      transitionComparisons:s.transitionComparisons,totalActions:s.totalActions},
    meaning:"Saved-table one-step preimage of the second terminal mask of the exact saved493 pair machine.",
    original_graph_correspondence:"NOT_PROMOTED_BY_THIS_COMPUTATION",
    old_preimage_constructor_replays:0,old_product_replays:0,physical_step_evaluations:0,
    Lean_status:"UNCOMPILED",full_kernel_acceptance:false,P196:"UNRESOLVED"
  };
  return {state:s,summary};
}