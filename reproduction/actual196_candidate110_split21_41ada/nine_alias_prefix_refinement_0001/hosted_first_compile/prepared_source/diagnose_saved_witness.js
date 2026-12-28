function diagnoseSavedRolling32Aliases(summary,baseCoordinates,trie) {
  if(summary.status!=="REJECTED_BY_FINITE_SEEDED_HORN_WITNESS" ||
      summary.witness.chain.length!==156 || summary.witness.aliasLinks.length!==9)
    throw Error("Exact new closed witness required");
  const projectColor=t=>t<385?t:t===385?383:t===386?381:t<389?180:t<391?144:t<394?340:t<396?267:100;
  function color(xs,old) {
    if(xs.length<3)return old;
    const [a,b,c]=xs;
    if(a===17&&b===4&&c===13)return 385;
    if(a===8&&b===12&&c===14)return 386;
    if(a===8&&b===8)return c===4?387:388;
    if(a===6&&b===10)return c===3?389:390;
    if(a===16&&b===16)return c!==4?392:xs.length===3?391:xs[3]===9?393:392;
    if(a===13&&b===0)return c===11?394:395;
    if(a===4&&b===4)return c===7?396:397;
    return old;
  }
  function tags(q){
    const suffix32=q%32,focused=Math.floor(q/32),lengthResidue=focused%3;
    const register=Math.floor(focused/3),prefix385=register%385,trieState=Math.floor(register/385);
    const inherited=trieState<26?trie.baseRuns[trieState]:trieState-26;
    const old=Math.floor(inherited/5817),third=inherited%5817;
    const base994=Math.floor(old/(493*11)),profile493=Math.floor(old/11)%493;
    const coordinate=baseCoordinates[base994];
    return {state:q,suffix32,previousMod4:Math.floor(suffix32/8),lastMod8:suffix32%8,
      lengthResidue,prefix385,trieState,inherited,base994,base59:coordinate[0],
      pairResidueMod9:coordinate[1],pairParity:coordinate[2],profile493,
      alternatingChargeMod11:old%11,third5817:third};
  }
  const aliases=summary.witness.aliasLinks.map((a,index)=>{
    const l=a.acceptedWord.pairs,r=a.physicalInput.pairs;
    let prefix=0,suffix=0;
    while(prefix<Math.min(l.length,r.length)&&l[prefix]===r[prefix])prefix++;
    while(suffix<Math.min(l.length,r.length)&&l[l.length-1-suffix]===r[r.length-1-suffix])suffix++;
    const t=tags(a.commonState),lc=color(l,t.prefix385),rc=color(r,t.prefix385);
    if(projectColor(lc)!==t.prefix385||projectColor(rc)!==t.prefix385||lc===rc)
      throw Error("Proposed family lost projection or did not separate a saved pair");
    const leftLast=l.length?l.at(-1):0,rightLast=r.length?r.at(-1):0;
    const leftPrev=l.length>1?l.at(-2):0,rightPrev=r.length>1?r.at(-2):0;
    return {index,beforeImplication:a.beforeImplication,acceptedWord:a.acceptedWord,
      physicalInput:a.physicalInput,lengths:[l.length,r.length],lengthDifference:l.length-r.length,
      firstDifferenceFromLeftOneBased:prefix+1,leftValues:[l[prefix]??null,r[prefix]??null],
      firstDifferenceFromRightOneBased:suffix+1,rightValues:[l[l.length-1-suffix]??null,r[r.length-1-suffix]??null],
      commonPrefixLength:prefix,commonSuffixLength:suffix,retainedTags:t,
      featureComparison:{lengthMod5:[l.length%5,r.length%5],lengthMod9:[l.length%9,r.length%9],
        third:[l[2]??null,r[2]??null],fourth:[l[3]??null,r[3]??null],
        lastMod16:[leftLast%16,rightLast%16],previousMod8:[leftPrev%8,rightPrev%8]},
      proposedColors:[lc,rc],proposedProjection:t.prefix385};
  });
  const keys=Object.keys(aliases[0].featureComparison);
  return {
    schema:"P196_ROLLING32_RETIRED_NINE_ALIAS_DIAGNOSIS_V1",
    rejectedCommit:"10371392d2e49c0b4aa7cec30e562d356b2cdc00",
    root:summary.witness.rootWord,chainLength:156,aliases,
    featureSeparatedCounts:Object.fromEntries(keys.map(k=>[k,aliases.filter(a=>a.featureComparison[k][0]!==a.featureComparison[k][1]).length])),
    structuralFinding:"All nine collisions share their first two labels. Eight differ at the third label; the remaining [16,16] family differs at the fourth. Persistent selective prefix colors separate every saved alias with thirteen new register states, retaining projection to all old 385 tags.",
    proposedRegister:{oldStates:385,newStates:398,additional:13,
      colors:[
       {codes:[385],project:383,prefix:[17,4],condition:"third=13; old third=10 color retained"},
       {codes:[386],project:381,prefix:[8,12],condition:"third=14; old third=5/8 color retained"},
       {codes:[387,388],project:180,prefix:[8,8],condition:"third=4 versus all other thirds"},
       {codes:[389,390],project:144,prefix:[6,10],condition:"third=3 versus all other thirds"},
       {codes:[391,392,393],project:340,prefix:[16,16],condition:"391 pending after third4; 393 after fourth9; 392 completed alternative"},
       {codes:[394,395],project:267,prefix:[13,0],condition:"third=11 versus all other thirds"},
       {codes:[396,397],project:100,prefix:[4,4],condition:"third=7 versus all other thirds"}],
      all_completed_colors_absorbing:true,pending_state:391,
      stateCapacity:31356317480*3*398*32,
      slotCountDecimal:(31356317480n*3n*398n*32n*11n).toString(),
      global_minimality_claim:false,global_homomorphism_proof_pending:true,
      constructor_invocations:0,search_invocations:0},
    finalNegativeSegment:summary.witness.chain.slice(149),
    finalWord:summary.witness.terminalWord,
    finalConstraint:{directBad:summary.witness.directBad,mode:summary.witness.badMode,
      violatesUnitGuard:summary.witness.violatesUnitGuard,
      retainedNegativeIndices:summary.witness.retainedNegativeIndices},
    scope:"Saved literal and coordinate inspection only; no physical evaluation or old trajectory replay",
    physical_evaluations:0,old_trajectory_replays:0,old_proof_replays:0,
    full_kernel_acceptance:false,P196:"UNRESOLVED"
  };
}