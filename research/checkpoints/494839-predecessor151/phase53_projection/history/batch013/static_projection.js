function projectSavedSixToFour(input) {
  "use strict";
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const key=q=>JSON.stringify(q);
  const assert=(p,label)=>{if(!p)throw new Error(label);};
  const unique=xs=>{const seen=new Set();return xs.filter(x=>{const k=key(x);if(seen.has(k))return false;seen.add(k);return true;});};
  const phases=[53,133,213];
  assert(eq(input.baseline.results.map(r=>r.phase),phases),"baseline actual phases");
  const phase53=input.sourceStages.find(s=>s.phase===53);
  assert(phase53!==undefined,"saved DAG phase53");
  assert(phase53.states.every(q=>Array.isArray(q)&&q.length===4),"DAG retained width4");
  const dagFour=unique(phase53.states);
  const dagRowToFour=phase53.states.map(q=>dagFour.findIndex(p=>eq(p,q)));
  assert(input.batches.length===13,"thirteen disjoint saved batches");
  const phaseResults=[];
  for(const phase of phases){
    const prior=input.baseline.results.find(r=>r.phase===phase).survivors;
    assert(prior.length===309&&prior.every(q=>q.length===9),"309 original nine-entry records");
    const six=prior.map(q=>q.slice(0,6));
    assert(unique(six).length===309,"one witness for each six-prefix");
    assert(six.every(q=>q[0]===12&&((q[1]===10&&q[2]===2)||(q[1]===14&&q[2]===12))),"restricted pair branches");
    const checked=[],batchSummary=[];
    let at=0;
    for(let i=0;i<input.batches.length;i++){
      const data=input.batches[i];
      assert(data.spec===input.baseline.spec,"exact Spec binding");
      assert((data.previousWitnessBlob||data.prior)==="3257ece65025099e9c04a28cc3b2b37ea7874a37","exact baseline binding");
      assert(eq(data.results.map(r=>r.phase),phases),"all three actual batch phases");
      const records=data.results.find(r=>r.phase===phase).records;
      const count=i<11?12:24;
      assert(records.length===count,"batch record count");
      if(data.slice)assert(eq(data.slice,[at,at+count]),"saved slice endpoints");
      const excluded=[];
      for(let j=0;j<count;j++){
        const r=records[j];
        assert(eq(r.p,six[at+j]),"exact original slice order");
        assert(eq(r.priorWitness,prior[at+j]),"exact original nine-entry positive control");
        assert(r.counts.length===4&&r.passes.length===4,"four saved staged levels");
        assert(r.counts.every(n=>Number.isInteger(n)&&n>=0)&&r.passes.every(n=>Number.isInteger(n)&&n>=0),"saved integer counts");
        if(r.witness===null){
          assert(r.passes[3]===0,"recorded empty ten-entry search");
          excluded.push(r.p);
        } else {
          assert(r.witness.length===10&&eq(r.witness.slice(0,6),r.p),"positive witness preserves six-prefix");
          assert(r.witness.every(n=>Number.isInteger(n)&&n>=0&&n<=18),"positive witness alphabet");
          assert(r.passes[3]===1,"first saved positive witness");
        }
        checked.push({baselineIndex:at+j,batch:i+1,record:r});
      }
      batchSummary.push({batch:i+1,slice:[at,at+count],tested:count,excluded:excluded.length,positive:count-excluded.length,excludedPrefixes:excluded});
      at+=count;
    }
    assert(at===180&&unique(checked.map(r=>r.record.p)).length===180,"exact disjoint tested union");
    const excluded=checked.filter(r=>r.record.witness===null).map(r=>r.record.p);
    assert(excluded.length===70,"cumulative 70 exclusions");
    const testedPositive=checked.filter(r=>r.record.witness!==null);
    assert(testedPositive.length===110,"110 tested positive records");
    const excludedSet=new Set(excluded.map(key)),testedMap=new Map(checked.map(r=>[key(r.record.p),r]));
    const residual=six.filter(q=>!excludedSet.has(key(q)));
    assert(residual.length===239,"239 residual six-prefixes");
    const four=unique(six.map(q=>q.slice(0,4)));
    const fibers=four.map(p=>{
      const all=six.map((q,index)=>({q,index})).filter(x=>eq(x.q.slice(0,4),p));
      const removed=all.filter(x=>excludedSet.has(key(x.q)));
      const positives=all.filter(x=>testedMap.has(key(x.q))&&testedMap.get(key(x.q)).record.witness!==null);
      const untested=all.filter(x=>!testedMap.has(key(x.q)));
      const kept=all.filter(x=>!excludedSet.has(key(x.q)));
      const representative=positives.length?positives[0]:kept[0];
      return {prefix4:p,baselineCount:all.length,excludedCount:removed.length,testedPositiveCount:positives.length,untestedCount:untested.length,residualCount:kept.length,
        inSavedDAG:dagFour.some(q=>eq(q,p)),
        representative:representative?{baselineIndex:representative.index,prefix6:representative.q,status:positives.length?"TESTED_TEN_ENTRY_LOCAL_WITNESS":"UNTESTED_AT_TEN_ENTRIES",priorNineEntryWitness:prior[representative.index],tenEntryWitness:positives.length?testedMap.get(key(representative.q)).record.witness:null,batch:positives.length?testedMap.get(key(representative.q)).batch:null}:null};
    });
    const eliminated=fibers.filter(f=>f.residualCount===0).map(f=>f.prefix4);
    phaseResults.push({phase,baselineSixCount:six.length,testedCount:checked.length,excludedCount:excluded.length,testedPositiveCount:testedPositive.length,untestedCount:six.length-checked.length,residualCount:residual.length,
      baselineFourCount:four.length,baselineFour:four,fibers,batchSummary,excluded,residual,
      eliminatedBaselineFour:eliminated,eliminatedSavedDAGFour:eliminated.filter(p=>dagFour.some(q=>eq(q,p)))});
  }
  const first=phaseResults[0];
  for(let i=1;i<phaseResults.length;i++){
    const r=phaseResults[i];
    for(const field of ["baselineFour","fibers","batchSummary","excluded","residual","eliminatedBaselineFour","eliminatedSavedDAGFour"])assert(eq(first[field],r[field]),"exact saved phase agreement: "+field);
    for(let b=0;b<input.batches.length;b++)assert(eq(input.batches[b].results[0].records,input.batches[b].results[i].records),"complete batch phase records agree");
  }
  const covered=dagFour.filter(p=>first.baselineFour.some(q=>eq(p,q)));
  const uncovered=dagFour.filter(p=>!first.baselineFour.some(q=>eq(p,q)));
  return {schema:"p196-saved-phase53-six-to-four-projection-v1",status:"SAVED_DATA_NEGATIVE_FOUR_PREFIX_PROJECTION_NO_MODEL_EVALUATION",
    baselineScope:[[10,2],[14,12]],actualPhases:phases,savedDAGRowCount:phase53.states.length,savedDAGRowToFour:dagRowToFour,savedDAGFourCount:dagFour.length,savedDAGFour:dagFour,
    coveredDAGFour:covered,coveredDAGFourCount:covered.length,outsideBaselineDAGFour:uncovered,outsideBaselineDAGFourCount:uncovered.length,
    phaseResults,conclusion:{newFourPrefixExclusions:first.eliminatedSavedDAGFour,allBaselineFibersRemain:first.fibers.every(f=>f.residualCount>0),
      actualCapFeasibilityClaim:false,baselineActualCoverEstablishedByThisProjection:false,excludedSourceCompilationClaim:false},
    operations:{savedJSONAndLiteralProjectionOnly:true,transitionModelCalls:0,extensionEnumerationCalls:0,stagedPredicateEvaluations:0,LeanInvocations:0,originalArtifactAccesses:0}};
}