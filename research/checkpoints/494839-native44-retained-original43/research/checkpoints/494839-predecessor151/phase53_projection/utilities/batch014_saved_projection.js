function appendSavedBatch014(input) {
  "use strict";
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const key=q=>JSON.stringify(q);
  const checks=[];
  const check=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok)throw new Error(label);};
  const prior=input.prior, data=input.data, phases=[53,133,213];
  check(prior.phaseResults.length===3,"three preserved prior phases");
  check(eq(data.results.map(r=>r.phase),phases),"three actual new phases");
  check(eq(data.slice,[180,204]),"new disjoint slice180..204");
  check(data.spec===input.baseline.spec,"same exact Spec");
  check(data.previousWitnessBlob==="3257ece65025099e9c04a28cc3b2b37ea7874a37","same baseline pin");
  const literalMatch=input.source.match(/def excluded : List \(List Nat\) := (\[.*\])/);
  check(!!literalMatch,"complete excluded literal");
  const sourceExcluded=JSON.parse(literalMatch[1]);
  const result=JSON.parse(JSON.stringify(prior));
  result.schema="p196-saved-phase53-six-to-four-projection-v2";
  result.history={prior_result:input.priorPin,new_batch_data:input.dataPin,new_batch_source:input.sourcePin};
  result.phaseResults=[];
  for(const phase of phases) {
    const old=prior.phaseResults.find(r=>r.phase===phase);
    const witnesses=input.baseline.results.find(r=>r.phase===phase).survivors;
    const records=data.results.find(r=>r.phase===phase).records;
    check(old.testedCount===180&&old.excludedCount===70&&old.testedPositiveCount===110&&old.untestedCount===129,"old counts phase"+phase);
    check(records.length===24,"24 new records phase"+phase);
    const newExcluded=[],positive=[];
    for(let j=0;j<24;j++) {
      const r=records[j], expected=witnesses[180+j];
      check(eq(r.p,expected.slice(0,6))&&eq(r.priorWitness,expected),"exact saved original row phase"+phase+" index"+(180+j));
      check(r.counts.length===4&&r.passes.length===4&&r.counts.every(Number.isInteger)&&r.passes.every(Number.isInteger),"four saved counts phase"+phase+" index"+j);
      if(r.witness===null) {
        check(r.passes[3]===0,"recorded zero final pass phase"+phase+" index"+j);
        newExcluded.push(r.p);
      } else {
        check(r.witness.length===10&&eq(r.witness.slice(0,6),r.p)&&r.witness.every(n=>Number.isInteger(n)&&0<=n&&n<=18)&&r.passes[3]===1,"retained ten-entry record phase"+phase+" index"+j);
        positive.push(r.p);
      }
    }
    check(eq(newExcluded,sourceExcluded),"all eight source/data exclusions phase"+phase);
    check(newExcluded.length===8&&positive.length===16,"8 negative16 positive phase"+phase);
    const oldExcluded=new Set(old.excluded.map(key));
    check(newExcluded.every(q=>!oldExcluded.has(key(q))),"disjoint negative union phase"+phase);
    const removed=new Set(newExcluded.map(key));
    const current=JSON.parse(JSON.stringify(old));
    current.testedCount=204;
    current.excluded=old.excluded.concat(newExcluded);
    current.excludedCount=current.excluded.length;
    current.testedPositiveCount=126;
    current.untestedCount=105;
    current.residual=old.residual.filter(q=>!removed.has(key(q)));
    current.residualCount=current.residual.length;
    current.fibers=old.fibers.map(f=>{
      const g=JSON.parse(JSON.stringify(f));
      const rr=records.filter(r=>eq(r.p.slice(0,4),f.prefix4));
      const n=rr.filter(r=>r.witness===null).length;
      g.excludedCount+=n;g.testedPositiveCount+=rr.length-n;
      g.untestedCount-=rr.length;g.residualCount-=n;
      check(g.baselineCount===g.excludedCount+g.testedPositiveCount+g.untestedCount&&g.residualCount===g.testedPositiveCount+g.untestedCount,"exact fiber partition phase"+phase+" "+key(f.prefix4));
      check(!removed.has(key(g.representative.prefix6)),"prior explicit representative retained phase"+phase+" "+key(f.prefix4));
      return g;
    });
    current.batchSummary.push({batch:14,slice:[180,204],tested:24,excluded:8,positive:16,excludedPrefixes:newExcluded});
    current.eliminatedBaselineFour=current.fibers.filter(f=>f.residualCount===0).map(f=>f.prefix4);
    current.eliminatedSavedDAGFour=current.eliminatedBaselineFour.filter(p=>prior.savedDAGFour.some(q=>eq(q,p)));
    check(current.excludedCount===78&&current.residualCount===231,"new cumulative78/231 phase"+phase);
    check(current.fibers.reduce((s,f)=>s+f.testedPositiveCount,0)===126&&current.fibers.reduce((s,f)=>s+f.untestedCount,0)===105,"new cumulative126/105 phase"+phase);
    result.phaseResults.push(current);
  }
  for(let i=1;i<3;i++){
    check(eq(data.results[0].records,data.results[i].records),"complete new saved phase records equal"+i);
    for(const field of ["fibers","excluded","residual","batchSummary"])check(eq(result.phaseResults[0][field],result.phaseResults[i][field]),"complete current phase projection equal"+field+i);
  }
  result.conclusion={...prior.conclusion,newFourPrefixExclusions:result.phaseResults[0].eliminatedSavedDAGFour,
    allBaselineFibersRemain:result.phaseResults[0].fibers.every(f=>f.residualCount>0)};
  result.operations={...prior.operations,newBatch14SavedRecordInspections:72,previousResultPreserved:true};
  return {checks,result};
}