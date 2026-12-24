'use strict';
// Prepared only: no file I/O, model build, propagation, or CLI.
// Restrictions are source-only at aec82d955ca84f6a87cdc2b36b92d0f9ee6813ec.
const assert=require('node:assert/strict');
const BAD_TUPLES=Object.freeze([
 {phase:49,tuple:[10,3,10],theorem:'SavedFiveCuts.caps_phase49_bad_excluded_of_caps'},
 {phase:50,tuple:[0,8,1],theorem:'SavedFiveCuts.caps_phase50_bad_excluded_of_caps'},
 {phase:52,tuple:[13,8,9],theorem:'SavedFiveSpecial52.caps_phase52_special_excluded_of_caps'},
 {phase:52,tuple:[13,8,13],theorem:'SavedFiveThreeCuts.caps_phase52_three_bad_excluded_of_caps.1'},
 {phase:52,tuple:[13,17,1],theorem:'SavedFiveThreeCuts.caps_phase52_three_bad_excluded_of_caps.2.1'},
 {phase:52,tuple:[13,17,5],theorem:'SavedFiveThreeCuts.caps_phase52_three_bad_excluded_of_caps.2.2'},
 {phase:53,tuple:[12,18],theorem:'SavedFivePhase53.caps_phase53_bad_excluded_of_caps'}
].map(c=>Object.freeze({...c,tuple:Object.freeze(c.tuple)})));
const VALUE_CUTS=Object.freeze([
 {phase:49,column:2,value:10},{phase:50,column:2,value:1},
 {phase:52,column:2,value:1},{phase:52,column:2,value:5},{phase:53,column:1,value:18}
].map(Object.freeze));
const OFFSETS=Object.freeze([0,80,160]);
const equal=(a,b)=>a.length===b.length&&a.every((x,j)=>x===b[j]);
function rejectingPatterns(phase,prefix){
 return BAD_TUPLES.flatMap((cut,index)=>cut.phase===phase&&equal(cut.tuple,prefix)?[index]:[]);
}
function refineRelations(relations){
 assert.equal(relations.length,24);assert.equal(new Set(relations.map(r=>r.t)).size,24);
 return relations.map(r=>{
  const t=r.t,k=r.sourceArity,n=r.targetArity;
  assert(OFFSETS.includes(r.offset));assert.equal(t,r.offset+r.phase);
  assert(r.phase>=45&&r.phase<=52);assert.equal(r.phase,t%80);assert.equal(r.next,t+1);
  assert.equal(k,r.phase<=48?4:3);assert.equal(n,k-(t%4===0?1:0));
  assert.equal(r.ids.length,k+1+n);
  for(let j=0;j<k;j++)assert.equal(r.ids[j],23*t+j);
  assert.equal(r.ids[k],22320+24*t+k);
  for(let j=0;j<n;j++)assert.equal(r.ids[k+1+j],23*(t+1)+j);
  const kept=[],rejected=[];
  r.table.forEach((tuple,index)=>{
   assert.equal(tuple.length,k+1+n);assert(tuple[k]===0||tuple[k]===1);
   const Q=tuple.slice(0,k),Z=tuple.slice(k+1);
   const sourceRejects=rejectingPatterns(r.phase,Q),targetRejects=rejectingPatterns(r.phase+1,Z);
   if(sourceRejects.length||targetRejects.length)
    rejected.push({originalTableIndex:index,originalSavedIndex:r.savedIndices[index],
      source:Q,inward:tuple[k],target:Z,sourceRejects,targetRejects});
   else kept.push(index);
  });
  return {...r,ids:r.ids.slice(),names:r.names.slice(),table:kept.map(i=>r.table[i].slice()),
   savedIndices:kept.map(i=>r.savedIndices[i]),originalTableIndices:kept,rejectedByProjectedCuts:rejected};
 });
}
// Caller supplies a disposable baseline copy. Arm B never calls this function.
function applyValueCuts(domains,P){
 assert.equal(P.K,23);assert.equal(P.T,240);
 const records=[];
 for(const offset of OFFSETS)for(const cut of VALUE_CUTS){
  const t=offset+cut.phase,id=P.X[t][cut.column];assert.equal(id,23*t+cut.column);
  const before=domains[id],after=before&~(1<<cut.value);domains[id]=after;
  records.push({t,id,column:cut.column,forbiddenValue:cut.value,before,after});
 }
 return {records,contradiction:records.some(r=>r.after===0)};
}
module.exports={BAD_TUPLES,VALUE_CUTS,OFFSETS,rejectingPatterns,refineRelations,applyValueCuts};
