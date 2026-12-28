return function(INPUT){
 if(INPUT.schema!=="direct386-two-J-sixth-column-incremental-input-v1")throw Error("input schema");
 const extend=new Function(INPUT.constructor.raw)(),keys=INPUT.runs.map(r=>JSON.stringify(r.base.target));
 if(JSON.stringify(keys)!==JSON.stringify(["[1,3,10,13,10]","[1,3,10,13,11]"]))throw Error("scope");
 const saved=JSON.parse(INPUT.savedFiveResult.raw);
 for(const r of INPUT.runs){
  const original=saved.rows.find(v=>JSON.stringify(v.target)===JSON.stringify(r.base.target));
  if(JSON.stringify(original)!==JSON.stringify(r.base))throw Error("saved base altered");
  if(r.base.nonOverflow.length!==0||r.base.overflow.length!==16)throw Error("saved mode/count");
  if(JSON.stringify(r.tails)!==JSON.stringify([9,10,11,12,13,14,15,16,17,18]))throw Error("tail scope");
 }
 const components=INPUT.runs.map(r=>extend(r));
 const rows=components.flatMap(r=>r.rows);
 const emptyTargets=rows.filter(r=>r.predecessors.length===0).map(r=>r.target);
 const summary=components.map(c=>({baseTarget:c.baseTarget,counts:c.counts,nonemptyTails:c.rows.filter(r=>r.predecessors.length>0).map(r=>r.target[5]),emptyTails:c.rows.filter(r=>r.predecessors.length===0).map(r=>r.target[5]),perTail:c.rows.map(r=>({tail:r.target[5],parents:r.predecessors.length}))}));
 return {schema:"direct386-two-J-sixth-column-incremental-result-v1",status:"COMPUTATIONAL_LEAN_TABLE_PENDING",claim:INPUT.claim,constructor:INPUT.constructor.pin,savedFiveSource:INPUT.savedFiveSource.pin,savedFiveResult:INPUT.savedFiveResult.pin,components,rows,summary,emptyTargets,counts:{targets:rows.length,parentEntries:rows.reduce((s,r)=>s+r.predecessors.length,0),nongrowingEntries:rows.reduce((s,r)=>s+r.nonOverflow.length,0),growingEntries:rows.reduce((s,r)=>s+r.overflow.length,0),savedParentPortRecoveries:components.reduce((s,c)=>s+c.counts.savedParentPortRecoveries,0),newExtensionTests:components.reduce((s,c)=>s+c.counts.newExtensionTests,0)},execution:{batchInvocations:1,componentExtensions:2,eachComponentInvocations:1,oldPrefixInverseCalls:0,ancestorComparisons:0,descendantExtensions:0,nativeInvocations:0},freeTargetReflectedCarry6:true};
};