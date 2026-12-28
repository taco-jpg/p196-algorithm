return function(input,inverse) {
 const key=w=>w.join(","),carry=(a,z)=>Math.floor((a+z)/10),digit=(a,z)=>(a+z)%10;
 const five=new Map(input.savedFiveRows.map(r=>[key(r.target),r])),known=new Map(input.savedSixRows.map(r=>[key(r.target),r])),portsCache=new Map((input.savedPorts||[]).map(r=>[key(r.target),r.ports])),blockedSet=new Set(input.blockedOtherOwnerTargets.map(key));
 const counts={incrementalSixTargets:0,fullSixTargets:0,savedFivePortRecoveries:0,savedFiveParentsRecovered:0,extensionTests:0,noOverflowCalls:0,overflowTailCalls:0};
 function portsFor(base) {
  const bk=key(base.target);if(portsCache.has(bk))return portsCache.get(bk);
  const ports=[];
  for(const [mode,parents]of [["nongrowing",base.nonOverflow],["growing",base.overflow]])for(const parent of parents){
   let x=0,y=0,start=0;
   if(mode==="growing"){const a0=base.target[0]<=9?base.target[0]+9:9;if(parent[0]!==a0)throw Error("Growing initial");x=carry(a0,0);y=1;start=1;}
   for(let i=start;i<5;i++){const zs=[0,1].filter(z=>mode==="nongrowing"?carry(parent[i],z)===y&&base.target[i]===digit(parent[i],x)+digit(parent[i],z):carry(parent[i-1],z)===y&&base.target[i]===digit(parent[i],x)+digit(parent[i-1],z));if(zs.length!==1)throw Error("Nonunique saved port");x=carry(parent[i],x);y=zs[0];}
   if(mode==="growing"&&![0,1].some(z=>carry(parent[4],z)===y))throw Error("Terminal5");
   ports.push({mode,parent,x,y});
  }
  portsCache.set(bk,ports);counts.savedFivePortRecoveries++;counts.savedFiveParentsRecovered+=ports.length;return ports;
 }
 function extend(word,base){
  const ng=[],g=[],tail=word[5];for(const p of portsFor(base))for(let a=0;a<19;a++)for(let z=0;z<2;z++){counts.extensionTests++;if(p.mode==="nongrowing"){if(carry(a,z)===p.y&&tail===digit(a,p.x)+digit(a,z))ng.push([...p.parent,a]);}else if(carry(p.parent[4],z)===p.y&&tail===digit(a,p.x)+digit(p.parent[4],z)&&[0,1].some(u=>carry(a,u)===z))g.push([...p.parent,a]);}
  return{r:4,target:word,nonOverflow:ng,overflow:g,predecessors:[...ng,...g],construction:"incremental_saved_five_row",baseTarget:base.target};
 }
 const queue=input.roots.map(word=>({word,depth:0})),seen=new Set(),rows=[],blocked=[];let pos=0;
 while(pos<queue.length&&rows.length<input.maxNewTargets){const item=queue[pos++],k=key(item.word);if(seen.has(k))continue;seen.add(k);if(item.word.length!==6)throw Error("Width6");let row=known.get(k);
  if(!row){if(blockedSet.has(k)){blocked.push(item);continue;}const base=five.get(key(item.word.slice(0,5)));if(base){row=extend(item.word,base);counts.incrementalSixTargets++;}else{const got=inverse({targets:[{r:4,word:item.word}]});if(got.rows.length!==1||key(got.rows[0].target)!==k)throw Error("Full6 returned wrong target");row={...got.rows[0],construction:"new_full_six_inverse"};counts.fullSixTargets++;counts.noOverflowCalls+=got.counts.noOverflowCalls;counts.overflowTailCalls+=got.counts.overflowTailCalls;}row.distanceFromInitial=item.depth;rows.push(row);known.set(k,row);}
  for(const word of row.predecessors)if(!seen.has(key(word)))queue.push({word,depth:item.depth+1});
 }
 const pendingMap=new Map();for(const item of queue.slice(pos))if(!seen.has(key(item.word)))pendingMap.set(key(item.word),item);
 return{schema:"root370-first-J-six-new-descendants-result-v1",status:"COMPUTED_LEAN_TABLE_PENDING",roots:input.roots,rows,counts:{targets:rows.length,parentEntries:rows.reduce((s,r)=>s+r.predecessors.length,0),nonOverflowEntries:rows.reduce((s,r)=>s+r.nonOverflow.length,0),overflowEntries:rows.reduce((s,r)=>s+r.overflow.length,0),emptyRows:rows.filter(r=>r.predecessors.length===0).length,...counts},recoveredPorts:[...portsCache].map(([target,ports])=>({target:target.split(",").map(Number),ports})),pending:[...pendingMap.values()],blockedOtherOwner:blocked,completeQueue:pos===queue.length,queueEntries:queue.length,consumedQueueEntries:pos,visited:[...seen],constructionExecutions:1,oldFiveInverseCalls:0,oldSixInverseCalls:0,nativeInvocations:0};
};
