return function(input,inverse) {
 const key=w=>w.join(","),known=new Map(input.savedRows.map(r=>[key(r.target),r])),closed=new Set(input.closedWords.map(key)),sharedDone=new Set(input.shared.targets.map(key)),sharedFront=new Set(input.shared.frontier.map(key));
 const queue=input.frontier.map(word=>({word,depth:0})),visited=new Set(),newRows=[],blocked=[],counts={nonOverflowEntries:0,overflowEntries:0,noOverflowCalls:0,overflowTailCalls:0};let pos=0;
 while(pos<queue.length&&newRows.length<input.maxNewTargets){
  const item=queue[pos++],k=key(item.word);if(visited.has(k))continue;visited.add(k);if(closed.has(k))continue;
  let row=known.get(k);if(!row){if(sharedDone.has(k)||sharedFront.has(k)){blocked.push({word:item.word,computedElsewhere:sharedDone.has(k),frontierElsewhere:sharedFront.has(k)});continue;}
   const got=inverse({targets:[{r:4,word:item.word}]});if(got.rows.length!==1||key(got.rows[0].target)!==k)throw Error("Inverse returned wrong target");
   row={...got.rows[0],distanceFromSavedFrontier:item.depth};known.set(k,row);newRows.push(row);for(const f of Object.keys(counts))counts[f]+=got.counts[f];
  }
  for(const word of row.predecessors)if(!visited.has(key(word)))queue.push({word,depth:item.depth+1});
 }
 const pending=[];const pendingSeen=new Set();for(const q of queue.slice(pos)){const k=key(q.word);if(!visited.has(k)&&!closed.has(k)&&!pendingSeen.has(k)){pendingSeen.add(k);pending.push(q);}}
 return{schema:"root370-focused-new-only-prefix-exploration-v1",status:"COMPUTED_LEAN_TABLE_PENDING",root:input.root,rows:newRows,counts:{targets:newRows.length,parentEntries:newRows.reduce((s,r)=>s+r.predecessors.length,0),...counts},blockedShared:blocked,pending,visited:[...visited],completeQueue:pos===queue.length,budget:input.maxNewTargets,queueEntries:queue.length,consumedQueueEntries:pos,batchExecutions:1,newTargetComputations:newRows.length,oldTargetComputations:0,nativeInvocations:0};
};
