function earliestCycleEntry(progress,cycleWalk,readDelta){
 const B=makeTwelveBitTools(),frontiers=[B.unhex(progress.evenHex),B.unhex(progress.oddHex)],c=cycleWalk.walk,repeat=c.firstRepeat,candidates=c.vertices.slice(repeat.first,repeat.second).map((v,j)=>({...v,walkIndex:repeat.first+j})),hits=[];let best=null;
 for(let m=progress.lastM;m>=5;m--){
  for(const v of candidates)if(v.parity===m%2&&B.has(frontiers[m%2],v.vertex)){
   const record={m,vertex:v.vertex,walkIndex:v.walkIndex,tailLength:v.walkIndex,baseM:m+v.walkIndex,cycleLength:repeat.length};hits.push(record);
   if(!best||record.baseM<best.baseM||record.baseM===best.baseM&&record.m<best.m)best={...record,even:frontiers[0].slice(),odd:frontiers[1].slice()};
  }
  const d=JSON.parse(readDelta(m));applyCompactDeltaStreaming(frontiers[m%2],{...d,added:d.removed,removed:d.added});
 }
 if(!best)throw Error("no cycle vertex reached in saved frontiers");
 const {even,odd,...metadata}=best;
 return{best:{...metadata,evenHex:B.hex(even),oddHex:B.hex(odd)},hits};
}
