function filterSaved17109(data) {
  const hits=[];
  for(let i=0;i<data.values.length;i++) {
    const s=data.values[i];
    const prefix=Array.from({length:Math.min(6,s.length)},(_,j)=>Number(s[j])+Number(s[s.length-1-j]));
    if(prefix.slice(0,4).join(",")!=="1,7,10,9")continue;
    const next=data.values.slice(i,i+8), q=next[3];
    hits.push({time:data.anchor.time+i,index:i,width:s.length,prefix,
      availableClocks:next.slice(0,-1).map((x,j)=>next[j+1].length-x.length),
      qPrefix:q?Array.from({length:Math.min(6,q.length)},(_,j)=>Number(q[j])+Number(q[q.length-1-j])):null,
      palindromeAtSeven:next.length>=8?next[7]===next[7].split("").reverse().join(""):null,value:s});
  }
  return {sourceStringCount:data.values.length,sourceStart:data.anchor.time,sourceEnd:data.last_time,
    newOrbitSteps:0,originalRowsRecomputed:0,targetPrefix:[1,7,10,9],hits};
}
