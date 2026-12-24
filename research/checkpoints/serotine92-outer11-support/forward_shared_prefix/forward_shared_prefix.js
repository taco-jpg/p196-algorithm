"use strict";
const fs = require("node:fs");
const inputPath = process.argv[2];
if (!inputPath) throw new Error("Supply the preserved third_column_computation.json path.");
const saved = JSON.parse(fs.readFileSync(inputPath, "utf8"));

function forwardSharedPrefix(saved) {
  const remaining=[0,2,3,9,11];
  const low=s=>Math.floor(s/2), high=s=>s%2;
  const first=p=>p%4, second=p=>Math.floor(p/4);
  const out=(x,p,q)=>(x+low(p))%10+(x+high(q))%10;
  let edgeEvaluations=0;
  const cache=new Map();
  function edge(x,p,q) {
    const key=[x,p,q].join(",");
    if(cache.has(key))return cache.get(key);
    edgeEvaluations++;
    const fp=first(p),fq=first(q),sp=second(p),sq=second(q);
    const y=out(x,fp,fq),z=out(y,sp,sq);
    const ok=Math.floor((x+low(fp))/10)===low(fq)
      &&Math.floor((x+high(fq))/10)===high(fp)
      &&Math.floor((y+low(sp))/10)===low(sq)
      &&Math.floor((y+high(sq))/10)===high(sp)
      &&z<=9;
    cache.set(key,ok);return ok;
  }
  const pathCache=new Map();
  function paths(labels) {
    const key=labels.join(",");
    if(pathCache.has(key))return pathCache.get(key);
    let current=[[0]];
    for(const label of labels) {
      const next=[];
      for(const path of current)for(let state=0;state<16;state++) {
        if(edge(label,path[path.length-1],state))next.push([...path,state]);
      }
      current=next;
    }
    pathCache.set(key,current);return current;
  }
  const rows=[];
  saved.traces.forEach((trace,index)=>{
    if(!trace.passesIncomingBound||!remaining.includes(trace.z))return;
    for(let qHigh3=0;qHigh3<=1;qHigh3++) {
      const qHigh2=Math.floor((trace.w+qHigh3)/10);
      const qHigh1=Math.floor((trace.z+qHigh2)/10);
      const s0=2;
      const s1=(trace.z+1)%10+(11+qHigh1)%10;
      const s2=(trace.w+Math.floor((trace.z+1)/10))%10+(trace.z+qHigh2)%10;
      const sharedPaths=paths([s0,s1,s2]);
      rows.push({traceIndex:index,z:trace.z,w:trace.w,qHigh3,qHigh2,qHigh1,
        sPrefix:[s0,s1,s2],sharedPaths,passesSharedPath:sharedPaths.length>0});
    }
  });
  const uniq=xs=>[...new Set(xs)].sort((a,b)=>a-b);
  const summary=remaining.map(z=>{
    const group=rows.filter(r=>r.z===z);
    return {z,inputTraceCount:uniq(group.map(r=>r.traceIndex)).length,
      beforeThird:uniq(group.map(r=>r.w)),
      afterThird:uniq(group.filter(r=>r.passesSharedPath).map(r=>r.w)),
      eliminatedThird:uniq(group.filter(r=>!group.some(s=>s.w===r.w&&s.passesSharedPath)).map(r=>r.w)),
      survivingTraceCount:uniq(group.filter(r=>r.passesSharedPath).map(r=>r.traceIndex)).length,
      beforeCarryExtensions:group.length,afterCarryExtensions:group.filter(r=>r.passesSharedPath).length};
  });
  return {
    inputCommit:"99de3694fe0bf3956d8144bc0dcd60e17ba641b6",
    inputBlob:"b23c13dd804c6b9f75c2438f3adc5dc7e515242d",
    acceptedEdgeSourceCommit:"c8cf42b01cf6f21ff19028106d30c2d104460b4f",
    acceptedEdgeSourceBlob:"b790817033e49fc44fb7792bc4dd4ca79a786bcd",
    originalTraceCount:saved.traces.length,
    originalTraceEnumerationRepeated:false,
    nativeProcessCount:0,
    scope:"Existing third-column traces filtered by a three-edge prefix path from state0 and the same Q high-carry recurrence; no complete-word realization.",
    edgeEvaluations,distinctSuccessorPrefixes:pathCache.size,summary,rows
  };
}

process.stdout.write(JSON.stringify(forwardSharedPrefix(saved), null, 2) + "\n");
