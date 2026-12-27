function coaccessFourteen(base,extra,index,T,acceptance){
 const B=makeTwelveBitTools(),R=thirteenReverseExtra(extra),R14=Array.from({length:19},()=>Array.from({length:T.count},()=>[]));
 for(let c=0;c<T.count;c++)for(let y=0;y<19;y++)T.table[c][y].forEach((z,choice)=>R14[y][z.next].push({before:c,choice}));
 const N=index.ids.length*T.count,bits=new Uint8Array(Math.ceil(N/8)),chunks=[],chunkSize=65536;let end=0,arcs=0,processed=0;
 const put=v=>{if(end%chunkSize===0)chunks.push(new Uint32Array(chunkSize));chunks[Math.floor(end/chunkSize)][end%chunkSize]=v;end++;};
 for(const e of acceptance.entries)if(B.add(bits,e.vertex))put(e.vertex);
 for(let pos=0;pos<end;pos++){const v=chunks[Math.floor(pos/chunkSize)][pos%chunkSize],ix=Math.floor(v/T.count),c=v%T.count,old=index.ids[ix],id9=Math.floor(old/extra.count),e13=old%extra.count;
 for(const a of base.incoming[id9])for(const r of R[a.input][e13]){const oldBefore=a.from*extra.count+r.extra,beforeIndex=index.index(oldBefore);if(beforeIndex<0)continue;const z=extra.table[r.extra][a.input][r.choice];for(const t of R14[z[4]][c]){arcs++;const before=beforeIndex*T.count+t.before;if(B.add(bits,before))put(before);}}processed++;}
 return{p:extra.p,q:extra.q,h:T.h,ambient:N,vertices:end,arcs,processed,complete:processed===end,bitsHex:B.hex(bits)};
}
function advanceFourteenArrays(base,extra,index,T,good,frontier){
 const B=makeTwelveBitTools(),next=new Uint8Array(frontier.length);let arcs=0,visited=0,n=0;
 B.each(frontier,v=>{visited++;const ix=Math.floor(v/T.count),c=v%T.count,old=index.ids[ix],id9=Math.floor(old/extra.count),e13=old%extra.count;
 for(const[to,ins]of base.outgoing[id9])for(const z of extra.table[e13][ins[8]]){const toIndex=index.index(to*extra.count+z[0]);if(toIndex<0)continue;for(const t of T.table[c][z[4]]){const w=toIndex*T.count+t.next;if(!B.has(good,w))continue;arcs++;if(B.add(next,w))n++;}}});
 return{frontierVertices:visited,states:n,arcs,bits:next};
}


function fastFourteenLengths(base,extra,index,T,coaccess,terminal,progress,limit){
 const B=makeTwelveBitTools(),good=B.unhex(coaccess.bitsHex),deltas=[];let even=B.unhex(progress.evenHex),odd=B.unhex(progress.oddHex);
 for(let m=progress.lastM+1;m<=limit&&!progress.complete;m++){const before=(m-1)%2===0?even:odd,prior=m%2===0?even:odd,step=advanceFourteenArrays(base,extra,index,T,good,before),D=encodeArrayDelta(prior,step.bits,m,2*extra.p+T.h),str=JSON.stringify(compactTwelveDelta(D))+"\n",hits=terminal.entries.filter(a=>B.has(step.bits,a.vertex)),previous=progress.counts[progress.counts.length-1];
 const row={m,states:step.states,arcs:step.arcs,accepting:hits.length,terminalPaths:hits.reduce((n,a)=>n+a.paths.length,0),deltaChanges:D.changes,deltaAdded:D.added,deltaRemoved:D.removed,deltaBytes:str.length,equalTwoBack:m>=6&&D.changes===0};
 progress.counts.push(row);deltas.push([m,str]);progress.lastM=m;if(m%2===0)even=step.bits;else odd=step.bits;if(row.equalTwoBack&&previous.equalTwoBack){progress.period={fromM:m-3,period:2,detectedAtM:m};progress.complete=true;}}
 progress.evenHex=B.hex(even);progress.oddHex=B.hex(odd);return{progress,deltas};
}


function exactOlderPeriods(p,h,progress,readDelta,maxPeriod){
 const odd=progress.lastM,even=odd-1,results=[];
 function periods(m){const toggled=new Set(),found=[];for(let period=2;period<=maxPeriod&&m-period>=4;period+=2){const d=expandTwelveDelta(JSON.parse(readDelta(m-period+2)));let v=0;for(const[step,n]of d.deltaRuns)for(let k=0;k<n;k++){v+=step;if(toggled.has(v))toggled.delete(v);else toggled.add(v);}if(toggled.size===0)found.push(period);}return found;}
 const a=periods(odd),b=periods(even);for(const period of a)if(b.includes(period))results.push({fromM:even-period,period,detectedAtM:odd,equality:"both_exact_parity_sets"});return{lastM:progress.lastM,first:a,second:b,results};
}

