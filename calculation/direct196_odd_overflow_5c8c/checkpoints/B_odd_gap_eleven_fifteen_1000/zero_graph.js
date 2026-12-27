function reverseSingleRow(T){
 const R=Array.from({length:19},()=>Array.from({length:T.count},()=>[]));
 for(let c=0;c<T.count;c++)for(let y=0;y<19;y++)T.table[c][y].forEach((z,choice)=>R[y][z.next].push({before:c,choice}));
 return R;
}
async function coaccessFifteen(base,extra,index13,T14,index14,T15,acceptance,onProgress){
 const B=makeTwelveBitTools(),R13=thirteenReverseExtra(extra),R14=reverseSingleRow(T14),R15=reverseSingleRow(T15);
 const N=index14.ids.length*T15.count,bits=new Uint8Array(Math.ceil(N/8)),chunks=[],size=65536;
 let end=0,arcs=0,processed=0,lastTime=Date.now(),peakQueue=0;
 const put=v=>{if(end%size===0)chunks[Math.floor(end/size)]=new Uint32Array(size);chunks[Math.floor(end/size)][end%size]=v;end++;};
 for(const a of acceptance.entries)if(B.add(bits,a.vertex))put(a.vertex);
 for(let pos=0;pos<end;pos++){
  const v=chunks[Math.floor(pos/size)][pos%size],old14=index14.ids[Math.floor(v/T15.count)],c15=v%T15.count,c14=old14%T14.count,old13=index13.ids[Math.floor(old14/T14.count)],id9=Math.floor(old13/extra.count),e13=old13%extra.count;
  for(const a of base.incoming[id9])for(const r of R13[a.input][e13]){
   const ix13=index13.index(a.from*extra.count+r.extra);if(ix13<0)continue;const z=extra.table[r.extra][a.input][r.choice];
   for(const t of R14[z[4]][c14]){const ix14=index14.index(ix13*T14.count+t.before);if(ix14<0)continue;const q14=T14.table[t.before][z[4]][t.choice].input;
    for(const u of R15[q14][c15]){arcs++;const before=ix14*T15.count+u.before;if(B.add(bits,before))put(before);}
   }
  }
  processed++;peakQueue=Math.max(peakQueue,end-processed);
  if(pos%size===size-1)chunks[Math.floor(pos/size)]=null;
  if(processed%262144===0&&Date.now()-lastTime>20000){if(onProgress)await onProgress({p:extra.p,h:T14.h,k:T15.h,processed,discovered:end,arcs,queued:end-processed});lastTime=Date.now();}
 }
 return{p:extra.p,q:extra.q,h:T14.h,k:T15.h,ambient:N,vertices:end,arcs,processed,peakQueue,complete:processed===end,bitsHex:B.hex(bits)};
}
function advanceFifteenArrays(base,extra,index13,T14,index14,T15,good,frontier){
 const B=makeTwelveBitTools(),next=new Uint8Array(frontier.length);let arcs=0,visited=0,n=0;
 B.each(frontier,v=>{
  visited++;const old14=index14.ids[Math.floor(v/T15.count)],c15=v%T15.count,c14=old14%T14.count,old13=index13.ids[Math.floor(old14/T14.count)],id9=Math.floor(old13/extra.count),e13=old13%extra.count;
  for(const[to,ins]of base.outgoing[id9])for(const z of extra.table[e13][ins[8]]){
   const ix13=index13.index(to*extra.count+z[0]);if(ix13<0)continue;
   for(const t of T14.table[c14][z[4]]){const ix14=index14.index(ix13*T14.count+t.next);if(ix14<0)continue;
    for(const u of T15.table[c15][t.input]){const w=ix14*T15.count+u.next;if(!B.has(good,w))continue;arcs++;if(B.add(next,w))n++;}
   }
  }
 });
 return{frontierVertices:visited,states:n,arcs,bits:next};
}
