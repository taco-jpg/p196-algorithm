function makeTwelveBitTools(){
 const ht=Array.from({length:256},(_,i)=>i.toString(16).padStart(2,"0"));
 function hex(bytes){const chunks=[];let part="";for(let i=0;i<bytes.length;i++){part+=ht[bytes[i]];if(part.length===8192){chunks.push(part);part="";}}if(part)chunks.push(part);return chunks.join("");}
 function unhex(s){const b=new Uint8Array(s.length/2);for(let i=0;i<b.length;i++)b[i]=parseInt(s.slice(i*2,i*2+2),16);return b;}
 function has(b,v){return(b[v>>3]>>(v&7))&1;}
 function add(b,v){const k=v>>3,m=1<<(v&7),old=b[k];b[k]=old|m;return(old&m)===0;}
 function each(b,fn){for(let k=0;k<b.length;k++){let n=b[k];while(n){const low=n&-n,bit=31-Math.clz32(low);fn((k<<3)+bit);n^=low;}}}
 function count(b){let n=0;each(b,()=>n++);return n;}
 return{hex,unhex,has,add,each,count};
}
function twelveReverseTables(neutral,last){
 const a=Array.from({length:19},()=>Array.from({length:16},()=>[]));
 for(let old=0;old<16;old++)for(let y=0;y<19;y++)neutral[old][y].forEach((z,choice)=>a[y][z.extra].push({old,choice,inputs:z.inputs}));
 const b=Array.from({length:19},()=>Array.from({length:last.count},()=>[]));
 for(let old=0;old<last.count;old++)for(let y=0;y<19;y++)last.table[old][y].forEach((z,choice)=>b[y][z.next].push({old,choice,input:z.input}));
 return{neutral:a,last:b};
}
function coaccessTwelve(base,neutral,last,acceptance,good11String){
 const B=makeTwelveBitTools(),N=base.states.length*16*last.count,bits=new Uint8Array(Math.ceil(N/8)),queue=new Uint32Array(N),R=twelveReverseTables(neutral,last);
 let end=0,arcs=0,processed=0;
 for(const a of acceptance.entries)if(B.add(bits,a.vertex))queue[end++]=a.vertex;
 for(let pos=0;pos<end;pos++){const v=queue[pos],q=Math.floor(v/last.count),c=v%last.count,id=Math.floor(q/16),extra=q%16;
  for(const e of base.incoming[id])for(const a of R.neutral[e.input][extra]){const previous11=16*e.from+a.old;if(good11String[previous11]!=="1")continue;for(const z of R.last[a.inputs[1]][c]){arcs++;const previous=previous11*last.count+z.old;if(B.add(bits,previous))queue[end++]=previous;}}
  processed++;
 }
 return{h:last.h,ambient:N,vertices:end,arcs,processed,complete:processed===end,bitsHex:B.hex(bits)};
}
function advanceTwelveBits(base,neutral,last,goodHex,frontierHex){
 const B=makeTwelveBitTools(),good=B.unhex(goodHex),frontier=B.unhex(frontierHex),next=new Uint8Array(frontier.length);
 let arcs=0,visited=0,n=0;
 B.each(frontier,v=>{visited++;const q=Math.floor(v/last.count),s=v%last.count,id=Math.floor(q/16),extra=q%16;
  for(const[to,ins]of base.outgoing[id])for(const a of neutral[extra][ins[8]])for(const z of last.table[s][a.inputs[1]]){const target=(16*to+a.extra)*last.count+z.next;if(!B.has(good,target))continue;arcs++;if(B.add(next,target))n++;}
 });
 return{frontierVertices:visited,states:n,arcs,bitsHex:B.hex(next)};
}



function encodeTwelveDelta(B,oldHex,newHex,m,h) {
 const old=B.unhex(oldHex),now=B.unhex(newHex),runs=[];let prev=0,last=-1,n=0,changes=0,added=0,removed=0;
 for(let i=0;i<now.length;i++){let x=old[i]^now[i];while(x){const bit=31-Math.clz32(x&-x),v=8*i+bit,d=v-prev;prev=v;changes++;if((now[i]>>bit)&1)added++;else removed++;if(d===last)n++;else{if(n)runs.push([last,n]);last=d;n=1;}x&=x-1;}}
 if(n)runs.push([last,n]);
 return{h,m,baseM:m-2,ambientBytes:now.length,changes,added,removed,deltaRuns:runs};
}
function replayTwelveDelta(B,oldHex,p){
 const b=B.unhex(oldHex);let v=0,n=0;for(const[d,count]of p.deltaRuns)for(let i=0;i<count;i++){v+=d;b[v>>3]^=1<<(v&7);n++;}
 if(n!==p.changes||b.length!==p.ambientBytes)throw Error("delta size");return B.hex(b);
}


function compactTwelveDelta(p) {
 const bytes=[];const push=n=>{do{const v=n%128;n=Math.floor(n/128);bytes.push(v+(n?128:0));}while(n);};
 for(const[d,k]of p.deltaRuns){push(d);push(k);}
 let data="";for(const b of bytes)data+=b.toString(16).padStart(2,"0");
 const{deltaRuns,...rest}=p;
 return{...rest,encoding:"unsigned-varint-rle-differences-hex",data};
}
function expandTwelveDelta(p) {
 const bytes=[];for(let i=0;i<p.data.length;i+=2)bytes.push(parseInt(p.data.slice(i,i+2),16));
 const values=[];let n=0,m=1;for(const b of bytes){n+=(b%128)*m;if(b<128){values.push(n);n=0;m=1;}else m*=128;}if(m!==1||values.length%2)throw Error("varint framing");
 const deltaRuns=[];for(let i=0;i<values.length;i+=2)deltaRuns.push([values[i],values[i+1]]);
 const{encoding,data,...rest}=p;return{...rest,deltaRuns};
}

function coaccessThirteen(base,extra,lastCount,acceptance,good12Hex) {
 const B=makeTwelveBitTools(),N=base.states.length*extra.count,good12=B.unhex(good12Hex),bits=new Uint8Array(Math.ceil(N/8)),R=Array.from({length:19},()=>Array.from({length:extra.count},()=>[]));
 for(let old=0;old<extra.count;old++)for(let y=0;y<19;y++)extra.table[old][y].forEach((z,index)=>R[y][z[0]].push([old,index]));
 const chunks=[],chunkSize=65536;let end=0,arcs=0,processed=0;
 const put=v=>{if((end%chunkSize)===0)chunks.push(new Uint32Array(chunkSize));chunks[Math.floor(end/chunkSize)][end%chunkSize]=v;end++;};
 for(const a of acceptance.entries)if(B.add(bits,a.vertex))put(a.vertex);
 for(let pos=0;pos<end;pos++){const v=chunks[Math.floor(pos/chunkSize)][pos%chunkSize],id=Math.floor(v/extra.count),e=v%extra.count;
  for(const incoming of base.incoming[id])for(const[old]of R[incoming.input][e]){const before=incoming.from*extra.count+old;if(!B.has(good12,Math.floor(before/lastCount)))continue;arcs++;if(B.add(bits,before))put(before);}
  processed++;
 }
 return{p:extra.p,q:extra.q,ambient:N,vertices:end,arcs,processed,complete:processed===end,bitsHex:B.hex(bits)};
}
function advanceThirteenBits(base,extra,goodHex,frontierHex){
 const B=makeTwelveBitTools(),good=B.unhex(goodHex),frontier=B.unhex(frontierHex),next=new Uint8Array(frontier.length);let arcs=0,visited=0,n=0;
 B.each(frontier,v=>{visited++;const id=Math.floor(v/extra.count),e=v%extra.count;for(const[to,ins]of base.outgoing[id])for(const z of extra.table[e][ins[8]]){const w=to*extra.count+z[0];if(!B.has(good,w))continue;arcs++;if(B.add(next,w))n++;}});
 return{frontierVertices:visited,states:n,arcs,bitsHex:B.hex(next)};
}

function batchThirteenLengths(base,extra,coaccess,terminal,progress,limit) {
 const B=makeTwelveBitTools(),deltas=[];
 for(let m=progress.lastM+1;m<=limit&&!progress.complete;m++){
  const before=(m-1)%2===0?progress.evenHex:progress.oddHex,prior=m%2===0?progress.evenHex:progress.oddHex;
  const step=advanceThirteenBits(base,extra,coaccess.bitsHex,before),D=encodeTwelveDelta(B,prior,step.bitsHex,m,extra.p),compact=compactTwelveDelta(D),str=JSON.stringify(compact)+"\n";
  if(replayTwelveDelta(B,prior,expandTwelveDelta(compact))!==step.bitsHex)throw Error("delta replay m"+m);
  const bits=B.unhex(step.bitsHex),hits=terminal.entries.filter(a=>B.has(bits,a.vertex)),previous=progress.counts[progress.counts.length-1];
  const row={m,states:step.states,arcs:step.arcs,accepting:hits.length,terminalPaths:hits.reduce((n,a)=>n+a.paths.length,0),deltaChanges:D.changes,deltaAdded:D.added,deltaRemoved:D.removed,deltaBytes:str.length,equalTwoBack:m>=6&&prior===step.bitsHex};
  progress.counts.push(row);deltas.push([m,str]);progress.lastM=m;if(m%2===0)progress.evenHex=step.bitsHex;else progress.oddHex=step.bitsHex;
  if(row.equalTwoBack&&previous.equalTwoBack){progress.period={fromM:m-3,period:2,detectedAtM:m};progress.complete=true;}
 }
 return{progress,deltas};
}

function advanceThirteenArrays(base,extra,good,frontier) {
 const B=makeTwelveBitTools(),next=new Uint8Array(frontier.length);let arcs=0,visited=0,n=0;
 B.each(frontier,v=>{visited++;const id=Math.floor(v/extra.count),e=v%extra.count;for(const[to,ins]of base.outgoing[id])for(const z of extra.table[e][ins[8]]){const w=to*extra.count+z[0];if(!B.has(good,w))continue;arcs++;if(B.add(next,w))n++;}});
 return{frontierVertices:visited,states:n,arcs,bits:next};
}
function encodeArrayDelta(old,now,m,h) {
 const runs=[];let prev=0,last=-1,n=0,changes=0,added=0,removed=0;
 for(let i=0;i<now.length;i++){let x=old[i]^now[i];while(x){const bit=31-Math.clz32(x&-x),v=8*i+bit,d=v-prev;prev=v;changes++;if((now[i]>>bit)&1)added++;else removed++;if(d===last)n++;else{if(n)runs.push([last,n]);last=d;n=1;}x&=x-1;}}
 if(n)runs.push([last,n]);return{h,m,baseM:m-2,ambientBytes:now.length,changes,added,removed,deltaRuns:runs};
}
function fastThirteenLengths(base,extra,coaccess,terminal,progress,limit) {
 const B=makeTwelveBitTools(),good=B.unhex(coaccess.bitsHex),deltas=[];let even=B.unhex(progress.evenHex),odd=B.unhex(progress.oddHex);
 for(let m=progress.lastM+1;m<=limit&&!progress.complete;m++){
  const before=(m-1)%2===0?even:odd,prior=m%2===0?even:odd,step=advanceThirteenArrays(base,extra,good,before),D=encodeArrayDelta(prior,step.bits,m,extra.p),compact=compactTwelveDelta(D),str=JSON.stringify(compact)+"\n";
  const hits=terminal.entries.filter(a=>B.has(step.bits,a.vertex)),previous=progress.counts[progress.counts.length-1],row={m,states:step.states,arcs:step.arcs,accepting:hits.length,terminalPaths:hits.reduce((n,a)=>n+a.paths.length,0),deltaChanges:D.changes,deltaAdded:D.added,deltaRemoved:D.removed,deltaBytes:str.length,equalTwoBack:m>=6&&D.changes===0};
  progress.counts.push(row);deltas.push([m,str]);progress.lastM=m;if(m%2===0)even=step.bits;else odd=step.bits;
  if(row.equalTwoBack&&previous.equalTwoBack){progress.period={fromM:m-3,period:2,detectedAtM:m};progress.complete=true;}
 }
 progress.evenHex=B.hex(even);progress.oddHex=B.hex(odd);return{progress,deltas};
}
