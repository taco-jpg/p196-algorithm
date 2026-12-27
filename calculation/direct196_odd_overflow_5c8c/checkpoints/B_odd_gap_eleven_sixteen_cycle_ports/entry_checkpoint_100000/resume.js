function resumeSixteenthPacked(input,progress,maxStates,maxDepth=128){
 const runtime=(function(){function makeTwelveBitTools(){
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

function makeReachable13Index(B,union){
 const bits=B.unhex(union.bitsHex),pop=new Uint8Array(256);for(let i=1;i<256;i++)pop[i]=pop[i>>1]+(i&1);
 const rank=new Uint32Array(bits.length+1);for(let i=0;i<bits.length;i++)rank[i+1]=rank[i]+pop[bits[i]];
 const ids=new Uint32Array(rank[bits.length]);let n=0;B.each(bits,v=>ids[n++]=v);
 return{bits,ids,rank,index(v){const b=v>>3,k=v&7;if(!((bits[b]>>k)&1))return-1;return rank[b]+pop[bits[b]&((1<<k)-1)];}};
}
function makeRawColumnChoices(){
 const cache=new Map();let queries=0,pairs=0;return{growth:[0,0,0,1,1,0,0,0,1],choices(code,h,y){const key=code+":"+h+":"+y;if(cache.has(key))return cache.get(key);queries++;const low=Math.floor(code%4/2),high=code%2,delay=Math.floor((code%64)/4)-1,out=[];
 for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){pairs++;if(code<64&&x===0)continue;if(Math.floor((x+b)/10)!==high)continue;const emit=h?((x+low)%10+Math.max(0,delay)):((x+low)%10+(x+b)%10);if(emit!==y)continue;const next=64+4*(h?(x+b)%10+1:0)+2*Math.floor((x+low)/10)+b;out.push([x,next]);}cache.set(key,out);return out;},stats(){return{queries,pairs};}};
}
function initialFourteen(base,index,p,q,h){
 const E=makeRawColumnChoices(),growth=E.growth.concat([0,0,p,q,h]),n=14;
 let states=[{codes:growth.map(g=>g?9:0),weight:"1",inputs:[],history:[growth.map(g=>g?9:0)]}],layers=[];
 for(const y of[11,11,0,0,0,0]){const next=new Map();let arcs=0;for(const s of states){const ins=[],cs=[];function visit(j,z){if(j===n){arcs++;const key=cs.join(","),old=next.get(key);if(old)old.weight=(BigInt(old.weight)+BigInt(s.weight)).toString();else next.set(key,{codes:cs.slice(),weight:s.weight,inputs:s.inputs.concat([ins.slice()]),history:s.history.concat([cs.slice()])});return;}for(const[x,c]of E.choices(s.codes[j],growth[j],z)){ins.push(x);cs.push(c);visit(j+1,x);ins.pop();cs.pop();}}visit(0,y);}states=[...next.values()];layers.push({y,states:states.length,arcs,weight:states.reduce((a,s)=>a+BigInt(s.weight),0n).toString()});}
 const ids=new Map(base.seeds.map(([id])=>[base.states[id].join(","),id])),c12=p?40:4,o12=p?68:64,c13=q?40:4,o13=q?68:64,c14=h?40:4,o14=h?68:64,selected=[];
 for(const s of states){const id=ids.get(s.codes.slice(0,9).join(","));if(id===undefined)continue;const v11=16*id+4*(s.codes[9]-64)+s.codes[10]-64,v13=c13*(c12*v11+s.codes[11]-o12)+s.codes[12]-o13,ix=index.index(v13);if(ix<0)continue;selected.push({...s,base13:v13,index13:ix,vertex:c14*ix+s.codes[13]-o14});}
 return{p,q,h,growth,count14:c14,offset14:o14,layers,allInitialStates:states.length,selected,stats:E.stats(),complete:true};
}


function initialFourteenGuarded(base,index,p,q,h,lookup){
 const E=makeRawColumnChoices(),growth=E.growth.concat([0,0,p,q,h]),n=14;
 let states=[{codes:growth.map(g=>g?9:0),weight:"1",prefixCode:1,inputs:[],history:[growth.map(g=>g?9:0)]}],layers=[];
 for(const y of[11,11,0,0,0,0]){const next=new Map(),depth=layers.length;let arcs=0,rejectedGuard=0;for(const s of states){const ins=[],cs=[];function visit(j,z){if(j===n){arcs++;const prefixCode=depth<3?19*s.prefixCode+ins[13]:s.prefixCode;if(depth===2&&lookup(prefixCode)===null){rejectedGuard++;return;}const key=cs.join(",")+(depth<2?":"+prefixCode:""),old=next.get(key);if(old)old.weight=(BigInt(old.weight)+BigInt(s.weight)).toString();else next.set(key,{codes:cs.slice(),weight:s.weight,prefixCode,inputs:s.inputs.concat([ins.slice()]),history:s.history.concat([cs.slice()])});return;}for(const[x,c]of E.choices(s.codes[j],growth[j],z)){ins.push(x);cs.push(c);visit(j+1,x);ins.pop();cs.pop();}}visit(0,y);}states=[...next.values()];layers.push({y,states:states.length,arcs,rejectedGuard,weight:states.reduce((a,s)=>a+BigInt(s.weight),0n).toString()});}
 const ids=new Map(base.seeds.map(([id])=>[base.states[id].join(","),id])),c12=p?40:4,o12=p?68:64,c13=q?40:4,o13=q?68:64,c14=h?40:4,o14=h?68:64,selected=[];
 for(const s of states){const id=ids.get(s.codes.slice(0,9).join(","));if(id===undefined)continue;const v11=16*id+4*(s.codes[9]-64)+s.codes[10]-64,v13=c13*(c12*v11+s.codes[11]-o12)+s.codes[12]-o13,ix=index.index(v13);if(ix<0)continue;selected.push({...s,base13:v13,index13:ix,vertex:c14*ix+s.codes[13]-o14});}
 return{p,q,h,oldestFwdW3Guard:true,growth,count14:c14,offset14:o14,layers,allInitialStates:states.length,selected,stats:E.stats(),complete:true};
}


function applyStoredDelta(B,bits,record){
 const p=expandTwelveDelta(record);let v=0,n=0;for(const[d,k]of p.deltaRuns)for(let i=0;i<k;i++){v+=d;bits[v>>3]^=1<<(v&7);n++;}if(n!==p.changes)throw Error("delta cardinality");
}
function reconstructThirteenFrontier(p,m,progress,readDelta){
 const B=makeTwelveBitTools(),bits=new Uint8Array(progress.evenHex.length/2);let target=m;if(m>progress.lastM){if(!progress.complete)throw Error("unsaved length");target=progress.period.fromM+(m-progress.period.fromM)%2;}
 for(let j=target%2===0?4:5;j<=target;j+=2)applyStoredDelta(B,bits,JSON.parse(readDelta(p,j)));
 return bits;
}
function thirteenReverseExtra(extra){
 const R=Array.from({length:19},()=>Array.from({length:extra.count},()=>[]));
 for(let e=0;e<extra.count;e++)for(let y=0;y<19;y++)extra.table[e][y].forEach((z,choice)=>R[y][z[0]].push({extra:e,choice}));
 return R;
}
function thirteenPrefixTo(base,extra,initial,progress,m,vertex,readDelta){
 const B=makeTwelveBitTools(),R=thirteenReverseExtra(extra),frontiers={};
 frontiers[m%2]=reconstructThirteenFrontier(extra.p,m,progress,readDelta);
 frontiers[(m-1)%2]=reconstructThirteenFrontier(extra.p,m-1,progress,readDelta);
 if(!B.has(frontiers[m%2],vertex))throw Error("target not reached");
 const reversed=[];let current=vertex;
 for(let depth=m;depth>4;depth--){const id=Math.floor(current/extra.count),e=current%extra.count,prior=frontiers[(depth-1)%2];let selected=null;
  outer:for(const arc of base.incoming[id])for(const z of R[arc.input][e]){const v=arc.from*extra.count+z.extra;if(B.has(prior,v)){selected={from:v,to:current,baseEdge:arc.edge,extraChoice:z.choice};break outer;}}
  if(!selected)throw Error("missing predecessor at"+depth);reversed.push(selected);current=selected.from;
  if(depth<=progress.lastM)applyStoredDelta(B,frontiers[depth%2],JSON.parse(readDelta(extra.p,depth)));else frontiers[depth%2]=reconstructThirteenFrontier(extra.p,depth-2,progress,readDelta);
 }
 const seed=initial.selected.find(s=>s.vertex===current);if(!seed)throw Error("missing seed");
 return{m,vertex,seed,zeroSteps:reversed.reverse()};
}


function realizeThirteen(base,extra,skeleton,neutral,T12,T13,acc11,acc12,acc13,terminal){
 const count13=T13.count,count12=T12.count,growth=[0,0,0,1,1,0,0,0,1,0,0,T12.h,T13.h];
 const codes=v=>{const id=Math.floor(v/extra.count),e=v%extra.count,c13=e%count13,e12=Math.floor(e/count13),c12=e12%count12,e11=Math.floor(e12/count12);return base.states[id].concat([64+Math.floor(e11/4),64+e11%4,T12.offset+c12,T13.offset+c13]);};
 const states=skeleton.seed.history.map(a=>a.slice()),inputs=skeleton.seed.inputs.map(a=>a.slice()),outputs=[11,11,0,0,0,0];
 for(const z of skeleton.zeroSteps){const id=Math.floor(z.from/extra.count),e=z.from%extra.count,[to,ins]=base.outgoing[id][z.baseEdge],a=extra.table[e][ins[8]][z.extraChoice];if(to*extra.count+a[0]!==z.to)throw Error("bad zero edge");inputs.push(ins.concat(a.slice(1)));states.push(codes(z.to));outputs.push(0);}
 const e13=acc13.entries.find(e=>e.vertex===skeleton.vertex),p13=e13.paths[skeleton.terminalIndex||0],v12=Math.floor(e13.vertex/count13),c13=e13.vertex%count13,e12=acc12.entries.find(e=>e.vertex===v12),p12=e12.paths[p13.twelvePath],v11=Math.floor(v12/count12),c12=v12%count12,e11=acc11.find(e=>e.vertex===v11),p11=e11.paths[p12.elevenTerminal],p=terminal.paths[p11.terminalPath];
 const a11=neutral[v11%16][p.firstInputs[8]][p11.firstChoice],b11=neutral[a11.extra][p.secondInputs[8]][p11.secondChoice],a12=T12.table[c12][a11.inputs[1]][p12.firstChoice],b12=T12.table[a12.next][b11.inputs[1]][p12.secondChoice],a13=T13.table[c13][a12.input][p13.firstChoice],b13=T13.table[a13.next][b12.input][p13.secondChoice];
 inputs.push(p.firstInputs.concat(a11.inputs,[a12.input,a13.input]),p.secondInputs.concat(b11.inputs,[b12.input,b13.input]));
 states.push(p.middle.concat([64+Math.floor(a11.extra/4),64+a11.extra%4,T12.offset+a12.next,T13.offset+a13.next]),p.next.concat([64+Math.floor(b11.extra/4),64+b11.extra%4,T12.offset+b12.next,T13.offset+b13.next]));outputs.push(11,11);
 const cut=inputs.length-1,cutStates=states[cut],decode=(c,h)=>[h,Math.floor(c%4/2),c%2,Math.floor(c%64/4)-1,c>=64],rows=[],centres=[[b13.input]];let middle=[b13.input];
 for(let j=12;j>=0;j--){const half=inputs.slice(0,cut).map(a=>a[j]);rows.push(half.concat(middle,half.slice().reverse()));const s=decode(cutStates[j],growth[j]),ds=[];let carry=s[1];for(const x of middle){ds.push((x+carry)%10);carry=Math.floor((x+carry)/10);}if(carry!==s[2])throw Error("bad centre");if(s[0])ds.push(Math.max(0,s[3]));middle=ds.map((x,i)=>x+ds[ds.length-1-i]);centres.push(middle);}
 const head=outputs.slice(0,cut);rows.push(head.concat(middle,head.slice().reverse()));
 const oldest=rows[0],digits=new Array(oldest.length).fill(0);for(let i=0;i<Math.floor(oldest.length/2);i++){digits[oldest.length-1-i]=Math.min(9,oldest[i]);digits[i]=oldest[i]-digits[oldest.length-1-i];}digits[Math.floor(oldest.length/2)]=oldest[Math.floor(oldest.length/2)]/2;
 const seed=digits.slice().reverse().join(""),reverse=s=>s.split("").reverse().join(""),numbers=[seed];let n=BigInt(seed);for(let j=0;j<14;j++){n+=BigInt(reverse(n.toString()));numbers.push(n.toString());}
 let checkedColumns=0;for(let j=0;j<rows.length;j++){const ds=Array.from(numbers[j]).reverse().map(Number),qs=ds.map((d,i)=>d+ds[ds.length-1-i]);if(JSON.stringify(qs)!==JSON.stringify(rows[j]))throw Error("ordinary columns "+j);checkedColumns+=qs.length;}
 return{p:T12.h,q:T13.h,m:skeleton.m,growth,cut,states,inputs,outputs,centres,rows,seed,numbers,firstPalindrome:numbers.findIndex(x=>x===reverse(x)),checkedColumns};
}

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

function makePackedSearchRecords(progress,blockRecords=16384){
 const source=progress||{count:0,blocks:[]},hexDigits=Array.from({length:256},(_,i)=>i.toString(16).padStart(2,"0")),views=[],initialCount=source.count;let count=source.count;
 if(!Number.isInteger(count)||count<0||source.blocks.length!==Math.ceil(count/blockRecords))throw Error("packed count");
 for(let b=0;b<source.blocks.length;b++){const h=source.blocks[b],wanted=Math.min(blockRecords,count-b*blockRecords)*32;if(h.length!==wanted||!/^[0-9a-f]*$/.test(h))throw Error("packed block framing");}
 function view(block){if(!views[block]){const bytes=new Uint8Array(blockRecords*16),h=source.blocks[block]||"";for(let p=0;p<h.length;p+=2)bytes[p/2]=parseInt(h.slice(p,p+2),16);views[block]=new DataView(bytes.buffer);}return views[block];}
 function loc(i){if(!Number.isInteger(i)||i<0||i>=count)throw Error("packed index");return[view(Math.floor(i/blockRecords)),(i%blockRecords)*16];}
 const get32=(i,o)=>{const[v,p]=loc(i);return v.getUint32(p+o,true);},get8=(i,o)=>{const[v,p]=loc(i);return v.getUint8(p+o);};
 function append(vertex,parent,choices,root){const i=count;if(!Number.isInteger(vertex)||vertex<0||vertex>=4294967295||!Number.isInteger(parent)||parent<-1||parent>=i||!Number.isInteger(root)||root<0||root>255)throw Error("packed record bound");
  if(choices.length!==5||choices.some((x,j)=>!Number.isInteger(x)||x<0||x>(j<2?65535:255)))throw Error("packed choice bound");
  const v=view(Math.floor(i/blockRecords)),p=(i%blockRecords)*16;v.setUint32(p,vertex,true);v.setUint32(p+4,parent<0?4294967295:parent,true);v.setUint16(p+8,choices[0],true);v.setUint16(p+10,choices[1],true);v.setUint8(p+12,choices[2]);v.setUint8(p+13,choices[3]);v.setUint8(p+14,choices[4]);v.setUint8(p+15,root);count++;return i;
 }
 function choices(i){const[v,p]=loc(i);return[v.getUint16(p+8,true),v.getUint16(p+10,true),v.getUint8(p+12),v.getUint8(p+13),v.getUint8(p+14)];}
 function exportBlocks(){const out=source.blocks.slice(),first=Math.floor(initialCount/blockRecords);for(let b=first;b<Math.ceil(count/blockRecords);b++){const v=view(b),n=Math.min(blockRecords,count-b*blockRecords)*16,parts=[];let part="";for(let p=0;p<n;p++){part+=hexDigits[v.getUint8(p)];if(part.length===8192){parts.push(part);part="";}}if(part)parts.push(part);out[b]=parts.join("");}return{count,blocks:out};}
 return{get count(){return count;},vertex:i=>get32(i,0),parent:i=>{const p=get32(i,4);return p===4294967295?-1:p;},root:i=>get8(i,15),choices,append,exportBlocks};
}

function searchSixteenthEntryPacked(base,extra,index13,T14,index14,T15,T16,good15even,good15odd,roots,known,progress,maxDepth,maxStates){
 const B=makeTwelveBitTools(),good0=B.unhex(good15even),good1=B.unhex(good15odd),R13=thirteenReverseExtra(extra),R14=reverseSingleRow(T14),R15=reverseSingleRow(T15),R16=reverseSingleRow(T16),target=new Map(known.map(x=>[x.vertex,x]));
 const P=progress||{rootVertices:roots.map(r=>r.vertex),schema:"sixteenth-entry-cycle-ports-v2",records:{count:0,blocks:[]},position:0,depth:0,layerEnd:0,counts:[],hits:[]};
 if(P.schema!=="sixteenth-entry-cycle-ports-v2")throw Error("packed search schema");
 if(JSON.stringify(P.rootVertices)!==JSON.stringify(roots.map(r=>r.vertex)))throw Error("packed root identity");
 const records=makePackedSearchRecords(P.records),ambient=index14.ids.length*T15.count*T16.count,visited=new Uint8Array(Math.ceil(ambient/8));
 for(let i=0;i<records.count;i++){const v=records.vertex(i);if(v>=ambient||!B.add(visited,v))throw Error("invalid saved vertex");}
 function finish(status){P.status=status;P.records=records.exportBlocks();return P;}
 function capture(index){const vertex=records.vertex(index),entry=target.get(vertex);if(!entry||P.hits.some(h=>h.known.vertex===vertex))return false;const path=[];let at=index;while(records.parent(at)>=0){const next=records.parent(at),c=records.choices(at);path.push({from:records.vertex(at),to:records.vertex(next),baseEdge:c[0],extraChoice:c[1],fourteenChoice:c[2],fifteenChoice:c[3],sixteenChoice:c[4]});at=next;}
  const rootIndex=records.root(index),root=roots[rootIndex];if(!root||root.vertex!==records.vertex(at))throw Error("root binding");
  P.hits.push({known:entry,rootIndex,bridge:path,cycleMacroExitColumns:(root.prelude?root.prelude.length:0)+(root.rotation===0?0:32-root.rotation)+12});return true;
 }
 if(!records.count){roots.forEach((r,i)=>{if(r.vertex>=ambient)throw Error("root range");if(B.add(visited,r.vertex))records.append(r.vertex,-1,[0,0,0,0,0],i);});P.layerEnd=records.count;P.counts.push({depth:0,states:records.count});}
 for(let i=0;i<records.count;i++)if(target.has(records.vertex(i))&&capture(i))return finish("FOUND");
 if(P.hits.length)return finish("FOUND");
 if(records.count>=maxStates&&P.position<records.count)return finish("CAP");
 while(P.position<records.count&&P.depth<maxDepth){
  while(P.position<P.layerEnd){
   const currentIndex=P.position,current=records.vertex(currentIndex),v15=Math.floor(current/4),c16=current%4,v14=index14.ids[Math.floor(v15/T15.count)],c15=v15%T15.count,c14=v14%T14.count,v13=index13.ids[Math.floor(v14/T14.count)],id9=Math.floor(v13/extra.count),e13=v13%extra.count;
   for(const a of base.incoming[id9])for(const r of R13[a.input][e13]){const ix13=index13.index(a.from*extra.count+r.extra);if(ix13<0)continue;const z=extra.table[r.extra][a.input][r.choice];
    for(const t of R14[z[4]][c14]){const ix14=index14.index(ix13*T14.count+t.before);if(ix14<0)continue;const q14=T14.table[t.before][z[4]][t.choice].input;
     for(const u of R15[q14][c15]){const prior15=ix14*T15.count+u.before;if(!B.has(good0,prior15)&&!B.has(good1,prior15))continue;const q15=T15.table[u.before][q14][u.choice].input;
      for(const s of R16[q15][c16]){const prior=4*prior15+s.before;if(B.has(visited,prior))continue;if(prior>=ambient)throw Error("edge range");
       const index=records.append(prior,currentIndex,[a.edge,r.choice,t.choice,u.choice,s.choice],records.root(currentIndex));B.add(visited,prior);
       if(capture(index))return finish("FOUND");
       if(records.count>=maxStates)return finish("CAP");
      }
     }
    }
   }
   P.position++;
  }
  P.depth++;P.counts.push({depth:P.depth,states:records.count});P.layerEnd=records.count;
 }
 return finish(P.position===records.count?"CLOSED_NO_PATH":"DEPTH_BOUND");
}

return {bits:makeTwelveBitTools,index:makeReachable13Index,search:searchSixteenthEntryPacked};})();
 const B=runtime.bits(),i13=runtime.index(B,{bitsHex:input.reachable13}),i14=runtime.index(B,{bitsHex:input.reachable14});
 if(i13.ids.length!==417740||i14.ids.length!==1809022)throw Error('saved index size');
 const roots=(function expandSixteenthCycleRoots(pump,exploration,packet){
 const row=exploration.results.find(r=>r.growth===0);
 return packet.ports.map(port=>{
  const origin=port.originalRoot,loop=row.cycles.find(x=>x.from===origin.cycleStartCode).paths.find(x=>x.code===origin.cycleStartCode),suffix=row.terminals.find(x=>x.from===origin.cycleStartCode).paths[0];
  const prelude=port.route.map(index=>{const e=packet.edges[index],a=pump.cycle[e.phase];
   return{from:4*a.from+e.state16-64,to:4*a.to+e.nextState16-64,baseEdge:a.baseEdge,extraChoice:a.extraChoice,fourteenChoice:a.fourteenChoice,fifteenChoice:a.fifteenChoice,sixteenChoice:e.rowChoice,inputs:a.inputs.concat([e.input]),before:a.before.concat([e.state16]),after:a.after.concat([e.nextState16])};
  });
  return{vertex:port.vertex,vertex15:port.vertex15,state16:port.state16,phase:port.phase,cycleStartCode:origin.cycleStartCode,rotation:origin.rotation,prelude,loop,suffix,originalRootIndex:port.originalRootIndex,exitColumns:port.exitColumns};
 });
})(input.pump,input.exploration,input.ports);
 if(roots.length!==128||input.known.length!==80)throw Error('frozen roots and known authority');
 return runtime.search(input.base9,input.extra01,i13,input.row1,i14,input.row0,input.row0,input.reachable15,input.reachable15,roots,input.known,progress,maxDepth,maxStates);
}
