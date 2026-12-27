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

