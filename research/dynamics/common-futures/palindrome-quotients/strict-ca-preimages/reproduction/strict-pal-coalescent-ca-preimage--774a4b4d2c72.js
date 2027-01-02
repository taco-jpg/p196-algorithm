// Exact pal trailing-zero CA admissibility preimage. Resource cap fixed.
const CAP=30000,MAXITER=24,A=10;
function local(a,b,c,d){
 let s=b+c,sp=a+b,sn=c+d;
 if(s===9||sp===9||sn===9)return -1;
 let k=+(s>=10),kp=+(sp>=10),kn=+(sn>=10);
 let U=2*(s-10*k)+kp+kn;
 if(U===9||U<0||U>18)return -1;
 return U-(U>=10?9:0);
}
function initial(){// all words length>=2 with first and last 8
 let tr=[[4,4,4,4,4,4,4,4,1,4],Array(10).fill(2),Array(10).fill(2),Array(10).fill(2),Array(10).fill(4)];
 tr[1][8]=3;tr[2][8]=3;tr[3][8]=3;
 return {tr,ac:[false,false,false,true,false]};
}
function preimage(T){
 let tr=[],ac=[],keys=[],map=new Map(),q=[];
 // key -1 initial, -2 absorbing sink; else memory*|T|+target; first digit withheld but naturally mem=8.
 let add=k=>{if(map.has(k))return map.get(k);if(keys.length>=CAP)throw Error("CAP");let i=keys.length;map.set(k,i);keys.push(k);return i;};
 add(-1);add(-2);let N=T.tr.length;
 const split=m=>[Math.floor(m/100),Math.floor(m/10)%10,m%10];
 let step=(key,d)=>{if(key===-2)return -2;if(key===-1)return d===8?8*N:-2;let m=Math.floor(key/N),s=key%N,[a,b,c]=split(m),y=local(a,b,c,d);return y<0?-2:((m%100)*10+d)*N+T.tr[s][y];};
 let end=key=>{if(key<0)return false;let m=Math.floor(key/N),s=key%N,[a,b,c]=split(m);if(c!==8)return false;let y=local(a,b,c,0);if(y<0)return false;s=T.tr[s][y];y=local(b,c,0,0);return y>=0&&T.ac[T.tr[s][y]];};
 try{for(let i=0;i<keys.length;i++){let key=keys[i];tr.push(Array.from({length:10},(_,d)=>add(step(key,d))));ac.push(end(key));}}
 catch(e){if(e.message==="CAP")return {cap:true,raw:keys.length};throw e;}
 return {tr,ac,raw:keys.length};
}
function minimize(T){
 let n=T.tr.length,cl=T.ac.map(x=>+x),prevCount=new Set(cl).size;
 // Moore refinement, exact full-state signature; no approximation.
 for(;;){let mp=new Map(),nc=new Int32Array(n);for(let i=0;i<n;i++){let key=cl[i]+","+T.tr[i].map(j=>cl[j]).join(",");if(!mp.has(key))mp.set(key,mp.size);nc[i]=mp.get(key);}cl=nc;if(mp.size===prevCount)break;prevCount=mp.size;}
 let reps=[];for(let i=0;i<n;i++)if(reps[cl[i]]===undefined)reps[cl[i]]=i;
 let out={tr:[],ac:[]},seen=new Map(),queue=[];const add=k=>{if(!seen.has(k)){seen.set(k,queue.length);queue.push(k);}return seen.get(k)};
 add(cl[0]);for(let k of queue){let i=reps[k];out.tr.push(T.tr[i].map(j=>add(cl[j])));out.ac.push(T.ac[i]);}
 return out;
}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function palindrome(T){
 let n=T.tr.length,pred=Array.from({length:n},()=>Array.from({length:10},()=>[]));for(let i=0;i<n;i++)for(let a=0;a<10;a++)pred[T.tr[i][a]][a].push(i);
 let mp=new Map(),Q=[],back=[];
 const add=(l,r,p,d)=>{let k=l*n+r;if(mp.has(k))return; if(Q.length>=CAP)throw Error("CAP");mp.set(k,Q.length);Q.push([l,r]);back.push([p,d]);};
 try{for(let r=0;r<n;r++)if(T.ac[r])add(0,r,-1,-1);for(let i=0;i<Q.length;i++){let [l,r]=Q[i],middle=l===r?"":null;if(middle===null)for(let d=0;d<10;d++)if(T.tr[l][d]===r){middle=String(d);break;}if(middle!==null){let half="",j=i;while(back[j][0]>=0){half=String(back[j][1])+half;j=back[j][0];}return {word:half+middle+[...half].reverse().join(""),pairs:Q.length};}for(let d=0;d<10;d++)for(let rr of pred[r][d])add(T.tr[l][d],rr,i,d);}}
 catch(e){if(e.message==="CAP")return {cap:true,pairs:Q.length};throw e;}return {empty:true,pairs:Q.length};
}
let T=minimize(initial()),rows=[],out={};
for(let it=0;it<MAXITER;it++){
 let P=preimage(T);if(P.cap){rows.push({it,raw:P.raw,cap:true});out={status:"UNKNOWN raw cap",rows};break;}
 let U=minimize(P);rows.push({it,raw:P.raw,min:U.tr.length,accept:U.ac.filter(Boolean).length});
 if(!U.ac.some(Boolean)){out={status:"EMPTY",rows};break;}
 if(same(T,U)){out={status:"STABLE",rows,pal:palindrome(U)};break;}
 T=U;
}
if(!out.status)out={status:"UNKNOWN iteration cap",rows};
console.log(JSON.stringify(out));


// Independent literal arithmetic sanity for short deterministic palindromes.
const rev=n=>BigInt(String(n).split('').reverse().join('')),raw=n=>{let s=String(n);return [...s].map((d,i)=>+d+ +s.at(-1-i));};
let accepted=0,tested=0,seed=1;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
for(let j=0;j<5000;j++){let m=2+Math.floor(rnd()*11),h=[8,...Array.from({length:m-1},()=>Math.floor(rnd()*10))],p=[...h,...(j%2?[Math.floor(rnd()*10)]:[]),...h.slice().reverse()];
 let z=[0,0,...p,0,0],q=[];for(let i=0;i<=p.length;i++){let y=local(...z.slice(i,i+4));if(y<0){q=[];break;}q.push(y);}
 tested++;if(!q.length||q[0]!==8||q.at(-1)!==8)continue;
 let P=BigInt(p.join('')),N=10n*P,N1=N+rev(N),N2=N1+rev(N1),Q=BigInt(q.join('')),M=10n*Q;
 if(p.join('')!==p.slice().reverse().join('')||q.join('')!==q.slice().reverse().join(''))throw Error('pal symmetry');
 if(N1!==11n*P||String(N1).length!==String(N).length||String(N2).length!==String(N).length+1||N2+rev(N2)!==11n*Q||String(raw(N2))!==String(raw(M)))throw Error('actual alias');
 for(let n of[N,N1,N2])if(n===rev(n))throw Error('pal row');
 accepted++;
}
console.log(JSON.stringify({tested,accepted,actualLiteralFGAndSamefold:true}));
