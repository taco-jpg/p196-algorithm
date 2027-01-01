// Weighted time-skew candidate f^3(n)=f(M), M replaces first digit b
// and appends c, hence M width L+1, preserves other digits.
// Exact equality rev(f(n))+rev(f^2(n))=9n+delta(10^L+1), delta=b-a+c.
// Original growth bits g1,g2,g3 imply next representative growth gn=sum(g)-1.
// If n width L>=3, bounds below use normalization by10^L and rigorous +/-17/1000
// slack for signed delta/X. Mod9 or reversal carry formula forces delta mod3=0;
// units gives delta = u + leading(f n) + leading(f^2 n) (mod10).
'use strict';const assert=require('node:assert/strict');
function headStep(a,u,h){let q=a+u,g=+(q+h>=10);return [g?1:q+h,q%10,g]}
const key=(a,u,g)=>a+','+u+','+g;let E=[];
for(let a=1;a<=9;a++)for(let u=0;u<=9;u++)for(let h1=0;h1<=1;h1++){
 let [p,v,g1]=headStep(a,u,h1);for(let h2=0;h2<=1;h2++){
 let [r,w,g2]=headStep(p,v,h2);for(let h3=0;h3<=1;h3++){
 let [s,z,g3]=headStep(r,w,h3),gn=g1+g2+g3-1;if(gn<0||gn>1)continue;
 let lo=v*10**(g1+2)+w*10**(g1+g2+2),hi=(v+1)*10**(g1+2)+(w+1)*10**(g1+g2+2);
 for(let d=-8;d<=17;d++){if(d%3||((d-u-p-r)%10+10)%10)continue;
 if(lo>900*(a+1)+1000*d+17||hi<900*a+1000*d-17)continue;
 for(let b=1;b<=9;b++){let c=a+d-b;if(c<0||c>9)continue;
 if(![0,1].some(h=>headStep(b,c,h)[2]===gn))continue;
 E.push({from:key(a,u,g1),to:key(b,c,gn),d,g:[g1,g2,g3].join('')});
 }}}}}
let V=[...new Set(E.flatMap(e=>[e.from,e.to]))],L=new Set(V);
while(true){let N=new Set(E.filter(e=>L.has(e.from)&&L.has(e.to)).map(e=>e.from));if(N.size===L.size)break;L=N}
let adj=new Map(V.map(v=>[v,E.filter(e=>e.from===v).map(e=>e.to)])),reach=new Map();
for(let v of L){let r=new Set([v]),q=[v];for(let i=0;i<q.length;i++)for(let z of adj.get(q[i]))if(L.has(z)&&!r.has(z)){r.add(z);q.push(z)}reach.set(v,r)}
let SCC=[],done=new Set();for(let v of L)if(!done.has(v)){let S=[...L].filter(z=>reach.get(v).has(z)&&reach.get(z).has(v));for(let z of S)done.add(z);if(S.length>1||adj.get(v).includes(v))SCC.push(S.sort())}
assert.equal(E.length,1234);assert.equal(V.length,98);assert.equal(L.size,14);
assert.deepEqual(SCC,[['2,6,0','5,3,0','8,0,0'],['3,6,0','6,3,0','9,0,0'],['8,9,1'],['9,9,1']]);
for(let j=0;j<4;j++)for(let e of E.filter(e=>SCC[j].includes(e.from)&&SCC[j].includes(e.to))){assert.equal(e.g,j<2?'010':'101');assert.equal(e.d,Number(e.from.split(',')[1]));}
console.log({headEdges:E.length,headStates:V.length,live:L.size,SCC});
// For first two recurrent SCCs, appended tail digits lie in {0,3,6} and source
// clock is F,G,F. For any recurrent length4 factor w choose two disjoint far
// occurrences in the appended tail and an append length aligning them as
// reversed low-side x and forward high-side y. n has raw q=x+y, M has
// q'=x_prev+y. Necessary folded-output equality is F,G,F(q)=F(q').
// All true inward/outer-cut bits arbitrary for this local test.
function step(g,S,q){let [l,h,d]=S,R=[];for(let b=0;b<=1;b++){if(+(q+b>=10)!==h)continue;let L=+(q+l>=10),u=(q+l)%10,v=(q+b)%10;R.push({s:[L,b,g?v:-1],q:g?u+d:u+v})}return R}
let FS=[],GS=[];for(let l of [0,1])for(let h of [0,1]){FS.push([l,h,-1]);for(let d=0;d<=9;d++)GS.push([l,h,d])}
let Q=[],ids=new Map();for(let a of FS)for(let b of GS)for(let c of FS)for(let d of FS){let S=[a,b,c,d];ids.set(JSON.stringify(S),Q.length);Q.push(S)}
const A=[0,3,6],DE=[];for(let x0 of A)for(let x of A)for(let y of A){let adj=Array.from({length:Q.length},()=>[]);for(let i=0;i<Q.length;i++){let S=Q[i];for(let a of step(0,S[0],x+y))for(let b of step(1,S[1],a.q))for(let c of step(0,S[2],b.q))for(let d of step(0,S[3],x0+y))if(c.q===d.q)adj[i].push(ids.get(JSON.stringify([a.s,b.s,c.s,d.s])))}DE.push(adj)}
assert.equal(Q.length,2560);assert.equal(DE.reduce((s,e)=>s+e.reduce((q,r)=>q+r.length,0),0),3840);
function compatible(X,Y){let cur=null;for(let i=0;i<Y.length;i++){let j=(X[i]/3)*9+(X[i+1]/3)*3+(Y[i]/3),adj=DE[j],next=new Uint8Array(Q.length);if(cur===null){for(let a of adj)for(let z of a)next[z]=1}else{for(let s=0;s<Q.length;s++)if(cur[s])for(let z of adj[s])next[z]=1}if(!next.some(x=>x))return false;cur=next}return true}
function words(n){let W=[[]];for(let i=0;i<n;i++)W=W.flatMap(w=>A.map(x=>[...w,x]));return W}
let good=[];for(let w of words(4))if(A.some(z=>compatible([z,...w.slice().reverse()],w)))good.push(w.join(''));
assert.deepEqual(good,['0000','0330','3003','3333','6666']);
console.log({arbitraryPorts:Q.length,selfCompatible:good});
// Overlap graph good factors: 000->000,033->330,300->003,333->333,666->666.
// Only constant loops recurrent. Thus any infinite tail in these SCCs is eventually
// constant, because every recurrent factor must be self-compatible. Not an
// exclusion of other weighted rewrites / multi-clock macros.
