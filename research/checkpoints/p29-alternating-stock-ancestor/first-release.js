'use strict';
const assert=require('node:assert/strict');
const A=[9,7,0,1,5,5,3,0,3,14,8,9,10,12,4,3,2,1,16,4,15,5,16,14,16];
const V=[2,4,2,13,3,14,2,13,2,1,10,6,8,9,10,0,1,4,11,13,13,13,9,1,10,4];
const A8=[2,10,10,17,5,2,11,7,16,17,9,4,18,9,0,10,9,11,5,11,15,4,17,10,9,9,4,8];
const W8=[10,14,9,9,8,1,14,3,7,13,7,9,8,18,9,0,14,9,1,2,11,7,16,13,1,8,8,16];
const rep=(a,n)=>Array.from({length:n},()=>a).flat();
const src=(u,k,v,j)=>A.concat(rep([9],u),[1,10],rep([8,10],k),[8,17,9],rep([9],v),V,rep([4,14,14,4],j));
function physical(q,c){
 const n=q.length,l=[0],h=Array(n+1),a=[],b=Array(n);
 for(let x of q){assert(x>=0&&x<=18);const s=x+l.at(-1);l.push(Math.floor(s/10));a.push(s%10)}
 const m=c===null?null:(c+l[n])%10;
 h[n]=c===null?l[n]:Math.floor((c+l[n])/10);
 for(let i=n-1;i>=0;i--){const s=q[i]+h[i+1];h[i]=Math.floor(s/10);b[i]=s%10}
 const g=h[0],r=q.map((_,i)=>a[i]+(g?(i?b[i-1]:1):b[i]));
 let c2;if(g){if(c===null)c2=2*b[n-1];else{r.push(m+b[n-1]);c2=null}}else c2=m===null?null:2*m;
 return{q:r,c:c2,g,ports:l.map((x,i)=>[x,h[i],g?(i?b[i-1]:1):0])};
}

const H=[4,13,9,10,2,2,11,9,11,6,14,9,4,16,1,11,10,10,7,12,7,2,18,6,17];
const T=[10,10,5,16,2,10,18,6,18,15,16,8,0,12,6,14];
function shape(n){const d=String(n).split('').map(Number),m=Math.floor(d.length/2);return {q:d.slice(0,m).map((x,i)=>x+d.at(-1-i)),c:d.length%2?2*d[m]:null}}
function literal(q,c){let a=q.map(x=>Math.min(9,x)),b=q.map((x,i)=>x-a[i]);assert(a[0]>0);return BigInt([...a,...(c===null?[]:[c/2]),...b.reverse()].join(''))}
function path(q,c,nstep){let n=literal(q,c),rows=[];for(let t=0;t<=nstep;t++){const s=String(n),rev=[...s].reverse().join('');assert.notEqual(s,rev);assert.deepEqual(shape(n),{q,c});assert(q.slice(0,28).some(x=>x%2));const e=physical(q,c);rows.push({q,c,g:e.g,ports:e.ports});q=e.q;c=e.c;n+=BigInt(rev)}return rows}
const q8=(N,M)=>A8.concat(rep([9],N),W8,rep([18],M));
const ref=path(q8(20,7),18,11),g='00001110001',ell='00111010011';
function expectMacro(rows,N,M){
 assert.deepEqual(rows[11].q,q8(N+4,M-2));assert.equal(rows[11].c,18);
 assert.equal(rows.slice(0,11).map(r=>r.g).join(''),g.slice(8)+g.slice(0,8));
 for(let t=0;t<11;t++){
  const phase=(8+t)%11,p=rows[t].ports[40];
  assert.equal(rows[t].q[40],9);assert.equal(rows[t].q[41],9);
  assert.deepEqual(p,rows[t].ports[41]);assert.deepEqual(p.slice(0,2),[+ell[phase],1-(+ell[phase])]);
 }
}
for(let M of [3,5,7])expectMacro(path(q8(20,M),18,11),20,M);
const cut18=81;
for(let t=0;t<11;t++){
 assert.deepEqual(ref[t].q.slice(cut18,cut18+1),[18]);
 assert.deepEqual(ref[t].ports[cut18],ref[t].ports[cut18+1]);
}
for(let N of [20,21,24,40])for(let M of [3,5,7,11])expectMacro(path(q8(N,M),18,11),N,M);
// Closed stock insertion: each macro preserves 9 and 18 singleton labels at these cuts;
// base M3/5 and M7 plus independent insertions cover every odd M>=3, N>=20.
const rel=path(q8(40,1),18,60);
for(let t=0;t<60;t++){
 const phase=(8+t)%11,p=rel[t].ports[40];
 assert.equal(rel[t].q[40],9);assert.equal(rel[t].q[41],9);assert.deepEqual(p,rel[t].ports[41]);
 assert.equal(rel[t].g,+g[phase]);
 if(t<59)assert.deepEqual(p.slice(0,2),[+ell[phase],1-(+ell[phase])]);
 else assert.deepEqual(p,[0,0,0]);
}
assert.deepEqual(rel[60].q,H.concat(rep([18],67),T));assert.equal(rel[60].c,null);
for(let N of [40,41,44]){
 const rows=path(q8(N,1),18,60);
 for(let t=0;t<=60;t++){
  const r=rel[t],v=t===60?18:9;
  assert.deepEqual(rows[t].q,r.q.slice(0,40).concat(rep([v],N-40),r.q.slice(40)));assert.equal(rows[t].c,r.c);
 }
}
const P=require(process.argv[2]);
assert(P.release.every(r=>r.A.join()===H.join()));
const M=P.release.find(r=>r.b===2).M;
assert.deepEqual(M,T.concat(T.slice().reverse()));
console.log(JSON.stringify({macroCases:16,macroCuts:[40,81],clock:g,macroDelta:[4,-2],firstFailure:59,release:60,sourceNmin:40,highDelta:27,releaseCenters:[rel[59].c,rel[60].c],H,T,matchingProvider:'all release A; b2 M first16',scope:'actual first release and exact centered mirrored-half match, no renewal'}));
