// Exact spatial pump certificate and independent integer controls.
'use strict';
const assert=require('node:assert/strict');
const cal='GGFFFFG', P=[9,10,6,7,4,9,17,1,2,2,18,18,18,9,1,6,3,9,9,1,5,2,6,8,5,8,8,4], C=[1,9,18,1,2,4,0,3,2,3,12,9,9,9,2,5,4,8,9,11,4,4,6,1,3,3,8,6,8,2,10,9,5,13,9,8,7,1,3,9,17,4], T=[1,9,18,1,2,4,0,3,2,3,3,8];
const lo=s=>Math.floor(s/20), hi=s=>Math.floor(s/10)%2, z=s=>s%10;
const init=[...cal].map(x=>x==='G'?11:0), loop=[4,22,20,10,10,10,26], end=[8,32,10,20,30,20,7];
const key=s=>s.join(',');
function edges(s,start,q,target,emit){
 const v=s.slice(), pairs=[];
 function go(i,q){
  if(i===cal.length){if(q===target)emit(v.slice(),pairs.slice());return;}
  const l=lo(s[i]),h=hi(s[i]),g=cal[i]==='G';
  for(let H=0;H<=1;H++)if(Math.floor((q+H)/10)===h){
   const d=(q+l)%10,e=(q+H)%10;
   v[i]=20*Math.floor((q+l)/10)+10*H+(g?e:0);
   pairs[i]=[g?z(s[i]):e,d];go(i+1,pairs[i][0]+d);
  }
 }
 go(start,q);
}
function path(s,w,offset,to){
 let a=new Map([[key(s),{s,h:[]}]]);
 for(let i=0;i<w.length;i++){
  let b=new Map();for(const x of a.values())edges(x.s,0,w[i],[8,10,4][offset+i]??9,(v,p)=>b.set(key(v),{s:v,h:[...x.h,p]}));a=b;
 }
 assert(a.has(key(to)));return a.get(key(to)).h;
}
const ph=path(init,P,0,loop);path(loop,C,P.length,loop);path(loop,T,P.length,end);
const mismatch=Array.from({length:7},(_,i)=>ph.findIndex(p=>p[i][0]!==p[i][1]));assert.deepEqual(mismatch,[0,0,2,1,1,0,0]);
// First growth: odd -> even. Its extra folded pair uses actual center c=4.
const c=4, a=2*c+lo(end[0]);assert.equal(Math.floor(a/10),hi(end[0]));const extra=z(end[0])+a%10;assert.equal(extra,16);
let joins=[];
edges(end,1,extra,9,(v)=>{
 if(lo(v[1])!==hi(v[1]))return;let d=z(v[1]);const centers=[d];
 for(let i=2;i<6;i++){const b=2*d+lo(v[i]);if(Math.floor(b/10)!==hi(v[i]))return;d=b%10;centers.push(d);}
 const b=2*d+lo(v[6]);if(Math.floor(b/10)===hi(v[6])&&z(v[6])+b%10===9)joins.push({v,centers});
});assert(joins.length>0);
function alt(w){return w.reduce((a,x,i)=>a+(i%2?-x:x),0);}
assert.equal(alt(P)+alt(T)+c,19);assert.equal(alt(C),17);
let clocks=0;
for(let j=0;j<=80;j++){
 const q=P.concat(...Array.from({length:j},()=>C),T),r=q.length-1;
 let n=q.map(x=>Math.min(9,x)).join('')+c+q.slice().reverse().map(x=>Math.max(0,x-9)).join('');
 assert.equal(BigInt(n)%11n,BigInt((19+17*j)%11));
 assert.equal(r,39+42*j);
 for(let t=0;t<=8;t++){
  assert.equal([...n].findIndex((x,i)=>x!==n[n.length-1-i]),[0,...mismatch,0][t]);
  if(t===7)assert.deepEqual([...n.slice(0,n.length/2)].map((x,i)=>+x+ +n[n.length-1-i]),[8,10,4,...Array(r).fill(9)]);
  if(t<8){const v=(BigInt(n)+BigInt([...n].reverse().join(''))).toString();assert.equal(v.length-n.length,Number((cal+'F')[t]==='G'));n=v;clocks++;}
 }
 assert.equal(n,'904'+'9'.repeat(2*r)+'508');
}
console.log(JSON.stringify({loop,end,joins,mismatch,clocks,rank:'39+42j',lateCompatibleRank:'291+462k'}));
