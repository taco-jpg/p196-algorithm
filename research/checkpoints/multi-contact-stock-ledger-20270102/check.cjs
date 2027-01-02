'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt([...String(n)].reverse().join(''));
function realize(q){assert.deepEqual(q,[...q].reverse());assert.ok(q[0]>0);let m=q.length>>1,A=[],B=[];for(let i=0;i<m;i++){A.push(Math.min(9,q[i]));B.push(q[i]-A[i]);}let C=q.length%2?[q[m]/2]:[];if(C.length)assert.equal(q[m]%2,0);return BigInt([...A,...C,...B.reverse()].join(''))}
function emit(q,c=0){let d=[];for(let a of q){let s=a+c;d.push(s%10);c=Math.floor(s/10)}return {d,c}}
function raw(d){return d.map((x,i)=>x+d[d.length-1-i])}
const countZ=w=>w.filter(x=>x===0).length;
const strict=P=>{let i=P.findIndex(x=>x!==9),j=P.length-1-[...P].reverse().findIndex(x=>x!==9);assert.ok(i>=0);return{i,j,first:+(P[i]>=10),last:+(P[j]>=10)}};
function verify(H,central){
 let A=[H,18],B=[9,9,10,9],C=[10,9,10],P=[A,B,C];
 if(central)P.push([10,9,18,9,10]);
 P.push([...C].reverse(),[...B].reverse(),[...A].reverse());
 let gaps=central?[3,2,1,1,2,3]:[3,2,1,2,3];
 // all contact cuts deleted, including centered gap when present.
 let deleted=gaps.map(()=>true);
 const Q=[],keep=[],packetStarts=[];
 for(let i=0;i<P.length;i++){packetStarts.push(Q.length);Q.push(...P[i]);keep.push(...Array(P[i].length).fill(true));if(i<gaps.length){Q.push(...Array(gaps[i]).fill(0));keep.push(...Array(gaps[i]).fill(!deleted[i]));}}
 let S=Q.filter((_,i)=>keep[i]),n=realize(Q),s=realize(S),N=n+rev(n),Y=s+rev(s);
 let EL=emit(Q),ES=emit(S),g=EL.c;assert.equal(g,ES.c);assert.equal(g,+(H>=10));
 let d=EL.d.concat(g?[1]:[]),y=ES.d.concat(g?[1]:[]);
 assert.equal(N,BigInt([...d].reverse().join('')));assert.equal(Y,BigInt([...y].reverse().join('')));
 assert.notEqual(N,rev(N));assert.notEqual(Y,rev(Y));
 let base=EL.d.filter((_,i)=>keep[i]).concat(g?[1]:[]),short=[],delta=[];
 for(let i=0;i<P.length;i++){let p=P[i],d0=emit(p),eta=i&&deleted[i-1]?strict(P[i-1]).last:0,k=strict(p).i;assert.equal(d0.c,strict(p).last);
  for(let j=0;j<p.length;j++){let v=eta?(j<k?-9:j===k?1:0):0;short.push(d0.d[j]+v);delta.push(v);}
  if(i<gaps.length&&!deleted[i]){short.push(d0.c,...Array(gaps[i]-1).fill(0));delta.push(...Array(gaps[i]).fill(0));}}
 if(g){short.push(1);delta.push(0);}
 assert.deepEqual(short,y);assert.deepEqual(base.map((v,i)=>v+delta[i]),y);
 let z=base.map(x=>+(x===0)),e=y.map((x,i)=>+(x===0)-z[i]);
 let adjust=z.reduce((a,x,i)=>{let j=z.length-1-i;return a+x*e[j]+z[j]*e[i]+e[i]*e[j]},0);
 assert.equal(countZ(raw(y)),countZ(raw(base))+adjust);
 let Bzero=countZ(raw(d));
 if(g){for(let i=0;i<gaps.length;i++)if(deleted[i])Bzero+=-(gaps[i]-1)+ +(P[i].at(-1)===10&&P[i+1][0]===10);
  assert.equal(Bzero,countZ(raw(base)));
 }else{
  for(let i=0;i<gaps.length;i++)if(deleted[i]){let c=strict(P[i]).last,b=strict(P[i+1]).first;Bzero-=gaps[i]===1?1-Math.max(c,b):gaps[i]-c-b;}
  assert.equal(Bzero,countZ(raw(base)));
  let born=0,dead=0;
  for(let i=0;i<P.length;i++){let p=P[i],v=strict(p),l=i&&deleted[i-1]?strict(P[i-1]).last:0,h=i<gaps.length&&deleted[i]?strict(P[i+1]).first:0;
   born+=l*v.first*v.i+h*v.last*(p.length-1-v.j);
   let a=emit(p).d,b=emit([...p].reverse()).d.reverse();
   let hit=new Set();if(l)hit.add(v.i);if(h)hit.add(v.j);for(let j of hit)if(a[j]+b[j]===0)dead++;
  }
  assert.equal(countZ(raw(y)),Bzero+born-dead);
 }
 return {flag:g?'G':'F',oldWidth:Q.length,newWidth:S.length,outputWidth:y.length,longZeros:countZ(raw(d)),baselineZeros:countZ(raw(base)),contactZeros:countZ(raw(y)),adjust};
}
const results=[verify(4,true),verify(18,true),verify(4,false),verify(18,false)];
console.log('PASS exact multi-contact physical controls',JSON.stringify(results));
