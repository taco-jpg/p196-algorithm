'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt([...String(n)].reverse().join(''));
const f=n=>n+rev(n);
const fold=n=>Array.from(String(n),(d,i)=>Number(d)+Number(String(n).at(-1-i)));
let cases=0,admissible=0,overlap=0,disjoint=0,leading11=0,invalid=0,columns=0;
for(let t=2;t<=15;t++){
 const half=Math.ceil(t/2),k=half-1;
 for(let mask=0;mask<2**k;mask++){
  const h=[1,...Array.from({length:k},(_,i)=>(mask>>i)&1)];
  const cs=h.concat(h.slice(0,Math.floor(t/2)).reverse()); // symmetric, low-first
  assert.equal(cs.length,t);assert.deepEqual(cs,cs.slice().reverse());
  const C=BigInt(cs.join(''));
  for(let r=1;r<=t+3;r++){
   cases++;const R=10n**BigInt(r),L=t+r,N=(R-1n)*C,N9=9n*N;
   let b=0,b9=0,ds=[],es=[],bs=[];
   for(let i=0;i<L;i++){
    const a=(cs[i-r]??0)-(cs[i]??0);
    const u=a-b,v=9*a-b9;
    b=+(u<0);b9=+(v<0);
    assert.equal(b,b9);
    ds.push(u+10*b);es.push(v+10*b9);bs.push(b);
    assert(ds.at(-1)>=0&&ds.at(-1)<=9&&es.at(-1)>=0&&es.at(-1)<=9);
    columns++;
   }
   assert.equal(b,0);
   assert.equal(BigInt(ds.slice().reverse().join('')),N);
   assert.equal(BigInt(es.slice().reverse().join('')),N9);
   assert.equal(ds.at(-1),1-bs[L-2]);assert.equal(es.at(-1),9-bs[L-2]);
   const good=bs[L-2]===0;
   if(r>=t||r>=2&&cs[t-2]===1)assert(good);
   if(!good){invalid++;assert.equal(String(N).length,L-1);assert.equal(String(N9).length,L);continue}
   admissible++;if(r<t)overlap++;else disjoint++;
   if(r<t&&r>=2&&cs[t-2]===1)leading11++;
   assert.equal(String(N).length,L);assert.equal(String(N9).length,L);
   assert.deepEqual(fold(N),fold(N9));
   assert.equal(N%10n,9n);assert.equal(String(N)[0],'1');
   assert.equal(N9%10n,1n);assert.equal(String(N9)[0],'9');
   const Y=f(N);
   assert.equal(Y,f(N9));assert.equal(String(Y).length,L+1);
   assert.equal(String(Y)[0],'1');assert.equal(Y%10n,0n);
   for(let n of [N,N9,Y])assert.notEqual(n,rev(n));
  }
 }
}
console.log('PASS '+JSON.stringify({cases,admissible,overlap,disjoint,leading11,invalid,columns}));