'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt([...String(n)].reverse().join(''));
const f=n=>n+rev(n);
const fold=n=>Array.from(String(n),(d,i)=>Number(d)+Number(String(n).at(-1-i)));
let cases=0,columns=0,maxGain=0;
for(let s=3;s<=39;s++)for(let k=1;2*k+1<=s;k++){
 const P=10n**BigInt(s),R=10n*P,U=(P-1n)/9n,K=(R-1n)*(P-1n),z=(10n**BigInt(2*k+1)+1n)/11n;
 const C=z*U,t=s+2*k,r=s+1,L=t+r,ell=t+1;
 const cs=[...String(C)].map(Number).reverse();
 assert.equal(cs.length,t);assert(cs.every(d=>d===0||d===1));assert.deepEqual(cs,cs.slice().reverse());
 assert.equal(cs[0],1);assert.equal(cs[2*k-1],0);assert.equal(cs[2*k],1);
 for(let j=0;j<=2*k-2;j++)assert.equal(cs[j],cs[r+j]);
 const N=(R-1n)*C,N9=9n*N;assert.equal(N9,z*K);
 let b=0,ds=[],es=[];
 for(let i=0;i<L;i++){
  let a=(cs[i-r]??0)-(cs[i]??0),u=a-b,v=9*a-b,b1=+(u<0),b9=+(v<0);
  assert.equal(b1,b9);assert.equal(b1,+(i<ell));
  ds.push(u+10*b1);es.push(v+10*b9);b=b1;columns++;
 }
 assert.equal(BigInt(ds.slice().reverse().join('')),N);
 assert.equal(BigInt(es.slice().reverse().join('')),N9);
 assert.equal(String(N).length,L);assert.equal(String(N9).length,L);assert.deepEqual(fold(N),fold(N9));
 const Y=11n*10n**BigInt(s-1)*(10n**BigInt(r+2*k)-1n);
 assert.equal(f(N),Y);assert.equal(f(N9),Y);assert.equal(String(Y).length,L+1);
 assert.equal(Y%10n,0n);assert.equal(String(Y)[0],'1');
 for(let n of [N,N9,Y])assert.notEqual(n,rev(n));
 assert.equal(z*K,(10n**BigInt(2*k+1)+1n)*(K/11n));
 assert.equal(K%11n,0n);
 cases++;maxGain=Math.max(maxGain,2*k);
}
console.log('PASS '+JSON.stringify({cases,columns,maxGain}));
