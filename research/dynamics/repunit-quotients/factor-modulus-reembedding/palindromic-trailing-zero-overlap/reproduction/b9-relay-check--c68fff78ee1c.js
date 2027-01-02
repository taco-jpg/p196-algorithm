'use strict';
const assert=require('node:assert/strict'),R=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+R(n);
let count=0,doomed=0;
const fold=n=>{let a=[...String(n)].map(Number),m=a.length>>1;return [Array.from({length:m},(_,i)=>a[i]+a[a.length-1-i]),a.length%2?2*a[m]:null];};
for(let u=2;u<=25;u++)for(let w=0;w<=25;w++){
 let v=u+w,L=4*u+w,A=BigInt('5'.repeat(u)+'9'.repeat(v)+'5'.repeat(u)),N=A*10n**BigInt(u);
 let P=BigInt('1'.repeat(u-1)+'20'+'1'.repeat(u-1)+'9'.repeat(w)+'1'.repeat(u-1)+'02'+'1'.repeat(u-1)),M=10n*P;
 let n1=F(N),n2=F(n1),n3=F(n2);
 assert.equal(String(n1),'5'.repeat(u-1)+'6'+'5'.repeat(u)+'9'.repeat(w)+'5'.repeat(u-1)+'4'+'5'.repeat(u));
 assert.equal(n2,10n**BigInt(L)+P-1n);assert.equal(n3,11n*P);assert.equal(F(M),n3);assert.deepEqual(fold(M),fold(n2));
 assert.deepEqual([N,n1,n2,n3].map(x=>String(x).length),[L,L,L+1,L+1]);
 for(const x of [N,n1,n2])assert.notEqual(x,R(x));
 if(w){assert.notEqual(n3,R(n3));count++;}else{assert.equal(n3,R(n3));doomed++;}
}
assert.deepEqual([count,doomed],[600,24]);console.log("PASS",count,"safe packets",3*count,"literal safe clocks",doomed,"zero-central doomed cases");
