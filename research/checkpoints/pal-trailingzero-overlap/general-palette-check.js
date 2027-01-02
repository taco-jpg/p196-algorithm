'use strict';
const assert=require('node:assert/strict'),R=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+R(n);
const fold=n=>{let a=[...String(n)].map(Number),m=a.length>>1;return [Array.from({length:m},(_,i)=>a[i]+a[a.length-1-i]),a.length%2?2*a[m]:null];};
let safe=0,doomed=0,extra=0;
for(let u=2;u<=15;u++)for(let w=1;w<=18;w++)for(let b=5;b<=9;b++){
 let d=b-4,e=2*b-9,m=2*d;if(m>9)m-=9;let c=2*e;if(c>9)c-=9;
 let L=4*u+w,A=BigInt('5'.repeat(u)+String(b).repeat(u+w)+'5'.repeat(u)),N0=A*10n**BigInt(u);
 let P=BigInt('1'.repeat(u-1)+'2'+String(m-1)+String(m).repeat(u-1)+String(c).repeat(w)+String(m).repeat(u-1)+String(m-1)+'2'+'1'.repeat(u-1));
 let V=BigInt('1'.repeat(u)+String(+(b===9)).repeat(u)+String(+(b>=7)).repeat(w)+String(+(b===9)).repeat(u)+'1'.repeat(u));
 let N1=F(N0),N2=F(N1),N3=F(N2);
 assert.equal(String(N1),'5'.repeat(u-1)+'6'+String(d).repeat(u)+String(e).repeat(w)+String(d).repeat(u-1)+String(d-1)+'5'.repeat(u));
 assert.equal(N2,P+9n*V);assert.equal(R(N2),10n*P-9n*V);assert.equal(N3,11n*P);assert.equal(F(10n*P),N3);assert.deepEqual(fold(N2),fold(10n*P));assert.equal(P,R(P));
 assert.deepEqual([N0,N1,N2,N3].map(n=>String(n).length),[L,L,L+1,L+1]);
 for(let n of [N0,N1,N2])assert.notEqual(n,R(n));
 if(b===5){assert.equal(N3,R(N3));doomed++;}else{assert.notEqual(N3,R(N3));safe++;}
 if(b===8){let Q=BigInt('2'.repeat(u-1)+'54'+'7'.repeat(u-1)+'1'.repeat(w)+'7'.repeat(u-1)+'45'+'2'.repeat(u-1));let N4=F(N3);assert.equal(N4,11n*Q);assert.equal(Q,R(Q));assert.equal(String(N4).length,L+1);assert.notEqual(N4,R(N4));extra++;}
}
assert.deepEqual([safe,doomed,extra],[1008,252,252]);console.log('PASS',safe,'safe three-clock packets',3*safe,'literal safe clocks',extra,'extra literal pal-11 returns',doomed,'b5 doomed cases');
