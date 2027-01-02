'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const F=n=>n+rev(n);
const pal=n=>n===rev(n);
const full=n=>Array.from(String(n),(x,i)=>Number(x)+Number(String(n).at(-1-i)));
const fold=n=>full(n).slice(0,Math.ceil(String(n).length/2));
const arr=(a,k)=>Array(k).fill(a);
let bound=0,prior=0,palp=0,prod=0;
for(let r=5;r<=80;r++){
 const R=10n**BigInt(r),X=R/100n,P=R/10n,M=R-1n;
 const S=55n*P*M, next=(550n*X+55n)*M;
 const b=[5,4,...arr(9,r-3),14,8];
 assert.deepEqual(fold(S),b); assert.equal(F(S),next);
 assert(!pal(S)&&!pal(next)); 
 for(let A=1;A<=5;A++)for(let s=5;s<=9;s++)for(let mode=0;mode<3;mode++){
  let d=Array(r).fill(0);d[0]=A+4;d[1]=s;d[r-1]=s-5;
  for(let i=2;i<=r-2;i++)d[i]=(Math.min(i,r-i)*mode+mode)%10;
  let D=BigInt(d.reverse().join('')),C=BigInt(A)*R+D+1n,n=M*C;
  assert.equal(String(n).length,2*r+1); assert.deepEqual(fold(n),b);
  assert.equal(F(n),next);assert(!pal(n));bound++;
 }
 for(let A=1;A<=4;A++){
  let c=BigInt(9*A+5),D=BigInt(5-A)*P-BigInt(9*A+6);
  assert.equal(c*(P-1n),BigInt(A)*R+D+1n);
  let n=c*(P-1n)*M;
  assert.equal(String(n).length,2*r+1);assert.deepEqual(fold(n),b);
  assert.equal(F(n),next);assert(!pal(n));prod++;
 }
 const N=75n*X*M,Q=(13n*X+8n)*M,W=(43n*X-23n)*M,Z=(32n*X+76n)*M;
 const q=[3,12,...arr(9,r-4),6,15],n=[7,4,...arr(9,r-4),14,11];
 assert.deepEqual(fold(Q),q);assert.deepEqual(fold(W),n);assert.deepEqual(fold(N),n);
 assert.equal(F(Q),W);assert.equal(rev(W),Z);assert.equal(F(W),(75n*X+53n)*M);
 assert.equal(F(W),F(Z));assert.equal(F(W),F(N));
 for(let t of [N,Q,W,Z,F(W)]){assert.equal(String(t).length,2*r);assert(!pal(t))}
 prior++;
 if(r%2===1){let h=(r-5)/2,p=BigInt('39'+'09'.repeat(h)+'06960'+'90'.repeat(h)+'93'),a=10n*p;
  assert(pal(p)); assert.equal(String(a).length,2*r);assert(!pal(a));assert.deepEqual(fold(a),q);assert.equal(F(a),W);palp++}
}
console.log('PASS',JSON.stringify({bound,prod,prior,palp}));