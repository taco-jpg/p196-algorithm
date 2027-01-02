'use strict';
const assert=require('node:assert/strict');
const X=10000n,R=s=>BigInt(s.split('').reverse().join('')),rep=(x,n)=>{let a=0n;for(let i=0;i<n;i++)a=a*x+1n;return a},raw=n=>[...n.toString()].map((x,i)=>+x+ +n.toString().at(-1-i));
let cases=0;
for(let j=1;j<=30;j++){
 const h="87"+"1287".repeat(j)+"3",P=BigInt(h+h.split('').reverse().join('')),N=100n*P;
 assert.equal(P,rep(X,j+1)*(871200n*X**BigInt(j)+2178n));
 const expected=[8,7,...Array(4*j).fill(9),11,10];assert.deepEqual(raw(N),expected.concat(expected.slice().reverse()));
 assert.notEqual(N,R(N.toString()));
 const N1=N+R(N.toString()),N2=N1+R(N1.toString());assert.equal(N1,101n*P);assert.notEqual(N1,R(N1.toString()));assert.notEqual(N2,R(N2.toString()));
 assert.equal(N2,rep(X,j+1)*(175982400n*X**BigInt(j)-659934n));
 for(let s=1;s*2<=j+1;s++)if((j+1)%(2*s)===0){
  const D=rep(X,s)*rep(X**BigInt(2*s),(j+1)/(2*s)),Q=D*(871200n*X**BigInt(j)+2178n),P2=101n*Q,M=X**BigInt(s)*P2;
  assert.equal(P,(1n+X**BigInt(s))*Q);assert.equal(Q,R(Q.toString()));assert.equal(P2,R(P2.toString()));
  assert.equal(M.toString().length,N.toString().length);assert.notEqual(M,R(M.toString()));assert.equal(M+R(M.toString()),N1);cases++;
 }
}
console.log(JSON.stringify({cases,maxj:30,scope:"exact parametric same-width rank swap; no component drift"}))
