"use strict";
const assert=require("node:assert/strict");
const rev=n=>BigInt([...String(n)].reverse().join(""));
const f=n=>n+rev(n);
let masks=0,sourceRows=0,common=0,shifted=0,palShifted=0;
for(const v of [6,7,8,11,15,30])for(const j of [1,2,3,7,11]){
 const Q=10n**BigInt(v),m=2*j*v+4,U=10n**BigInt(2*v+m+2),W=Q*(10n**BigInt(m)-1n);
 let S=0n;for(let r=0;r<j;r++)S+=Q**BigInt(2*r);
 const P=99n*(U+1n)+9901n*W,D=99n+10000n*Q*(Q-1n)*S+99000000n*Q**BigInt(2*j+1);
 assert.equal(P,(Q+1n)*D);
 assert.equal(String(P),"99"+"0".repeat(v-2)+"9900"+"9".repeat(2*j*v)+"0099"+"0".repeat(v-2)+"99");
 assert.equal(String(D),"99"+"0".repeat(v+2)+("9".repeat(v)+"0".repeat(v)).repeat(j-1)+"9".repeat(v)+"0".repeat(v+2)+"99");
 for(const M of [P,D]){
  assert.equal(M,rev(M));masks++;
  for(let k=2n;k<=10n;k++){let n=k*M;assert.notEqual(n,rev(n));assert.equal(f(n),11n*M);sourceRows++;}
  const y=11n*M,z=110n*M;assert.notEqual(y,rev(y));assert.equal(f(y),z);assert.notEqual(z,rev(z));common++;
 }
 for(const k of [5n,6n]){const n=Q*k*D,y=(k*Q+11n-k)*D;assert.notEqual(n,rev(n));assert.equal(f(n),y);if(j===1&&k===6n){assert.equal(String(y),"594"+"0".repeat(v-3)+"49505"+"9".repeat(v-1)+"8"+"9".repeat(v-1)+"50594"+"0".repeat(v-3)+"495");assert.equal(y,rev(y));palShifted++;}else{assert.notEqual(y,rev(y));shifted++;}}
}
console.log(JSON.stringify({masks,sourceRows,common,shifted,palShifted,status:"PASS"}));