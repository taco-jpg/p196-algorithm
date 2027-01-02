'use strict';
const assert=require('node:assert/strict');
const B=[0,1,...Array.from({length:7},()=>[1,0]).flat(),0,1];
const Q=[4,2,4,0,6,-2,8,-4,10,-6,12,-8,14,-10,16,-12,16];
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const value=(S,a)=>a.reduce((v,c,i)=>v+BigInt(c)*S**BigInt(i),0n);
let samples=0,clocks=0,safe=0;
for(const s of [2,3,4,5,6,7,8,10,12,17,25,50,100,240]){
 const S=10n**BigInt(s),M=S-1n,old=S*S-1n;
 const As=[B,...[1,2,4,8].map(c=>B.map(z=>c*z+(10-c)*(1-z))),B.map((z,i)=>6*z+4*(1-z)+10*+(i===17))];
 const N=As.map(a=>11n*M*value(S,a));
 assert.equal(N[5],11n*old*value(S,Q));
 for(let i=0;i<6;i++){
  assert.notEqual(N[i],rev(N[i])); safe++;
  assert.equal(N[i]%M,0n);
  assert.equal(String(N[i]).length,18*s+2+(i===5?1:0));
  if(i<5){assert.notEqual(N[i]%old,0n); assert.equal(N[i]+rev(N[i]),N[i+1]); clocks++}
 }
 assert.equal(N[5]%old,0n); samples++;
}
console.log(JSON.stringify({samples,clocks,safe,rank:'s→2s',guard:'FFFFG'}));
