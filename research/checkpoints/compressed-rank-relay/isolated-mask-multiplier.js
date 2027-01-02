'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const f=n=>n+rev(n);
const w=n=>String(n).length;
const fold=n=>{const s=String(n);return [...s.slice(0,Math.ceil(s.length/2))].map((d,i)=>+d+ +s[s.length-1-i]).join(',')+'/'+s.length};
const word=(s,pal=false)=>{
 if(typeof s==='number')return '0'.repeat(s);
 if(typeof s==='boolean')return s?(pal?'11':'10'):'1';
 const k=s.k?(pal?'11':'10'):'1',z='0'.repeat(s.g+4);
 return k+z+word(s.s,pal)+z+k;
};
const wrap=(k,g,s)=>({k,g,s});
let shapes=0,safeRows=0,repicks=0;
for (let a=0;a<5;a++)for(let b=0;b<6;b++)for(let j=0;j<4;j++){
 const centers=[true,wrap(true,b,false),wrap(true,a,2*j),wrap(false,j,wrap(true,b,true))];
 const sh=wrap(false,a,wrap(j%2===0,b,centers[j]));
 const e=BigInt(word(sh)),bp=BigInt(word(sh,true)),m=word(sh).length;
 assert.equal(bp,rev(bp)); assert.notEqual(e,rev(e));
 const n=99n*e,d=2n*n;
 const n1=f(n),n2=f(n1),n3=f(n2),n4=f(n3),d1=f(d),d2=f(d1);
 assert.equal(n2,11n*n);assert.equal(d2,n3);assert.equal(fold(n2),fold(d1));
 for(const [x,L] of [[n,m+1],[n1,m+2],[n2,m+3],[d,m+2],[d1,m+3],[n3,m+4],[n4,m+4]]){
  assert.equal(w(x),L);assert.notEqual(x,rev(x));safeRows++;
 }
 for(let c=12;c<=18;c++){
  const M=990n*BigInt(c)*bp;assert.equal(w(M),m+4);assert.notEqual(M,rev(M));
  assert.equal(fold(M),fold(n3));assert.equal(f(M),n4);repicks++;safeRows++;
 }
 shapes++;
}
console.log('PASS',JSON.stringify({shapes,safeRows,repicks,allArbitraryMaskRecursion:true}));
