'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const f=n=>n+rev(n);
const bin=n=>n>0n&&/^[01]+$/.test(String(n));
let count=0,edges=0,max=0,wrap=0,straight=0;
for(let c=1n;c<=500n;c++){
  const P=10n**BigInt(String(c).length-1),a=c/P,d=c%10n;
  for(let mask=1;mask<256;mask++){
    const B=BigInt(mask.toString(2)),Q=10n**BigInt(String(B).length-1);
    let n=c*B,t=0;
    assert(c*Q<=n&&9n*n<10n*c*Q);
    const hd=BigInt(String(n)[0]);
    if(c<=9n*P){straight++;assert(hd===a||hd===a+1n);}
    else {wrap++;assert(hd===9n||hd===1n);}
    while(true){
      const y=f(n);
      assert.equal(y%10n,(n%10n+BigInt(String(n)[0]))%10n);
      if(y%c||!bin(y/c))break;
      assert(d!==0n);
      assert(n%10n===0n?y%10n===d:y%10n===0n);
      edges++;t++;assert(t<=2);n=y;
    }
    max=Math.max(max,t);count++;
  }
}
let n=990n;
for(const want of [990n,1089n,10890n,20691n]){
  assert.equal(n,want);assert.notEqual(n,rev(n));n=f(n);
}
assert(bin(990n/99n)&&bin(1089n/99n)&&bin(10890n/99n));
assert(!bin(20691n/99n));assert.equal(max,2);
console.log(JSON.stringify({cases:count,straight,wrap,validEdges:edges,max,sharp:true}));
