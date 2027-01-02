'use strict'; const assert=require('node:assert/strict');
const rev=n=>BigInt(String(n).split('').reverse().join('')),f=n=>n+rev(n),w=n=>String(n).length;
let cases=0,safe=0;for(let h=3;h<=35;h++)for(let s=3;s<=h;s++){
 let T=10n**BigInt(h),M=T-1n,U=10n**BigInt(s-2),Q=(T*T-1n)*M*M,P=M*(T**3n+1n),V=M*(T*T+T);
 let n=5n*U*Q,n1=f(n),n2=f(n1),n3=f(n2),np=(100n*U-1n)*Q;
 assert.equal(n1,(5n*U+6n)*P+(-5n*U+5n)*V);
 assert.equal(10n*n2,10n*(10n*U+1n)*P+(-100n*U+1n)*V);
 assert.equal(10n*n3,1100n*U*P+(-1100n*U+11n)*V);
 assert.equal(rev(n2),np);assert.equal(rev(np),n2);assert.equal(f(np),n3);
 for(const [x,L] of [[n,4*h+s-1],[n1,4*h+s-1],[n2,4*h+s],[n3,4*h+s+1],[np,4*h+s]]){assert.equal(w(x),L);assert.notEqual(x,rev(x));safe++}
 cases++;
}
console.log('PASS',JSON.stringify({cases,safe,inject:'5*10^(s-2)Q to M_s Q'}));
