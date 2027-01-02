"use strict";
const a=require("node:assert/strict"),p=k=>10n**BigInt(k),u=k=>(p(k)-1n)/9n,rev=n=>BigInt([...String(n)].reverse().join("")),f=n=>n+rev(n);
let cases=0,safe=0;
for(let t=2;t<=60;t++)for(let l=t+1;l<=2*t;l++){
 const d=l+2*t,h=l-t,b=2*t,aa=d-t,m=2*d+2*t;
 const E=p(b)*(u(t)+p(d+t)*u(d-t)),n=9n*E,F=99n*E;
 const P=E+rev(E),n1=9n*P;
 a.equal(String(P),"1".repeat(b)+"2".repeat(h)+"1".repeat(t-h)+"0".repeat(2*l)+"1".repeat(t-h)+"2".repeat(h)+"1".repeat(b));
 a.equal(f(n),n1);a.equal(f(n1),F);a.equal(F,11n*n);
 a.equal(String(n).length,m);a.equal(String(n1).length,m+1);a.equal(String(F).length,m+2);
 for(let x of [n,n1,F]){a.notEqual(x,rev(x));safe++;}cases++;
}
console.log(JSON.stringify({cases,safe,status:"PASS",scope:"finite scale11, shared F with rank birth"}));
