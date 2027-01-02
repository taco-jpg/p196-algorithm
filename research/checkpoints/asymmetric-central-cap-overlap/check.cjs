"use strict";const assert=require("node:assert/strict");
const rev=n=>BigInt([...String(n)].reverse().join("")),p10=k=>10n**BigInt(k),R=(n,s)=>{assert(n>=0n&&n<p10(s));return BigInt([...String(n).padStart(s,"0")].reverse().join(""))};
let general=0,zero=0,nonzero=0,physical=0;
function check(A,E,B,v,r,m){
 let L=p10(v),X=p10(m),h=String(A).length,t=h-v,d=h+r,H0=p10(2*v+r),U=H0*X,W=L*(X-1n),q=E/L,a=E%L,p=(B-1n)/p10(v+r),b=(B-1n)%p10(v+r),D=L*B-E;
 if(!(t>0&&E<p10(h)&&B-1n<p10(d)&&B-q-1n>=0n&&A+p<p10(h)&&D>0n&&D<=X&&m>=d+v))return;
 const N=A*U+E+B*W,Fminus=R(B-q-1n,d)-R(B-1n,d)+R(q,t)*p10(v+r),Fplus=R(A+p,h)-R(A,h)-L*R(p,t);
 const expected=(A+R(E,h))*U+(E+R(A,h))+(B+p10(d)-R(B-1n,d))*W-L*Fminus*X+Fplus;
 assert.equal(N+rev(N),expected);
 assert.equal(String(N).length,m+h+2*v+r);
 general++;if(Fminus===0n&&Fplus===0n)zero++;else nonzero++;
}
let seed=97n;
function rnd(M){seed=(seed*1664525n+1013904223n)&((1n<<32n)-1n);return seed%M}
for(let v of [1,2,3,5])for(let h of [v+1,v+2,v+4])for(let r of [0,1,3,7])for(let j=0;j<20;j++){
 let A=p10(h-1)+rnd(9n*p10(h-1)),E=rnd(p10(h)),B=1n+rnd(p10(h+r));check(A,E,B,v,r,h+r+v+2);
}
for(let k of [8,9,12,20,31])for(let m of [2*k+10,2*k+12,2*k+22]){
 let T=p10(k),X=p10(m),U=100000000n*T*T*X,W=1000n*(X-1n);
 let B0=181060n*T*T-15950n*T+15873n,B1=902550n*T*T-66440n*T+65692n,B2=1705990n*T*T-131780n*T+120483n;
 let n0=1837n*(U+1n)+B0*W,n1=9218n*(U+1n)+B1*W,n2=17347n*(U+1n)+B2*W-99n*U/10n-9900n;
 assert.equal(n0+rev(n0),n1);assert.equal(n1+rev(n1),n2);
 for(let n of [n0,n1,n2])assert.notEqual(n,rev(n));
 check(1837n,1837n,B0,3,2*k+2,m);check(9218n,9218n,B1,3,2*k+2,m);physical++;
}
console.log(JSON.stringify({general,zero,nonzero,physical,status:"PASS"}));