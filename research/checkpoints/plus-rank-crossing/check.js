// Exact original-decimal regression for the symbolic PlusRankCrossing proof.
// This is finite arithmetic replay, not a search or proof of an endless orbit.
"use strict";
const R=(x,w=0)=>BigInt(x.toString().padStart(w,"0").split("").reverse().join(""));
const F=x=>x+R(x);
const ok=(b,m)=>{if(!b)throw Error(m)};
let cases=0,clocks=0;
for(let s=2;s<=8;s++){
 const T=10n**BigInt(s), B=T-1n, Q=T**6n, C=B*(1n+T**2n+T**4n);
 for(const H of [0n,1n,T/2n,T-1n]){
   const A=B*T**5n+H*T**4n+B*T**3n+R(H,s)*T;
   const D=A-R(A,6*s);
   const n0=(Q-1n)*(A+1n), n1=(Q-1n)*(Q+1n+D);
   const P=C*(1n+T**7n), n2=11n*P, M=10n*P;
   ok(D===B*(T**5n+T**3n-T**2n-1n),"D");
   ok(10n*R(D,6*s)-D===11n*C,"reversed D");
   ok(n0.toString()===A.toString()+(Q-1n-A).toString().padStart(6*s,"0"),"literal n0");
   ok(F(n0)===n1&&F(n1)===n2&&F(M)===n2,"original clocks");
   ok(R(n2)===99n*P&&F(n2)===110n*P,"exact next reflection");
   ok(P===R(P),"pal quotient");
   ok(P===(Q-1n)*(1n+T*C),"retained old minus factor");
   ok([n0,n1,n2,M].every(x=>x!==R(x)),"nonpal");
   ok([n0,n1,n2,M].map(x=>x.toString().length).join() === [12*s,12*s+1,12*s+2,12*s+1].join(),"real widths");
   cases++;clocks+=4;
 }
}
console.log(JSON.stringify({cases,clocks,status:"PASS"}));