// Regression for the all-param disjoint plus-source proof, not horizon search.
"use strict";
const R=(x,w=0)=>BigInt(x.toString().padStart(w,"0").split("").reverse().join(""));
const F=x=>x+R(x);
const ok=(b,m)=>{if(!b)throw Error(m)};
let cases=0,clocks=0;
for(let s=2;s<=8;s++){
 const T=10n**BigInt(s),B=T-1n,Q=T**6n,C=B*(1n+T**2n+T**4n),P=C*(1n+T**7n);
 for(const H of [0n,1n,T/2n,T-1n]){
   const V=B*T**4n+H*T**3n+B*T**2n+(B-R(H,s))*T+B;
   const M=(T**7n+1n)*V, S=V+R(V), M1=(T**7n+1n)*S;
   const A=B*T**5n+H*T**4n+B*T**3n+R(H,s)*T;
   const N=(Q-1n)*(A+1n), N1=F(N),Y=11n*P;
   ok(F(M)===M1&&F(M1)===Y&&F(N1)===Y,"literal coalescence");
   ok(S===2n*B*(1n+T**2n+T**4n)+B*(T**3n+T),"S");
   ok(M%(Q-1n)!==0n,"old minus factor absent");
   ok(C<V&&V<2n*C,"strict cap bounds");
   ok(M.toString().length===12*s&&M1.toString().length===12*s+1,"width");
   ok([M,M1,N,N1,Y].every(x=>x!==R(x)),"all vertices nonpal");
   cases++;clocks+=4;
 }
}
console.log(JSON.stringify({cases,clocks,status:"PASS"}));