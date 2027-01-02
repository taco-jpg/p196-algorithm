// All-param formulas regression, not a recurrence scan.
"use strict";
function R(x){return BigInt(x.toString().split("").reverse().join(""))}
const F=x=>x+R(x),ok=(b,m)=>{if(!b)throw Error(m)};
let cases=0,clocks=0;
for(let t=1;t<=8;t++){
 const T=10n**BigInt(t),r=T*T,J=(T-1n)/9n,Q=BigInt("1".repeat(t)+"8".repeat(t)+"9"+"8".repeat(t)+"1".repeat(t));
 for(let d=1;d<=9;d++){
  const H=J+BigInt(d)-1n,A=H*T,N=(r-1n)*(r+A+1n),N1=F(N),Y=11n*Q,M=10n*Q;
  ok(N1===11n*T**4n+(J-2n)*T**3n+(8n*J+1n)*T*T+(T-J-10n)*T+J-1n,"first");
  ok(F(N1)===Y&&F(M)===Y,"common literal next");
  ok(Q===(10n*r-1n)*((T+8n)*J+1n),"rank factor");
  ok([N,N1,Y,M].every(n=>n!==R(n)),"all nonpal");
  ok([N,N1,Y,M].map(n=>n.toString().length).join()===[4*t+1,4*t+2,4*t+2,4*t+2].join(),"width");
  cases++;clocks+=3;
 }
}
console.log(JSON.stringify({cases,clocks,status:"PASS"}));