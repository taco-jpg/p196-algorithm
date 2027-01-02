"use strict";
const ck=(c,s)=>{if(!c)throw Error(s)};
const x=n=>10n**BigInt(n),R=n=>BigInt([...String(n)].reverse().join(""));
let cases=0,columns=0;
function check(a,run,gap){
 const Q=x(a),P=Q/10n,A=8n*(Q-1n)/9n,C=Q-1n,B=A+4n;
 let mask=""; for(let i=0;i<run.length;i++){mask+="1".repeat(run[i]);if(i<gap.length)mask+="0".repeat(gap[i]);}
 const S=BigInt(mask),M=mask.length+1,W=M+a;
 const N=A*x(M)-B+9n*C*S,N1=(17n*Q-P-11n)*x(M-1)+9n*(2n*Q+9n)*S+7n-11n*P,N2=(87n*Q-P-121n)*x(M-1)+99n*(2n*Q-1n)*S-132n-11n*P;
 const V=2n*(x(a-2)-1n)/9n,AA=7n*(10n*Q-1n)/9n,CC=2n*Q+100n*V+9n,BB=AA+132n+11n*P,NN=AA*x(M)-BB+9n*CC*S;
 ck(N+R(N)===N1&&N1+R(N1)===N2&&NN+R(NN)===N2,"exact original clocks");
 ck(String(N).length===W&&String(N1).length===W+1&&String(NN).length===W+1&&String(N2).length===W+2,"true width");
 ck([N,N1,N2,NN].every(z=>z>0n&&z!==R(z)),"literal safety");
 const X=x(a-2),C2=2200n*X-11n,D2=2310n*X+121n,T2=10890n*X-133n;
 ck(C2*9n*S+C2-D2+x(M-1)*(T2-C2+1n)===N2,"target boundary numeric");
 cases++;columns+=W+(W+1)*2+W+2;
}
for(let a of [2,3,4,5,6,8,12])for(let extra of [0,3,10]){
 const h=a+3+extra,g=a+4+extra;
 check(a,[h],[]);
 check(a,[h,h],[g]);
 check(a,[h,h+3,h],[g,g]);
 check(a,[h,h+1,h+1,h],[g,g+3,g]);
 check(a,[h,h+1,h+4,h+1,h],[g,g+2,g+2,g]);
}
console.log("PASS cases="+cases+" widths="+columns);