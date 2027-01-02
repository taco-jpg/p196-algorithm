'use strict';
const assert=require('node:assert/strict');
const P=a=>10n**BigInt(a), R=x=>BigInt([...x.toString()].reverse().join('')), F=x=>x+R(x);
let cases=0,safe=0;
function safeWidth(n,w){assert.equal(n.toString().length,w);assert.notEqual(R(n),n);safe++}
function edge(a,b){assert.equal(F(a),b)}
for(let s=3;s<=12;s++)for(let h=s+3;h<=s+10;h++)for(let l=2;l<=4;l++){
 let X=P(s),T=P(h),M=T*T-1n,L=BigInt(l),Q=M*(T*T-L*T+1n),n0=(X-1n)*Q;
 let A=11n*X/10n,B0=11n*(L*X-L+1n),A1=A+99n,p=121n*L-110n,q=1111n-121n*L,B1=p*X+q,A2=2n*A+88n,V=1122n-242n*L,B2=2n*p*X+V;
 let N=(a,b)=>M*(a*(T*T+1n)-b*T/10n);
 let n1=N(A,B0),n2=N(A1,B1),n3=N(A2,B2),rep=N(2n*A,22n*(L-1n)*X+902n-22n*L);
 edge(n0,n1);edge(n1,n2);edge(n2,n3);edge(rep,n3);
 safeWidth(n0,4*h+s);for(let n of [n1,n2,n3,rep])safeWidth(n,4*h+s+1);
 if(l===2){let repSmall=N(A1,638n),repPure=N(2n*A,264n*X);edge(repSmall,n3);edge(repPure,n3);safeWidth(repSmall,4*h+s+1);safeWidth(repPure,4*h+s+1)}
 cases++;
}
let first=0;
for(let s=6;s<=13;s++)for(let h=s+5;h<=s+12;h++){
 let X=P(s),U=X/10n,T=P(h),M=T*T-1n,N=(a,b,r)=>M*(a*(T*T+1n)-b*T/P(r));
 let n=[(X-1n)*M*(T*T-4n*T+1n),N(11n*U,44n*X-33n,1),N(11n*U+99n,374n*X+627n,1),N(22n*U+88n,748n*X+154n,1),N(44n*U+66n,1397n*X-693n,1),N(88n*U+22n,17930n*X-3861n,2),N(176n*U-66n,34760n*X+3168n,2),N(836n*U+363n,273460n*X-64262n,2)];
 let rep=N(173n*U+734n,3460n*X+38n,2);
 assert.equal(rep,M*((173n*U+734n)*(T-1n)**2n+146762n*T/100n));
 for(let i=0;i<n.length-1;i++)edge(n[i],n[i+1]);edge(rep,n[7]);
 for(let i=0;i<n.length;i++)safeWidth(n[i],4*h+s+(i===0?0:i<=5?1:2));
 safeWidth(rep,4*h+s+2);first++;
}
console.log('PASS: residual cases',cases,'first precision cases',first,'safe actual rows',safe);
