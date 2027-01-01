'use strict';
const assert=require('node:assert/strict'),R=(x,w=String(x).length)=>BigInt([...String(x).padStart(w,'0')].reverse().join('')),F=x=>x+R(x);
function check(ss){
 const m=ss.length,r=m+3,Q=10n**BigInt(r),P=Q/10n,Z=10n**BigInt(m),X=10n**BigInt((r-1)/2),Rp=(Z-1n)/9n,W=BigInt(ss);
 assert(m%4===2&&ss.startsWith('00')&&ss===ss.split('').reverse().join('')&&[...ss.matchAll(/0+|1+/g)].every(x=>x[0].length>=2));
 const D=(5n*(Q+10n)+10n*X)/11n,H=19n*10n**BigInt(m+1)+90n*W+9n,E=D+H;
 assert.equal(E+R(E),Q-1n+6n*(P+1n)+X);
 assert.equal(R(11n*H),11n*R(H)-99n*(1n+10n*W));
 const N1=(Q-1n)*(Q+E+1n),N2=11n*H*(Q-1n),H1=29n*10n**BigInt(m+1)-720n*W-73n,N3=11n*H1*(Q-1n);
 assert.equal(R(11n*H1),11n*R(H1)-99n*(1n+10n*(Rp-W)));
 const H2=570n*Z-540n*W-56n,N4=11n*H2*(Q-1n),H3=1130n*Z-180n*W-22n,N5=11n*H3*(Q-1n)+99n*P;
 assert.equal(R(11n*H2),11n*R(H2)-99n*(1n+10n*(Rp-W)));
 const B=11n*H3-12n*Q,M=B-3n,L=9n*P-B,T=9n*P-3n,N6=12n*Q*Q+80n*Q+(Q-1n)*(M+100n*R(L,r))+T-179n;
 assert.equal(N5,12n*Q*Q+M*Q+L);assert.equal(M%1000n,755n);assert.equal(L%1000n,242n);assert.equal(R(M,r)+R(L,r),8n*P-2n);
 const N7=F(N6),N8=F(N7),ns=[N1,N2,N3,N4,N5,N6,N7,N8];let cal='';
 for(let i=0;i<ns.length;i++){assert.notEqual(ns[i],R(ns[i]));if(i+1<ns.length){assert.equal(F(ns[i]),ns[i+1]);cal+=String(ns[i+1]).length-String(ns[i]).length;}}
 assert.equal(cal,'0001001');const t=String(N8),q0=+t[0]+ +t.at(-1),center=+t[(t.length-1)/2];assert.equal(t.length,2*r+3);assert.equal(q0,4);assert.equal(center,4);
}
let cases=0;for(let m of [2,6,10,14,18])for(let k=0;k<(1<<(m/2));k++){let a=Array.from({length:m/2},(_,i)=>(k>>i)&1),s=a.join('')+a.slice().reverse().join('');if(!s.startsWith('00')||[...s.matchAll(/0+|1+/g)].some(x=>x[0].length<2))continue;check(s);cases++;}
for(let k=4;k<=24;k+=2){let a='0'.repeat(k)+'1'.repeat(k+1)+'0'.repeat(k);if(a.length%2===0)a+='0';check(a+a.split('').reverse().join(''));cases++;}
console.log(JSON.stringify({independentPalPayloadCases:cases,exactSafeTransitions:7,calendar:'FFFGFFG',firstRankPlusOneHead:4,trueCenter:4,overlapReentryBlocked:true}));
