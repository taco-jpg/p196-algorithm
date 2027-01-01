'use strict';
const assert=require('node:assert/strict'),R=(x,w=String(x).length)=>BigInt([...String(x).padStart(w,'0')].reverse().join('')),F=x=>x+R(x);
function check(ss){
 const r=ss.length,A=BigInt(ss),Q=10n**BigInt(r),P=Q/10n,Rp=(Q-1n)/9n,bb=[...ss].map(x=>+x-1);
 assert(r>=4&&r%2===0&&bb[0]===0&&bb.every((b,i)=>b+bb[r-1-i]===1));
 const W=(2n*Rp-A)/10n,X=8n*A-1n,Y=5n*A-P;
 assert.equal(R(X,r),8n*R(A)-99n*W-P);assert.equal(R(Y,r),5n*R(A)-99n*W-1n);
 const E=(31n*A+48n*Rp)/10n+1n,N=(8n*Q-5n)*A+P-1n,N1=(Q-1n)*(Q+E+1n),N2=11n*E*(Q-1n);
 assert.equal(F(N),N1);assert.equal(F(N1),N2);assert.equal(E+R(E),Q+P);assert.equal(String(N).length,2*r);assert.equal(String(N1).length,2*r+1);
 const ds=String(E).split('').map(Number);assert.equal(ds[0],8+bb[1]);assert.equal(ds.at(-1),2-bb[1]);for(let i=1;i<r-1;i++)assert.equal(ds[i],7+bb[i-1]-7*bb[i]+bb[i+1]);
 for(const n of [N,N1])assert.notEqual(n,R(n));
 if(!ss.startsWith('11'))return false;
 const H=(11n*Q+11n*E-R(11n*E))/11n,N3=11n*H*(Q-1n)+99n*P,B=11n*H-18n*Q,M=B-9n,L=9n*P-B,T=9n*P-9n,N4=18n*Q*Q+119n*Q+(Q-1n)*(M+100n*R(L,r))+T-119n;
 assert.equal(F(N2),N3);assert.equal(F(N3),N4);assert.equal(N3,18n*Q*Q+M*Q+L);assert.equal(R(M,r)+R(L,r),119n*Q/100n-2n);assert.equal(N4%(Q-1n),9n*P+9n);
 assert.equal(String(N2).length,2*r+1);assert.equal(String(N3).length,2*r+2);assert.equal(String(N4).length,2*r+2);
 for(const n of [N2,N3,N4])assert.notEqual(n,R(n));
 return true;
}
let base=0,restrict=0;
for(let m=2;m<=9;m++)for(let k=0;k<1<<m;k++){let a=Array.from({length:m},(_,i)=>1+(k>>i&1));if(a[0]!==1)continue;let ss=a.join('')+a.slice().reverse().map(x=>3-x).join('');base++;if(check(ss))restrict++;}
for(let k=2;k<=25;k++)assert(check('1122'.repeat(k)));
console.log(JSON.stringify({baseCases:base,baseSafeFirstTwoRows:true,restricted:restrict,largerCases:24,restrictedSafeFiveRows:true,calendar:'GFGF'}));
