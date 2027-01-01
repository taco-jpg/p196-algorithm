'use strict';
const assert=require('node:assert/strict'),R=(x,w=String(x).length)=>BigInt([...String(x).padStart(w,'0')].reverse().join('')),F=x=>x+R(x),pow=n=>10n**BigInt(n);
function witness(s){
 const r=s.length,A=BigInt(s),Q=pow(r),P=Q/10n,Rp=(Q-1n)/9n;
 assert(r%2===0&&r>=4&&[...s].every((d,i)=>+d+ +s.at(-1-i)===3&&(+d===1||+d===2)));
 const E=5n*A+P-3n*Rp,N=(4n*Q-1n)*A,N1=(Q-1n)*(Q+E+1n),C=11n*E,N2=(Q-1n)*C;
 assert.equal(E+R(E),Q+P);assert.equal(F(N),N1);assert.equal(F(N1),N2);assert.equal(String(N).length,2*r);assert.equal(String(N1).length,2*r+1);assert.equal(String(N2).length,2*r+1);
 for(const n of [N,N1,N2])assert.notEqual(n,R(n));
 if(s[0]!=='1'||[...s.matchAll(/1+|2+/g)].some(x=>x[0].length<2))return {base:true,run:false};
 const H=(11n*Q+C-R(C))/11n,N3=11n*H*(Q-1n),H2=(11n*Q+11n*H-R(11n*H))/11n,N4=11n*H2*(Q-1n)+99n*P;
 assert.equal(H+R(H),Q+P);assert.equal(F(N2),N3);assert.equal(F(N3),N4);assert.equal(String(N3).length,2*r+1);assert.equal(String(N4).length,2*r+2);
 const bits=[...s].map(Number),swap=bits.slice();for(let i=0;i<r-1;i++)if(bits[i]!==bits[i+1]){swap[i]=bits[i+1];swap[i+1]=bits[i]}
 const hd=String(H);assert.equal(hd[0],'6');assert.equal(hd.at(-1),'4');for(let i=1;i<r-1;i++)assert.equal(+hd[i],3+swap[i]);
 const B=11n*H2-13n*Q,M=B-4n,L=9n*P-B,T=9n*P-4n,N5=13n*Q*Q+70n*Q+(Q-1n)*(M+100n*R(L,r))+T-169n;
 assert(B>=Q/10n-1n&&B<9n*P&&B%10n===7n);
 assert.equal(N4,13n*Q*Q+M*Q+L);assert.equal(M+L,T);assert.equal(R(M,r)+R(L,r),R(T,r));assert.equal(F(N4),N5);assert.equal(String(N5).length,2*r+2);
 for(const n of [N3,N4,N5])assert.notEqual(n,R(n));
 return{base:true,run:true};
}
let all=0,run=0;for(let m=2;m<=9;m++)for(let k=0;k<(1<<m);k++){const a=Array.from({length:m},(_,i)=>1+((k>>i)&1)),s=a.join('')+a.slice().reverse().map(x=>3-x).join('');const z=witness(s);all+=z.base;run+=z.run;}
for(let k=2;k<=25;k++)assert(witness('1122'.repeat(k)).run);
console.log(JSON.stringify({arbitraryAntiCases:all,allThreeRowsSafe:true,runRestrictedCases:run,largePeriodicCases:24,allSixRowsSafe:true}));
