'use strict';
const assert=require('node:assert/strict'),R=(x,w=String(x).length)=>BigInt([...String(x).padStart(w,'0')].reverse().join('')),F=x=>x+R(x);
function check(lens){
 const all=lens.concat(lens.slice().reverse()),ss=all.map((k,i)=>String(i&1).repeat(k)).join(''),r=ss.length,B=BigInt(ss),Q=10n**BigInt(r),P=Q/10n,Rp=(Q-1n)/9n;
 assert(ss[0]==='0'&&ss.at(-1)==='1'&&[...ss].every((x,i)=>+x+ +ss.at(-1-i)===1));assert(all.every(x=>x>=4));
 const U=Rp+7n*B,E=U+1n,H=2n*Rp+(131n*B+19n)/10n,K=4n*Rp+(253n*B+37n)/10n,L=8n*Rp-(3859n*B+251n)/100n,H4=16n*Rp-P+(1201n*B+389n)/100n;
 assert.equal(E+R(E),Q+P);assert.equal(H+R(H),Q+P);assert.equal(K+R(K),Q+P);assert.equal(L+R(L),Q+P-891n*(9n*B+1n)/100n);assert.equal(R(11n*L),11n*R(L)-99n*B);
 const N=U*Q+Q-1n,N1=(Q-1n)*(Q+E+1n),N2=11n*E*(Q-1n),N3=11n*H*(Q-1n),N4=11n*K*(Q-1n),N5=11n*L*(Q-1n),N6=11n*H4*(Q-1n)+99n*P;
 const D=11n*H4-18n*Q,M=D-9n,J=9n*P-D,T=9n*P-9n,N7=18n*Q*Q+119n*Q+(Q-1n)*(M+100n*R(J,r))+T-119n;
 assert.equal(N6,18n*Q*Q+M*Q+J);assert.equal(M%100n,44n);assert.equal(R(M,r)+R(J,r),119n*Q/100n-2n);
 const ns=[N,N1,N2,N3,N4,N5,N6,N7];let cal='';for(let i=0;i<ns.length;i++){assert.notEqual(ns[i],R(ns[i]));if(i+1<ns.length){assert.equal(F(ns[i]),ns[i+1]);cal+=String(ns[i+1]).length-String(ns[i]).length}}
 assert.equal(cal,'1000010');
}
let n=0;function rec(k,ls){if(k===0){check(ls);n++;return}for(let x=4;x<=7;x++)rec(k-1,ls.concat(x))}
for(let k=1;k<=4;k++)rec(k,[]);
for(let k=10;k<=30;k+=2){check([k,k+1,k+5]);n++}
console.log(JSON.stringify({independentAntiRunCases:n,exactTransitions:7,calendar:'GFFFFGF',allEightRowsSafe:true}));
