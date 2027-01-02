'use strict';
const assert=require('node:assert/strict');
const R=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+R(n);
const val=a=>a.reduce((v,x)=>10n*v+BigInt(x),0n),fold=n=>{let d=[...String(n)].map(Number);return d.map((x,i)=>x+d.at(-1-i))};
function rep(W){let d=W.map(()=>0),L=W.length;for(let i=0;i<L/2;i++){let j=L-1-i;if(i===j)d[i]=W[i]/2;else{d[i]=Math.max(i===0?1:0,W[i]-9);d[j]=W[i]-d[i]}}return BigInt(d.join(''))}
let count=0;
for(let m=1;m<=18;m++)for(let a=0;a<2**(m>>1);a++){
 let B=Array.from({length:m},(_,i)=>m%2&&i===(m>>1)?18:7+11*((a>>Math.min(i,m-1-i))&1));
 let W=[11,9,7,...B,7,9,11],l=W.length,z=Array.from({length:l-1},(_,i)=>i===0||i===l-2?0:2);
 let e=W.map(x=>+(x===18)),V=[1,0,18,...Array.from({length:l-5},(_,i)=>16+e[i+2]+e[i+3]),18,0,1];
 assert.equal(V.length,l+1);assert.deepEqual(V,[...V].reverse());assert.equal(val(W),val(V));
 for(let i=0;i<=l;i++)assert.equal((W[i]||0)+(W[i-1]||0),11*V[i]-101*(z[i-1]||0)+10*((z[i]||0)+(z[i-2]||0)));
 let w=rep(W),v=rep(V),y=F(w);assert.deepEqual(fold(w),W);assert.deepEqual(fold(v),V);
 assert.equal(String(w).length,l);assert.equal(String(v).length,l+1);assert.equal(F(v),y);assert.equal(String(y).length,l+1);
 for(let t of [w,v,y])assert.notEqual(t,R(t));count++;
}
console.log('PASS',count,'arbitrary binary actual safe adjacent-width aliases, exact full local z equations and true midpoint/width');
