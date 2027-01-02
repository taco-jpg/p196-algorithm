'use strict';
const assert=require('node:assert/strict');
const R=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+R(n),fold=n=>{let d=[...String(n)].map(Number);return d.map((x,i)=>x+d.at(-1-i))};
const val=a=>a.reduce((v,x)=>10n*v+BigInt(x),0n);
function rep(W){let d=W.map(()=>0),L=W.length;for(let i=0;i<L/2;i++){let j=L-1-i;if(i===j)d[i]=W[i]/2;else{d[i]=Math.max(i===0?1:0,W[i]-9);d[j]=W[i]-d[i]}}return BigInt(d.join(''))}
let count=0,pulsed=0;
for(let m=1;m<=24;m++)for(let b=0;b<2**Math.max(0,Math.ceil(m/2)-1);b++){
 let h='9';for(let i=1;i<Math.ceil(m/2);i++)h+=(b>>(i-1))&1?'4':'9';
 let c=h+[...h.slice(0,m>>1)].reverse().join('');
 if(!c.endsWith('9')||c.split(/9+/).some(s=>s.length!==0&&s!=='44'))continue;
 let A=BigInt('54'+c+'45'),N=10n*A,X=F(N),Y=F(X),l=String(N).length;
 let W=[11,9,7,...Array.from({length:m-1},(_,i)=>c[i]===c[i+1]?18:7),7,9,11];
 let e=W.map(x=>+(x===18)),V=[1,0,18,...Array.from({length:l-5},(_,i)=>16+e[i+2]+e[i+3]),18,0,1];
 let z=Array.from({length:l-1},(_,i)=>i===0||i===l-2?0:2);
 assert.equal(A,R(A));assert.equal(String(X).length,l);assert.deepEqual(fold(X),W);
 assert.equal(V.length,l+1);assert.deepEqual(V,[...V].reverse());assert.equal(val(W),val(V));
 for(let i=0;i<=l;i++)assert.equal((W[i]||0)+(W[i-1]||0),11*V[i]-101*(z[i-1]||0)+10*((z[i]||0)+(z[i-2]||0)));
 let v=rep(V);assert.deepEqual(fold(v),V);assert.equal(String(v).length,l+1);assert.equal(Y,F(v));assert.equal(String(Y).length,l+1);
 for(let t of [N,X,Y,v])assert.notEqual(t,R(t));count++;if(c.includes('4'))pulsed++;
}
console.log('PASS',count,'actual pal5 rank1 F,G vs longer F unequal-age bridges,',pulsed,'with 44 pulses');
