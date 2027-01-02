'use strict';
const assert=require('node:assert/strict');
const R=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+R(n),fold=n=>{let d=[...String(n)].map(Number);return d.map((x,i)=>x+d.at(-1-i))};
function rep(W){let d=W.map(()=>0),L=W.length;for(let i=0;i<L/2;i++){let j=L-1-i;if(i===j)d[i]=W[i]/2;else{d[i]=Math.max(i===0?1:0,W[i]-9);d[j]=W[i]-d[i]}}return BigInt(d.join(''))}
let count=0,odd=0;
for(let m=0;m<=12;m++)for(let r=0;r<2**(m>>1);r++){
 let B=Array.from({length:m},(_,i)=>m%2&&i===(m>>1)?18:7+11*((r>>Math.min(i,m-1-i))&1));
 let W=[11,9,7,...B,7,9,11],l=W.length;
 let e=W.map(x=>+(x===18)),V=[1,0,18,...Array.from({length:l-5},(_,i)=>16+e[i+2]+e[i+3]),18,0,1];
 for(let a=0;a<2**Math.ceil(m/2);a++){
 let b=[0,0,0,...Array.from({length:m},(_,i)=>(a>>Math.min(i,m-1-i))&1),0,0,0];
 if(l%2&&!b[l>>1])continue;
 if(b.some((x,i)=>i>2&&i<=l-3&&x!==b[i-1]&&(x===0?e[i]:e[i-1])!==0))continue;
 let Q=[10,9,8,...Array.from({length:m},(_,i)=>8+e[i+3]+9*b[i+3]),8,9,10],q=rep(Q),y=F(q),z=F(y),w=rep(W),v=rep(V);
 assert.deepEqual(fold(q),Q);assert.deepEqual(fold(y),V);assert.equal(String(q).length,l);assert.equal(String(y).length,l+1);
 assert.equal(F(w),z);assert.equal(F(v),z);for(let n of [q,y,z,w,v])assert.notEqual(n,R(n));count++;odd+=l%2;
 }
}
for(let k=3;k<=80;k++){
 let M=10n**BigInt(k)-1n,A=550n*M,B=100n*M;
 let a=F(A),aa=F(a),b=F(B),bb=F(b),bbb=F(bb);
 assert.equal(aa,1199n*M);assert.equal(bbb,aa);assert.equal(bb,1100n*M);
 assert.equal(String(A).length,String(B).length+1);
 for(let n of [A,a,aa,B,b,bb])assert.notEqual(n,R(n));
}
console.log('PASS',count,'actual mode-inverse bridges,',odd,'odd-source centers; 78 exact sparse factor unequal-age links');
