'use strict';
const assert=require('node:assert/strict');
// Monomials x^(a*k+b*h+c), h=2*j*(k+2). Formal abelian group exponents.
const Z=[0,0,0],K=[1,0,0],H=[0,1,0],S=[1,0,2],SS=[2,0,4],W=[1,1,3],one=[0,0,1];
const plus=(a,b)=>a.map((v,i)=>v+b[i]);const pk=e=>e.join(',');
function put(m,e,v){let k=pk(e);m.set(k,(m.get(k)||0n)+v);if(!m.get(k))m.delete(k)}
function sum(...ms){let a=new Map();for(let m of ms)for(let [k,v]of m)put(a,k.split(',').map(Number),v);return a}
function shift(m,e,c=1n){let a=new Map();for(let [k,v]of m)put(a,plus(e,k.split(',').map(Number)),v*c);return a}
const sub=(m,e)=>sum(m,shift(m,e,-1n)), add=(m,e)=>sum(m,shift(m,e));
const canon=m=>[...m].sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,String(v)]);
function delta(spec){let m=new Map(),e=Z;for(let a of spec){if(typeof a==='string'){for(let c of a){put(m,e,BigInt(c));e=plus(e,one);put(m,e,-BigInt(c))}}else{put(m,e,BigInt(a[0]));e=plus(e,a[1]);put(m,e,-BigInt(a[0]))}}return [m,e]}
const r=(d,e)=>[d,e];
const [P,pLen]=delta([r(1,K),'23',r(4,K),r(6,W),r(4,K),'32',r(1,K)]);
const [L,l]=delta(['1',r(2,[1,0,-1]),'35',r(6,K)]),[T,t]=delta(['77',r(6,K),'55',r(6,K)]),[R,rr]=delta(['77',r(6,K),'53',r(2,[1,0,-1]),'1']);
assert.deepEqual(t,SS);
// (1-x^(2s)) delta Q = (1-x^(2s))delta L + x^l (1-x^h)delta T + x^(l+h)(1-x^(2s))delta R.
const scaledQ=sum(sub(L,SS),shift(sub(T,H),l),shift(sub(R,SS),plus(l,H)));
assert.deepEqual(canon(add(scaledQ,S)),canon(sub(add(P,one),SS)));
// Actual reverse/add and exact fold. Arbitrary sample high palindrome cases verify general lemma.
const rev=n=>BigInt([...String(n)].reverse().join('')),f=n=>n+rev(n);
const fold=n=>{let d=[...String(n)].map(Number);return d.map((x,i)=>x+d.at(-1-i))};
let ct=0,arb=0;
for(let k=2;k<=32;k++)for(let j=0;j<=5;j++){
 let u=k+1,s=k+2,w=2*j*s+s+1;
 let A=BigInt('5'.repeat(u)+'6'.repeat(u+w)+'5'.repeat(u)),n=10n**BigInt(u)*A,a=f(n),z=f(a);
 let L='1'+'2'.repeat(k-1)+'35'+'6'.repeat(k),Q=BigInt(L+('77'+'6'.repeat(k)+'55'+'6'.repeat(k)).repeat(j)+'77'+[...L].reverse().join(''));
 let y=10n**BigInt(s)*Q;
 assert.equal(String(a).length,String(n).length);assert.equal(String(z).length,String(a).length+1);
 assert.deepEqual(fold(z),fold(y));assert.equal(f(z),f(y));assert.equal(Q,rev(Q));
 for(let v of [n,a,z,y])assert.notEqual(v,rev(v));ct++;
}
for(let m=2;m<=13;m++)for(let u=2;u<m;u++)for(let a=0;a<2**Math.ceil(m/2);a++){
 let d=Array.from({length:m},(_,i)=>5+((a>>Math.min(i,m-1-i))&1));let A=BigInt(d.join('')),n=10n**BigInt(u)*A;
 let xx=f(n),yy=f(xx);let l=m+u;
 let S=Array.from({length:l},(_,i)=>(d[i]||0)+(d[i-u]||0)),C=Array.from({length:l},(_,i)=>+(i>=u&&i<m)),U=S.map((x,i)=>2*x-20*C[i]+(C[i-1]||0)+(C[i+1]||0));
 let D=Array.from({length:l},(_,i)=>+(i<u||i>=m)),p=U.map((x,i)=>x-9*D[i]),P=BigInt(p.join(''));
 assert(p.every(x=>x>=0&&x<=9));assert.equal(P,rev(P));assert.equal(String(xx).length,l);assert.equal(String(yy).length,l+1);
 assert.deepEqual(fold(yy),fold(10n*P));for(let v of [n,xx,yy])assert.notEqual(v,rev(v));arb++;
}
console.log('PASS exact scaled formal rank+1 identity;',ct,'literal two-clock rank gains;',arb,'arbitrary high pal two-clock safe cases');
