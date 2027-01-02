'use strict';
const assert=require('node:assert/strict');
// Parameter n=u-5>=0. Run [digit,c] has length n+c; literal strings fixed.
const r=(d,c)=>[String(d),c];
const P6=[r(1,4),'23',r(4,4),r(6,3),r(4,4),'32',r(1,4)];
const Q1=['1',r(2,4),'35',r(6,2),'55',r(6,2),'53',r(2,4),'1'];
const rows=[
 [...Q1,r(0,4)],
 ['1',r(2,3),'357',r(8,2),'91',r(3,2),'0',r(8,3),'753',r(2,3),'1'],
 ['2',r(4,3),'715',r(7,3),'1',r(6,2),'28',r(7,2),'506',r(4,3),'2'],
 ['4',r(8,2),'9321',r(5,3),'4',r(3,1),'246',r(5,2),'023',r(8,3),'4'],
 ['9',r(7,3),'642',r(1,3),'85',r(6,0),'592',r(1,1),'01478',r(7,1),'68'],
 ['184',r(5,1),'63831',r(2,1),'481',r(3,0),'173',r(2,1),'13946',r(5,1),'47']
];
const revSpec=s=>[...s].reverse().map(x=>typeof x==='string'?[...x].reverse().join(''):x);
const L=['84',r(5,1),'64831',r(2,1)],P8=[...L,'381',r(3,0),'183',...revSpec(L)],M=[...P8,'0'];
// Sparse polynomial dictionary for (1-z) times a digit word, with exponent a*n+b.
function put(m,a,b,v){const k=a+','+b;m.set(k,(m.get(k)||0n)+v);if(m.get(k)===0n)m.delete(k);}
function delta(s){let m=new Map(),a=0,b=0;for(let x of revSpec(s)){if(typeof x==='string'){for(let d of x){put(m,a,b,BigInt(d));b++;put(m,a,b,-BigInt(d));}}else{put(m,a,b,BigInt(x[0]));a++;b+=x[1];put(m,a,b,-BigInt(x[0]));}}return m;}
function multiplyOnePlus(m,a,b){let q=new Map(m);for(let [k,v]of m){let [i,j]=k.split(',').map(Number);put(q,i+a,j+b,v)}return q;}
const canon=m=>[...m].sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,String(v)]);
// (1+z)P6=(1+z^(n+4))Q1, exact formal coefficient identity.
assert.deepEqual(canon(multiplyOnePlus(delta(P6),0,1)),canon(multiplyOnePlus(delta(Q1),1,4)));
// All numeric rows as 9 times value, integer polynomial in X=10^n.
const p10=k=>10n**BigInt(k);
function poly(s){let a=[0n];for(let x of s){if(typeof x==='string'){let f=p10(x.length);a=a.map(v=>v*f);a[0]+=9n*BigInt(x);}else{let f=p10(x[1]),d=BigInt(x[0]);a=[-d,...a.map(v=>v*f)];a[1]+=d*f;}}return a;}
function add(a,b){let c=Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n));while(c.length>1&&c.at(-1)===0n)c.pop();return c;}
function fpoly(s){return add(poly(s),poly(revSpec(s)));}
for(let i=0;i<5;i++)assert.deepEqual(fpoly(rows[i]),poly(rows[i+1]));
assert.deepEqual(fpoly(rows[5]),fpoly(M));
const expand=(s,n)=>s.map(x=>typeof x==='string'?x:x[0].repeat(n+x[1])).join('');
const R=x=>BigInt([...String(x)].reverse().join('')),F=x=>x+R(x),fold=n=>{let s=[...String(n)].map(Number),m=s.length>>1;return [Array.from({length:m},(_,i)=>s[i]+s[s.length-1-i]),s.length%2?2*s[m]:null];};
let count=0;
for(let n=0;n<=80;n++){
 let u=n+5,w=u-2,A=BigInt('5'.repeat(u)+'6'.repeat(u+w)+'5'.repeat(u)),N=10n**BigInt(u)*A,N1=F(N),N2=F(N1);
 let rr=rows.map(s=>BigInt(expand(s,n))),finalAlias=BigInt(expand(M,n));
 assert.deepEqual(fold(N2),fold(rr[0]));assert.equal(F(N2),F(rr[0]));
 for(let t=0;t<5;t++)assert.equal(F(rr[t]),rr[t+1]);
 assert.deepEqual(fold(rr[5]),fold(finalAlias));assert.equal(F(rr[5]),F(finalAlias));
 assert.deepEqual(rr.map(x=>String(x).length),[5*u-1,5*u-1,5*u-1,5*u-1,5*u-1,5*u]);
 for(let x of [N,N1,N2,...rr,finalAlias])assert.notEqual(x,R(x));count++;
}
console.log('PASS formal retained-rank polynomial identity, 5 actual row polynomial identities, final alias polynomial identity;',count,'literal 7-clock safe packets');
