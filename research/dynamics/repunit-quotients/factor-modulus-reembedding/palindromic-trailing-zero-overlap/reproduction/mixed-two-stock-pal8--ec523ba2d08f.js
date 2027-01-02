'use strict';
const assert=require('node:assert/strict');
// Repeated four-digit block, parameter j=0 or t=1 (variables J=10^(4j),T=10^(4t)).
const r=(s,n)=>[s,n],J=0,T=1;
const rows=[
 ['54',r('5454',J),'99',r('4499',T),r('4545',J),'450'],
 ['60',r('0000',J),'493',r('9493',T),r('9999',J),'95'],
 ['119',r('9999',J),'888',r('8888',T),r('0000',J),'01'],
 ['22',r('0000',J),'8777',r('7777',T),r('9999',J),'12'],
 ['44',r('0000',J),'6555',r('5555',T),r('9999',J),'34'],
 ['88',r('0000',J),'2111',r('1111',T),r('9999',J),'78'],
 ['175',r('9999',J),'322',r('2222',T),'4',r('0000',J),'66']
];
// Row2 template check: 11 9^(4j+1) 8^(4t+3) 0^(4j+1) 1
const P=[r('8712',J),'8733',r('7733',T),'78',r('2178',J)],M=[...P,'00'];
const rev=s=>[...s].reverse().map(a=>typeof a==='string'?[...a].reverse().join(''):[[...a[0]].reverse().join(''),a[1]]);
function put(m,i,j,v){let k=i+','+j;m.set(k,(m.get(k)||0n)+v);if(!m.get(k))m.delete(k)}
function sum(...ms){let m=new Map();for(let n of ms)for(let [k,v]of n){let [i,j]=k.split(',').map(Number);put(m,i,j,v)}return m}
function scale(m,a,b,c){let out=new Map();for(let [k,v]of m){let [i,j]=k.split(',').map(Number);put(out,i+a,j+b,c*v)}return out}
function poly(s){let p=new Map();for(let a of s){if(typeof a==='string'){p=scale(p,0,0,10n**BigInt(a.length));put(p,0,0,9999n*BigInt(a));}else{let i=+(a[1]===J),j=+(a[1]===T);p=scale(p,i,j,1n);put(p,i,j,BigInt(a[0]));put(p,0,0,-BigInt(a[0]));}}return p}
const fpoly=s=>sum(poly(s),poly(rev(s)));
const canon=m=>[...m].sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,String(v)]);
for(let i=0;i<6;i++)assert.deepEqual(canon(fpoly(rows[i])),canon(poly(rows[i+1])));
assert.deepEqual(canon(fpoly(rows[4])),canon(fpoly(M)));
const expand=(s,j,t)=>s.map(a=>typeof a==='string'?a:a[0].repeat(a[1]===J?j:t)).join('');
const R=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+R(n);
const fold=n=>{let d=[...String(n)].map(Number);return d.map((x,i)=>x+d.at(-1-i))};
let count=0;
for(let j=0;j<=20;j++)for(let t=0;t<=20;t++){
 let rr=rows.map(s=>BigInt(expand(s,j,t))),mm=BigInt(expand(M,j,t)),pp=BigInt(expand(P,j,t)),l=8*j+4*t+7;
 for(let i=0;i<6;i++)assert.equal(F(rr[i]),rr[i+1]);assert.deepEqual(rr.map(x=>String(x).length),[l,l,l+1,l+1,l+1,l+1,l+2]);
 for(let n of [...rr,mm])assert.notEqual(n,R(n));assert.equal(pp,R(pp));assert.deepEqual(fold(rr[4]),fold(mm));assert.equal(F(rr[4]),F(mm));
 let z=[8,7,...Array(4*j).fill(9),11,...Array(4*t+2).fill(10),11,...Array(4*j).fill(9),7,8];assert.deepEqual(fold(rr[4]),z);
 let a7=j===0?[7,13,9,5,...Array(4*t+1).fill(4),5,9,13,7]:[7,13,5,...Array(4*j-1).fill(9),13,5,...Array(4*t+1).fill(4),5,13,...Array(4*j-1).fill(9),5,13,7];
 assert.deepEqual(fold(rr[6]),a7);
 if(j===0){let Q=BigInt('763'+'2'.repeat(4*t+2)+'367');assert.equal(Q,R(Q));assert.deepEqual(fold(10n*Q),fold(rr[6]));assert.equal(F(10n*Q),F(rr[6]));}
 count++;
}
console.log('PASS 6 exact bivariate actual row identities and rank2 alias identity;',count,'literal full safe six-clock mixed packets');
