'use strict';
const assert=require('node:assert/strict');
const rep=(s,v)=>[s,v],J=0,T=1;
function engine(blockLen){
 let scl=10n**BigInt(blockLen)-1n;
 function put(m,i,j,v){let k=i+','+j;m.set(k,(m.get(k)||0n)+v);if(!m.get(k))m.delete(k)}
 function add(a,b){let p=new Map(a);for(let [k,v] of b){let [i,j]=k.split(',').map(Number);put(p,i,j,v)}return p}
 function scale(m,a,b,c){let out=new Map();for(let [k,v]of m){let [i,j]=k.split(',').map(Number);put(out,i+a,j+b,c*v)}return out}
 function poly(s){let p=new Map();for(let a of s){if(typeof a==='string'){p=scale(p,0,0,10n**BigInt(a.length));put(p,0,0,scl*BigInt(a));}else{assert.equal(a[0].length,blockLen);let i=+(a[1]===J),j=+(a[1]===T);p=scale(p,i,j,1n);put(p,i,j,BigInt(a[0]));put(p,0,0,-BigInt(a[0]));}}return p}
 const rev=s=>[...s].reverse().map(a=>typeof a==='string'?[...a].reverse().join(''):[[...a[0]].reverse().join(''),a[1]]);
 const canon=m=>[...m].sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,String(v)]);
 const f=p=>add(poly(p),poly(rev(p)));
 return {eq:(a,b)=>assert.deepEqual(canon(a),canon(b)),f,poly}
}
const E8=engine(8),B=[rep('43995600',J),'43995665',rep('98895665',T),'9934',rep('00659934',J)],M=[...B,'0000'];
const target4=['440000',rep('00000000',J),'6555',rep('55555555',T),rep('99999999',J),'999934'];
E8.eq(E8.f(M),E8.poly(target4));
// second exact link lag and max rank2 Pal5 to nearest rank1 central variants.
const L=[
 [rep('5445',J),'544559895',rep('5445',J),'00'], // use parameter h=j-1, add fixed5445 before/after
 ['55000',rep('0000',J),'54944',rep('9999',J),'99945'],
 ['10999999',rep('9999',J),'89',rep('0000',J),'000000'],
 ['110000',rep('0000',J),'9888',rep('9999',J),'999901'],
 ['220000',rep('0000',J),'8777',rep('9999',J),'999912']
];
// Fix L0: literal 5445^(h+1)59895 5445^(h+1)00.
L[0]=[rep('5445',J),'5445598955445',rep('5445',J),'00'];
const H=[
 [rep('5445',J),'549945',rep('5445',J),'00'],
 ['55',rep('0000',J),'5444',rep('9999',J),'45'],
 ['1099',rep('9999',J),'89',rep('0000',J),'000'],
 ['110',rep('0000',J),'978',rep('9999',J),'901'],
 ['220',rep('0000',J),'857',rep('9999',J),'912']
];
const O=[
 ['54',rep('5454',J),'585',rep('4545',J),'450'],
 ['600',rep('0000',J),'43',rep('9999',J),'995'],
 ['1199',rep('9999',J),'78',rep('0000',J),'001'],
 ['220',rep('0000',J),'857',rep('9999',J),'912']
];
const E4=engine(4);for(let rows of [L,H,O])for(let i=0;i<rows.length-1;i++)E4.eq(E4.f(rows[i]),E4.poly(rows[i+1]));
E4.eq(E4.poly(H[4]),E4.poly(O[3]));
E4.eq(E4.poly(L[4]),E4.poly(['220000',rep('0000',J),'8777',rep('9999',J),'999912']));
const expand=(s,j,t=0)=>s.map(a=>typeof a==='string'?a:a[0].repeat(a[1]===J?j:t)).join('');
const R=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+R(n),fold=n=>{let d=[...String(n)].map(Number);return d.map((x,i)=>x+d.at(-1-i))};
const f=(n,k)=>{while(k--)n=F(n);return n}
let p4=0,cent=0;
for(let h=0;h<=15;h++)for(let k=0;k<=15;k++){
 let j=2*h+1,t=2*k,b=BigInt(expand(B,h,k)),m=10000n*b,n=10n*BigInt('54'.repeat(2*j+1)+'99'+'4499'.repeat(t)+'45'.repeat(2*j+1));
 assert.equal(b,R(b));assert.equal(F(m),f(n,4));assert.equal(String(m).length,String(n).length+1);
 assert.notEqual(m,R(m));for(let i=0;i<=4;i++){let a=f(n,i);assert.notEqual(a,R(a))}p4++;
}
for(let j=1;j<=35;j++){
 let l=L.map(s=>BigInt(expand(s,j-1))),h=H.map(s=>BigInt(expand(s,j))),o=O.map(s=>BigInt(expand(s,j)));
 let n=10n*BigInt('54'.repeat(2*j+1)+'99'+'45'.repeat(2*j+1));
 for(let rows of [l,h,o]){for(let i=0;i<rows.length-1;i++)assert.equal(F(rows[i]),rows[i+1]);for(let x of rows)assert.notEqual(x,R(x));}
 assert.equal(l[4],f(n,3));assert.equal(h[4],o[3]);
 for(let i=0;i<=3;i++)assert.notEqual(f(n,i),R(f(n,i)));
 assert.equal(String(n).length+1,String(o[0]).length);assert.equal(String(l[0]).length,String(n).length);assert.equal(String(h[0]).length,String(o[0]).length);cent++;
}
console.log('PASS exact rank4 literal coalescence and lag/max center row identities;',p4,'Pal4 width+1 bridges;',cent,'lag/max exact role pairs');
