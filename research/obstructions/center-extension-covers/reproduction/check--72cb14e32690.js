// Exact finite counterexample to universal center-extension cover at k=2.
// No claim about base-specific lifts at other seeds/widths.
'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt(n.toString().split('').reverse().join(''));
const step=n=>n+rev(n);
function fold(n){const s=n.toString(),L=s.length,q=[];for(let i=0;i<(L>>1);i++)q.push(+s[i]+(+s[L-1-i]));return{L,q,c:L%2?2*+s[L>>1]:null}}
function realize(q){const hi=[],lo=[];for(const x of q){const a=Math.min(9,x);hi.push(a);lo.push(x-a)}return BigInt(hi.join('')+lo.reverse().join(''))}
function prefix(base,aug){return aug.L===base.L+4&&base.q.every((x,i)=>x===aug.q[i])}
let base=10n,cs=[];
for(let a=0;a<=18;a++)for(let b=0;b<=18;b++){const n=realize([1,a,b]);assert.deepEqual(fold(n),{L:6,q:[1,a,b],c:null});assert(n!==rev(n));cs.push({n,init:[a,b]})}
const counts=[],bases=[base.toString()],trace=[];
for(let t=0;t<7;t++){
 let nb=step(base),B=fold(base),NB=fold(nb);
 cs=cs.filter(({n})=>prefix(B,fold(n))&&n!==rev(n)&&prefix(NB,fold(step(n)))&&step(n)!==rev(step(n)));
 counts.push(cs.length);if(t>=3&&cs.length){assert.deepEqual(cs.map(x=>x.init),[[0,18]]);trace.push(cs[0].n.toString())}
 cs=cs.map(x=>({...x,n:step(x.n)}));base=nb;bases.push(base.toString());
}
assert.deepEqual(counts,[81,16,4,1,1,1,0]);
assert.deepEqual(bases,['10','11','22','44','88','176','847','1595']);
const n=realize([1,0,18]);let z=n;
for(let t=0;t<7;t++)z=step(z);
assert.equal(z,15704975n);assert.deepEqual(fold(z).q,[6,12,16,4]);assert.deepEqual(fold(base).q,[6,14]);
console.log(JSON.stringify({classes:361,clocks:7,counts,bases,trace,uniqueSource:n.toString(),failure:z.toString(),scope:'universal width +4 center-extension with fixed base, relaxing terminal gate'}));
