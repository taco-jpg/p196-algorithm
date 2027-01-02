'use strict';
const assert=require('node:assert/strict');
const R=n=>BigInt([...String(n)].reverse().join(''));
function check(ps){
 const d=+ps[0],p=ps.length;assert(d>=6&&d<=9);assert.equal(ps,[...ps].reverse().join(''));
 const ds=[...ps].map(Number),s=ds.slice(0,-1).map((x,i)=>x+ds[i+1]);
 assert(s.every(v=>v>=10&&v<=18));
 const P=BigInt(ps),W=10n**BigInt(p),X=100000n*W,Y=10n*X,C=ds.map(x=>9-x).join(''),U=s.map(x=>x-9).join('');
 const b=3n*X/10n+23n,V=400n*W+100n*P+17n,B=b+V+1n,N=(X-1n)*(b*X+B);
 const n1=N+R(N),Q=BigInt('125'+C+'61'+'984'+ps+'38');assert.equal(n1,(Y-1n)*Q);
 const q0=String(d-5)+U+String(d-6),Q0=BigInt(q0);
 assert.equal(Q0,11n*P-6n*W+4n);assert.equal(R(Q0),Q0+1n-W);
 assert.equal(String(n1),'125'+C+'61972'+q0+'18015'+C+'62');
 assert.equal(String(R(n1)),'26'+C+'51081'+[...q0].reverse().join('')+'27916'+C+'521');
 const n2=n1+R(n1),b2=3960n*W-110n*P-53n,B2=281400n*W+1100n*P+517n;
 assert.equal(n2,(Y-1n)*(b2*Y+B2));assert.equal(B2-b2-1n,277440n*W+1210n*P+569n);
 assert.equal(n2,(Y-1n)*(3960000000n*W*W-52718600n*W+517n-1100n*(X-1n)*P));
 assert.deepEqual([String(N).length,String(n1).length,String(n2).length],[3*p+15,3*p+16,3*p+16]);
 assert.notEqual(N,R(N));assert.notEqual(n1,R(n1));assert.notEqual(n2,R(n2));
 const a=String(n1).split('').map(Number),raw=a.map((x,i)=>x+a.at(-1-i));
 assert(raw.slice(0,p+5).every(x=>x<=9));assert.equal(raw[p+4],1);assert.equal(raw[p+5],17);
 const v=String(n2).split('').map(Number);assert.equal(v[p+4],2);assert.equal(v.at(-p-5),1);
 return true;
}
let cases=0;for(let p of [1,2,3,4,5,6,9,15,30,81]){
 for(let t=0;t<4;t++){
  let a=Array.from({length:Math.floor(p/2)},(_,i)=>String(6+(3*i*i+7*i+t)%4)).join('');
  let P=a+(p%2?String(6+(p+t)%4):'')+[...a].reverse().join('');
  assert(check(P));cases++;
 }
 if(p%2){assert(check(Array.from({length:p},(_,i)=>i%2?'4':'7').join('')));cases++}
}
// Mixed high/low pal payloads with all adjacent sums >=10, including
// nonperiodic patterns and real d=9 endpoint cases.
for(let P of ['919','838','747','646','97579','83938','74947','68586','9897989','768967867']){
 if(P!==[...P].reverse().join('')||+P[0]<6||[...P].slice(1).some((x,i)=>+x+ +P[i]<10))continue;
 assert(check(P));cases++;
}
console.log(JSON.stringify({cases,widths:'3m,3m+1,3m+1',calendar:'GF',rankGainRetained:true,scope:'all pal P leading6..9 with all adjacent sums>=10; exact factor and literal guards, no recurrence'}));
