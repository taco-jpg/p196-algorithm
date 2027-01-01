'use strict';
const assert=require('node:assert/strict');
const R=n=>BigInt([...String(n)].reverse().join(''));
const revw=(n,w)=>BigInt([...String(n).padStart(w,'0')].reverse().join(''));
function check(cs){
 const p=cs.length,W=10n**BigInt(p),X=100000n*W,Y=10n*X,m=p+6,C=BigInt(cs),P=W-1n-C,ps=String(P).padStart(p,'0');
 assert(cs[0]==='1'&&cs===[...cs].reverse().join('')&&[...cs].every(d=>d==='0'||d==='1'));
 const S=11n*C,T=11n*S;assert.equal(S,R(S));assert.equal(T,R(T));
 const b=2n*X/10n+12n,V=6n*X/1000n+100n*P+48n,B=b+V+1n;
 const n0=(X-1n)*(b*X+B),n1=n0+R(n0),n2=n1+R(n1),n3=n2+R(n2);
 const Q1=BigInt('113'+cs+'40'+'996'+ps+'59');
 assert.equal(n1,(Y-1n)*Q1);
 const qtrim=7n*W-S-5n;
 assert.equal(String(n1),'113'+cs+'40985'+String(qtrim)+'49003'+cs+'41');
 assert.equal(R(qtrim),qtrim+1n-W);
 const raw=[...String(n1)].map((x,i)=>+x+ +String(n1).at(-i-1));
 assert(raw.slice(0,p+5).every(x=>x<=9));assert.equal(raw[p+4],0);assert.equal(raw[p+5],18);
 assert.equal(String(n2)[p+4],'1');assert.equal(String(n2).at(-p-5),'0');
 const b2=2530n*W+10n*S+34n,B2=195700n*W-100n*S-352n,V2=193170n*W-10n*T-387n;
 assert.equal(V2,B2-b2-1n);assert.equal(n2,(Y-1n)*(b2*Y+B2));
 const rb=4300n*W+100n*S+352n,rv=317000n*W-1000n*T-38609n;
 assert.equal(R(b2),rb);assert.equal(revw(V2,m),rv);
 const dd=[...String(b2).padStart(m,'0')].map((v,i)=>+v+ +String(V2)[i]);assert(dd.every(x=>x<=9));
 if(p>=3){
  const bits=[...cs].map(Number),U=bits.slice(0,-1).map((x,i)=>x+bits[i+1]),u=U[0],J=U.slice(0,-1).map((x,i)=>x+U[i+1]),v0=9-J[0];
  const pfx='1930'+String(5-u)+String(v0);
  assert.equal(String(b2),'254'+u+U.slice(1).join('')+'44');
  assert.equal(String(V2),pfx+J.slice(1).map(x=>9-x).join('')+String(503-100*u));
  assert.deepEqual(dd.slice(0,2),[1,9]);assert.equal(dd.at(-3),5);assert.equal(dd.at(-2),4);assert.equal(dd.at(-1),7);
 }
 const b3=5060n*W+20n*S+68n,B3=281400n*W-200n*S-704n,V3=276340n*W-220n*S-773n;
 assert.equal(V3,B3-b3-1n);assert.equal(n3,(Y-1n)*(b3*Y+B3));
 assert.deepEqual([String(n0).length,String(n1).length,String(n2).length,String(n3).length],[3*p+15,3*p+16,3*p+16,3*p+16]);
 for(let n of [n0,n1,n2,n3])assert.notEqual(n,R(n));
 assert.equal(String(n3).slice(0,2),'50');assert.equal(String(n3).slice(-2),'04');
 assert.equal(b3%10n+V3%10n,15n);assert.equal(String(b3).length,m-2);assert.equal(String(V3)[1],'7');
 // The next same-rank retention condition fails by the mandatory unit carry
 // and impossible alternating last carry; no trajectory is followed.
 return {p,carryfree:dd.join('')};
}
let cases=0,example;
for(let p of [1,2,3,4,5,6,7,10,13,20,41,80]){
 for(let t=0;t<4;t++){
  const a=Array.from({length:Math.floor(p/2)},(_,i)=>i===0?'1':String(((i*i+3*i+t*5+i*t)%7)%2)).join('');
  const C=a+(p%2?(p===1?'1':String(t%2)):'')+[...a].reverse().join('');
  check(C);cases++;
 }
}
example=check('10101');
console.log(JSON.stringify({cases,calendar:'GFF',retainedFactorYminus1:true,example,scope:'all binary pal C lead1; exact three-clock positive rank gain/retention, no fourth same-factor continuation'}));
