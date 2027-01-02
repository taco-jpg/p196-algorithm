'use strict';
// Independent local arithmetic and selected literal original checks.
// Not an orbit search: exactly the two reset clocks for each family member.
const assert=require('node:assert/strict');
const bits=[0,1],rs=[2,4,6,8],raws=Array.from({length:19},(_,i)=>i);
const carry=(q,l,u)=>0<=q+l-10*u&&q+l-10*u<=9;
let pairChecks=0,flatChecks=0;
for(const r of rs)for(const L of bits)for(const H of bits){
 const q=r+9;
 if(r===q-9*L&&carry(q,0,L)&&carry(q,H,1)){assert.equal(L,1);pairChecks++;}
}
for(const h of bits)for(const L of bits)for(const H of bits){
 const q=9+9*h;
 if(9===q-9*L&&carry(q,1,L)&&carry(q,H,h)){assert.equal(h,1);assert.equal(q,18);pairChecks++;}
}
for(const q0 of raws)for(const L1 of bits)for(const H1 of bits){
 if(!carry(q0,0,L1)||!carry(q0,H1,0))continue;
 const out0=2*q0+H1-10*L1;
 if(!rs.includes(out0-9))continue;
 assert.equal(L1,0);assert.equal(H1,1);
 for(const q1 of raws)for(const L2 of bits)for(const H2 of bits){
  if(!carry(q1,L1,L2)||!carry(q1,H2,H1))continue;
  const out1=2*q1+L1+H2-10*(L2+H1);
  assert.ok(out1<=17);flatChecks++;
 }
}
for(const u of Array.from({length:10},(_,i)=>i))assert.ok(1+u<=10);
const rev=n=>BigInt(String(n).split('').reverse().join(''));
function reduced(n){
 const ds=[...String(n)].reverse().map(Number),M=ds.length;
 const q=ds.map((d,i)=>d+ds[M-1-i]),e=[0];
 for(const x of q)e.push(Math.floor((x+e.at(-1))/10));
 assert.equal(e[M],1);
 return {q,e,D:BigInt(q.map((x,i)=>x-9*e[M-i]).reverse().join(''))};
}
let cases=0, maxWidth=0;
for(const M of [4,5,6,7,10,11,40,100,201])for(const r of rs){
 const P=10n**BigInt(M-1),D=BigInt(String(r)+'9'.repeat(M-2)+String(r));
 const N=10n*P-BigInt(10-r),Y=N+rev(N),W=Y+rev(Y);
 assert.equal(String(N),'9'.repeat(M-1)+String(r));
 assert.equal(String(Y),'1'+String(r)+'9'.repeat(M-2)+String(r-1));
 assert.equal(Y,BigInt(r+11)*P+BigInt(r-11));
 assert.equal(W,11n*D);
 assert.equal(D,BigInt(r+1)*P+BigInt(r-10));
 assert.deepEqual([String(N).length,String(Y).length,String(W).length],[M,M+1,M+1]);
 for(const n of [N,Y,W])assert.notEqual(n,rev(n));
 const z=reduced(N);assert.equal(z.D,D);
 assert.equal(z.q[0],r+9);assert.equal(z.q[1],18);
 assert.ok(z.e.slice(1).every(e=>e===1));
 if(M%2){assert.equal(z.q[Math.floor(M/2)],18);assert.equal(String(N)[Math.floor(M/2)],'9');}
 cases++;maxWidth=Math.max(maxWidth,M);
}
console.log(JSON.stringify({result:'PASS',pairChecks,flatChecks,actualCases:cases,physicalClocks:2*cases,safeRows:3*cases,maxRootWidth:maxWidth}));
