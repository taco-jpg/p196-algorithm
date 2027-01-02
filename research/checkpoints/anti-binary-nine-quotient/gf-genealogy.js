'use strict';
const assert=require('node:assert/strict'),R=n=>BigInt([...String(n)].reverse().join('')),p=i=>10n**BigInt(i),U=i=>(p(i)-1n)/9n;
let count=0;
for(let h=1;h<=8;h++)for(let j=0;j<2**(h-1);j++){
 let s="1"+(h===1?"":j.toString(2).padStart(h-1,"0"));
 let hs=(s+[...s].reverse().map(c=>c==="1"?"0":"1").join("")).replaceAll("1","11").replaceAll("0","00");
 let d=hs.length,m=d/2,H=BigInt([...hs].reverse().join("")),X=U(d)-H;
 for(let a=6;a<=9;a++){let c=11-a,D=a-c,r=[];
  for(let i=0;i<m;i++)r.push(c-1+D*(i%2===0?1-Number(hs[i]):Number(hs[i])));
  let A=BigInt(r.join("")+"9".repeat(m)),B=A+R(A),N=9n*(BigInt(a)*H+BigInt(c)*X);
  assert.equal(B+R(B),N);for(const n of [A,B,N])assert.notEqual(n,R(n));
  assert.deepEqual([String(A).length,String(B).length,String(N).length],[d,d+1,d+1]);count++;
 }
}
assert.equal(count,1020);console.log("PASS",count,"safe GF genealogies",2*count,"literal steps");
