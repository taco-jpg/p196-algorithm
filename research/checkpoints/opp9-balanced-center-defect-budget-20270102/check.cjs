'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const cal='FFFFGFGFGFFFGFGFGFF';
const rr=[0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,3];
const expectedFinal=[18,3,9,15,2,2,15,9,3,18];
function norm(D){
  let b=0, e=[];
  for(const x of D){const z=x+b;e.push(z%10);b=Math.floor(z/10);}
  return [e,b];
}
function stepD(D,g){
  let [e,b]=norm(D);
  if(g)e.push(b);else if(b)e=[0,...e,1];
  return {D:e.map((v,i)=>v+e[e.length-1-i]),inc:+(!g&&b)};
}
function source(L,M){
  const P=[1,...Array(L).fill(0),2,7,8,17,4];
  const q=[...P,...Array(M).fill(9),...P.slice().reverse().map(x=>18-x)];
  const A=q.map((x,i)=>i===0?1:Math.max(0,x-9));
  const B=q.map((x,i)=>x-A[i]);
  return BigInt(A.join('')+B.reverse().join(''));
}
const trace=[];
for(const [L,M] of [[64,64],[80,71]]){
  let n=source(L,M),D=[1,1],G=0,E=0;
  const y0=L+6+M;
  const W0=String(n).length,m0=W0/2;
  const B0=m0-1-y0-1;
  for(let t=0;t<=cal.length;t++){
    const s=String(n),digits=[...s].map(Number);
    assert.notEqual(s,[...s].reverse().join(''),'nonpal '+t);
    const q=digits.map((d,i)=>d+digits[digits.length-1-i]);
    const m=Math.floor(digits.length/2),eps=digits.length%2;
    const start=(digits.length-D.length)/2,c=(D.length-eps)/2;
    assert.equal(D.length,2+G+2*E);
    assert.equal(2*c+eps,D.length);
    assert.deepEqual(q.slice(start,start+D.length).map(v=>18-v),D);
    assert.equal(q[start-1],18);
    assert.equal(q[start+D.length],18);
    let guard=0;while(start-1-guard>=0&&q[start-1-guard]===18)guard++;
    let y=y0+rr[t];assert.notEqual(q[y],9);
    assert.equal(q[y-1],9);
    const B=m-1-y-c;
    assert.equal(B,B0-rr[t]-E);
    assert.ok(guard>=26,'separated guard '+t);
    if(t===8||t===19)trace.push({L,M,t,G,E,D,guard,available:B,loss:B0-B});
    if(t===cal.length)break;
    const next=n+rev(n),g=Number(String(next).length>digits.length);
    assert.equal(g,Number(cal[t]==='G'));
    const r=stepD(D,g);D=r.D;E+=r.inc;G+=g;n=next;
  }
  assert.deepEqual(D,expectedFinal);
  assert.equal(E,1);
}
console.log(JSON.stringify(trace,null,2));
console.log('PASS 40 safe literal rows, 38 literal steps, exact separated center support + ledger');
