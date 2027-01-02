'use strict';
// Independent original-integer check of the exact two-site reduced-ray handoff.
// No trajectory beyond the indicated two real clocks; no existence claim.
const assert=require('node:assert/strict');
const ps=(x,k)=>Array(k).fill(x);
const rev=n=>BigInt(String(n).split('').reverse().join(''));
function norm(a,c=0){let digits=[],carry=[c];for(const x of a){const z=x+c;c=Math.floor(z/10);digits.push(z%10);carry.push(c)}return {digits,carry};}
function affine(d){const m=d.length,a=[];for(let i=0;i<=m;i++)a.push((d[i]??0)+(d[i-1]??0)+(i===m?1:0)+(i===0?2:0));const j=norm(a);assert.equal(j.carry.at(-1),0);return j;}
function reduced(d){const j=affine(d),q=j.digits.map((x,i)=>x+j.digits[d.length-i]),b=norm(q);return {j,q,b,D:q.map((x,i)=>x-9*b.carry[d.length+1-i])};}
function num(d){return BigInt(d.slice().reverse().join(''));}
function Gnum(j){return 10n**BigInt(j.length+2)-10n*num(j)-2n;}
function gate(d){assert.ok(11n*num(d)+2n<9n*10n**BigInt(d.length));}
function mirror(d,start,n){return d.slice(d.length-start-n,d.length-start).reverse();}
function checkWindow(d,S,start,len,ports){const j0=start+1,j1=d.length-start-len+1;assert.deepEqual([S.j.carry[j0],S.j.carry[j1],S.b.carry[j0],S.b.carry[j1]],ports);}
function source(K,odd){let p=[5,6,...ps(8,K)],a=p.length;p.push(2,2,5,2,2,...ps(8,K),...ps(2,K));let b=p.length;p.push(6,9,6,0,1,0);for(let j=0;j<K;j++)p.push(4,0);return {d:[...p,...(odd?[4]:[]),...p.slice().reverse()],a,b};}
function check(K,odd){const {d,a,b}=source(K,odd),m=d.length;
  const S0=reduced(d),d1=S0.D,S1=reduced(d1),d2=S1.D;
  assert.equal(d1.length,m+1);assert.equal(d2.length,m+2);
  assert.equal(d1[0],5);assert.equal(d1.at(-1),5);assert.equal(d2[0],4);assert.equal(d2.at(-1),4);
  gate(d);gate(d1);gate(d2);
  const J0=num(S0.j.digits), J1=num(S1.j.digits);
  assert.equal(J0,10n**BigInt(m)+11n*num(d)+2n);
  assert.equal(J1,10n**BigInt(m+1)+11n*num(d1)+2n);
  // Exact actual packet guards, not just matching local digit strings.
  checkWindow(d,S0,a-3,11,[1,1,1,1]);
  checkWindow(d1,S1,a-3,12,[1,1,0,0]);
  checkWindow(d,S0,b-3,13,[0,0,0,0]);
  checkWindow(d1,S1,b-2,11,[1,1,1,1]);
  assert.deepEqual(d1.slice(a,a+6),[1,0,5,5,9,1]);
  assert.deepEqual(mirror(d1,a,6),[1,9,5,5,0,1]);
  assert.deepEqual(d1.slice(b,b+7),[8,2,2,4,2,2,8]);
  assert.deepEqual(mirror(d1,b,7),[8,2,2,4,2,2,8]);
  assert.deepEqual(d2.slice(a-1,a+8),[1,5,2,1,0,1,2,5,1]);
  assert.deepEqual(mirror(d2,a-1,9),[1,5,2,1,0,1,2,5,1]);
  assert.deepEqual(d2.slice(b+1,b+7),[1,0,3,3,9,1]);
  assert.deepEqual(mirror(d2,b+1,6),[1,9,3,3,0,1]);
  const n0=Gnum(S0.j.digits),n1=n0+rev(n0),n2=n1+rev(n1);
  assert.equal(n2,Gnum(S1.j.digits));
  assert.equal(String(n0).length,m+3);assert.equal(String(n1).length,m+4);assert.equal(String(n2).length,m+4);
  for(const n of [n0,n1,n2])assert.notEqual(n,rev(n));
  if(odd){let c=(d1.length-2)/2;assert.deepEqual(d1.slice(c-2,c+4),ps(8,6));assert.equal(d2[(d2.length-1)/2],5);}
  return {K,odd,m,a,b,ends:[d1.slice(0,4),d2.slice(0,4)]}
}
const cases=[];for(const K of [6,7,11,20,64,200])for(const odd of [false,true])cases.push(check(K,odd));
console.log(JSON.stringify({result:'PASS',cases:cases.length,physicalClocks:cases.length*2,safeRows:cases.length*3,maxDeficitWidth:Math.max(...cases.map(x=>x.m)),sample:cases[0]},null,2));
