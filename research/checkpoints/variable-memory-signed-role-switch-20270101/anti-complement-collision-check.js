// Exact local decimal normalization regressions, not whole-orbit certificates.
"use strict";
const assert = require("node:assert/strict");
const alt = xs => xs.reduce((s,x,i)=>s+(i%2?-x:x),0);
function local(q,a) {
  assert(q.every((x,i)=>x>=0&&x<=18&&x+q[q.length-1-i]===18));
  assert(a===0||a===1);
  let b=a, l=[], u=[];
  for(const x of q){ const t=x+b;b=Math.floor(t/10);u.push(b);l.push(t%10); }
  let c=1-a, h=[], v=[];
  for(let i=q.length-1;i>=0;--i){const t=q[i]+c;c=Math.floor(t/10);v[i]=c;h[i]=t%10;}
  for(let i=0;i<q.length;++i){
    assert.equal(h[q.length-1-i]+l[i],9);
    assert.equal(v[q.length-1-i]+u[i],1);
  }
  assert.equal(alt(l),alt(q)-11*alt(u)+a-(q.length%2?-1:1)*b);
  const F=q.slice(1,-1).map((_,j)=>l[j+1]+h[j+1]);
  const G=q.slice(1).map((_,j)=>l[j+1]+h[j]);
  for(const p of [F,G]) assert(p.every((x,i)=>x+p[p.length-1-i]===18));
  if(q.length%2&&a!==b) assert(G.some(x=>x!==9));
  if(F.every(x=>x===9)&&q.length%2===0){
    const A=alt(q.map(x=>x-9));
    assert.equal((A+18-2*q[0]-u[0]+u[u.length-2])%11,0);
  }
  return {q,a,b,l,h,F,G};
}
const E=local([4,14,4,14],0), F=local([4,4,14,14],0);
assert.deepEqual(E.G,[9,9,9]);assert.deepEqual(F.F,[9,9]);
const O=local([4,0,9,18,14],0);
assert.notEqual(O.a,O.b);assert(O.G.some(x=>x!==9));
console.log(JSON.stringify({evenGrowCollapse:E,flatCollapse:F,oddGrowNoncollapse:O},null,2));
console.log("PASS: three exact local complementary-port regressions; no global invariant or Lean replay claimed.");
