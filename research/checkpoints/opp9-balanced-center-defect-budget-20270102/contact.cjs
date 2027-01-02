'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt(String(n).split('').reverse().join(''));
function seed(L,R,M){
  const q=[1,...Array(L).fill(0),2,7,8,17,4,...Array(M).fill(9),
    14,1,10,11,16,...Array(R).fill(18),17];
  const a=q.map((x,i)=>i?Math.max(0,x-9):1),b=q.map((x,i)=>x-a[i]);
  return BigInt(a.join('')+b.reverse().join(''));
}
function row(n){
  const digits=[...String(n)].map(Number),q=digits.map((x,i)=>x+digits[digits.length-1-i]);
  const m=Math.floor(q.length/2),c=[0];
  for(const x of q)c.push(Math.floor((x+c.at(-1))/10));
  return {q,c,m,eps:q.length%2,pairs:q.slice(0,m)};
}
const calendar='FFFFGFGFGFFFGFGFGFF',loss=[0,0,0,1,1,2,2,3,3,4,4,5,6,7,7,8,8,9,9,10];
const want=[14,12,9,9,7,15,5,15,1,5,17,0,15,9,3,16];
const wantNext=[4,8,2,9,17,13,11,11,7,6,13,8,6,5,13,10];
let n=seed(64,10,64),long=seed(64,64,64),D=[1,1];
for(let t=0;t<=19;t++){
  const a=row(n),b=row(long),bstart=(b.q.length-D.length)/2;
  let cut=bstart;while(cut>0&&b.q[cut-1]===18)cut--;
  assert.equal(bstart-cut,64-loss[t]);
  assert.deepEqual(a.pairs,b.pairs.slice(0,cut).concat(b.pairs.slice(cut+54)));
  assert.equal(a.eps,b.eps);
  if(a.eps)assert.equal(a.q[a.m],b.q[b.m]);
  assert.notEqual(String(n),[...String(n)].reverse().join(''));
  if(t>=16&&t<=18){
    const k=10-loss[t],bits=[a.c[cut],a.c[a.q.length-cut-k]];
    assert.deepEqual(bits,t===18?[0,1]:[1,1]);
  }
  if(t===19){
    assert.equal(a.q[0],13);assert.deepEqual(a.pairs.slice(137),want);
    assert.deepEqual([a.c[132],a.c[a.q.length-132]],[0,1]);
    break;
  }
  const next=n+rev(n),longNext=long+rev(long),g=+(String(next).length>a.q.length);
  assert.equal(g,+(calendar[t]==='G'));
  assert.equal(g,+(String(longNext).length>b.q.length));
  let e=[],v=0;for(const x of D){const z=x+v;e.push(z%10);v=Math.floor(z/10);}
  if(g)e.push(v);else if(v)e=[0,...e,1];D=e.map((x,i)=>x+e[e.length-1-i]);
  n=next;long=longNext;
}
const n1=n+rev(n),a=row(n1);
assert.equal(String(n1).length,String(n).length+1);
assert.equal(a.q[0],4);assert.equal(a.q[a.m],14);
assert.deepEqual(a.pairs.slice(137),wantNext);
assert.deepEqual([a.c[132],a.c[a.q.length-132]],[1,0]);
assert.ok(wantNext.every(q=>q!==0&&q!==18));
assert.notEqual(String(n1),[...String(n1)].reverse().join(''));
console.log('PASS 21 shortened safe literal rows / 20 clocks; exact first contact and one forced G, no extreme guard rebirth');
