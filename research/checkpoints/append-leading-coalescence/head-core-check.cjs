'use strict';
const assert=require('node:assert/strict');
function step(a,u,H){
  const q=a+u+H,g=Number(q>=10);
  return {a:g?1:q,u:(a+u)%10,g};
}
const V=[];
for(let a=1;a<=9;a++)for(let u=0;u<=9;u++)for(let H=0;H<=1;H++)
  V.push({a,u,H,s:step(a,u,H)});
const expected=[
 ["8,0,1","8,9,0","8,9,1","9,0,0","9,9,0","9,9,1"],
 ["5,3,1","6,3,0"],
 ["2,6,1","3,6,0"]];
let edgesCount=[];
for(const [ix,c] of [0,3,6].entries()){
 const E=V.map(()=>[]);
 for(let i=0;i<V.length;i++){
  const o=V[i],s=o.s;
  for(let H1=0;H1<2;H1++){
   const x=step(s.a,s.u,H1);
   for(let H2=0;H2<2;H2++){
    const y=step(x.a,x.u,H2);
    for(let j=0;j<V.length;j++){
     const v=V[j],h=v.a+v.u-o.a;
     if(((h%9)+9)%9!==c||v.s.a!==y.a||v.s.u!==y.u||
       x.g+y.g!==1+v.s.g-s.g)continue;
     E[i].push({j,H1,H2});
    }
   }
  }
 }
 let live=new Set(V.map((_,i)=>i));
 for(;;){
  const next=new Set([...live].filter(i=>E[i].some(e=>live.has(e.j))));
  if(next.size===live.size)break;
  live=next;
 }
 for(;;){
  const indeg=new Set();
  for(const i of live)for(const e of E[i])if(live.has(e.j))indeg.add(e.j);
  if(indeg.size===live.size)break;
  live=indeg;
 }
 assert.deepEqual([...live].map(i=>[V[i].a,V[i].u,V[i].H].join(',')).sort(),
                  expected[ix].sort());
 let count=0;
 for(const i of live)for(const e of E[i])if(live.has(e.j)){
  const o=V[i],v=V[e.j],x=step(o.s.a,o.s.u,e.H1),y=step(x.a,x.u,e.H2);
  assert.equal(v.a,o.a);assert.equal(v.u,o.u);
  if(o.u===9){assert.equal(o.s.g,1);assert.equal(x.g,0);assert.equal(y.g,1);}
  else {assert.equal(o.s.g,0);assert.equal(x.g,1);assert.equal(y.g,0);}
  count++;
 }
 edgesCount.push(count);
}
console.log('PASS: head states',V.length,'recurrent core sizes 6,2,2; arcs',edgesCount);
