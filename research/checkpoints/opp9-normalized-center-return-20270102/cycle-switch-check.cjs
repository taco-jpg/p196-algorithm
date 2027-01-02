'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt([...String(n)].reverse().join(''));
function seed(L,M){const q=[10,17,18,...Array(L).fill(0),1,2,2,...Array(M).fill(9)],a=q.map(x=>Math.max(0,x-9)),b=q.map((x,i)=>x-a[i]);return BigInt(a.join('')+'8438'+b.reverse().join(''))}
function row(n){let d=[...String(n)].map(Number),W=d.length,p=d.slice(0,Math.floor(W/2)).map((x,i)=>x+d[W-1-i]);let start=0,len=0;
 for(let j=0;j<p.length;){if(p[j]!==9){j++;continue}let k=j;while(k<p.length&&p[k]===9)k++;if(k-j>len){start=j;len=k-j}j=k;}
 const x=start-1,y=start+len,l=+(p[x]>9),C=d.slice(y,W-y),X=(l?C.map(v=>9-v):C).join('');
 let c=[0],q=d.map((x,i)=>x+d[W-1-i]);for(const v of q)c.push(Math.floor((v+c.at(-1))/10));
 assert.equal(c[y],l);assert.equal(c[W-y],1-l);
 assert.equal((p[x]>9)!==(p[y]>9),true);
 return {W,head:p[0],x,y,g:len,l,X,tips:[p[x],p[y]]};
}
const expected=[[15,[4,16],0,0,0,0,0,'8438'],[6,[14,6],1,0,-1,1,1,'93213'],[13,[4,14],0,0,0,1,0,'75547'],[4,[14,4],1,0,-1,2,1,'949895'],[8,[6,10],0,1,1,2,0,'5115']];
const cal='GFFFGFGFFFGFGFGF';
let rows=0,steps=0;
for(const [L,M] of [[40,40],[53,47]]){
 let n=seed(L,M),b;
 for(let t=0;t<=16;t++){
  const a=row(n);rows++;assert.notEqual(n,rev(n));if(t===12)b=a;
  if(t>=12)assert.deepEqual([a.head,a.tips,a.x-b.x,a.y-b.y,a.g-b.g,a.W-b.W,a.l,a.X],expected[t-12]);
  assert.ok(a.g>=M-6);
  if(t<16){const next=n+rev(n);steps++;assert.equal(+(String(next).length>a.W),+(cal[t]==='G'));n=next;}
 }
}
console.log('PASS',rows,'safe literal rows',steps,'actual original steps through selected switch; no post-t16 literal trace');
