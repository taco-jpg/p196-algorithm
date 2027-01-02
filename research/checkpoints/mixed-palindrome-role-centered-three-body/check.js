'use strict';
const assert=require('node:assert/strict');
const macro=[0,0,1,0,1,0,1],mod=i=>((i%3)+3)%3;
function body(q,g){let L=[],H=[],l=0,h=0;
 for(let r=0;r<2;r++)for(let i=0;i<3;i++){L[i]=l;l=q[i]+l>=10?1:0}
 for(let r=0;r<2;r++)for(let i=2;i>=0;i--){H[i]=h;h=q[i]+h>=10?1:0}
 assert(q.some(x=>x!==9));for(let i=0;i<3;i++){assert.equal(L[mod(i+1)],(q[i]+L[i]>=10?1:0));assert.equal(H[mod(i-1)],(q[i]+H[i]>=10?1:0))}
 let lo=q.map((x,i)=>(x+L[i])%10),hi=q.map((x,i)=>(x+H[i])%10);
 return {L,H,lo,hi,next:q.map((_,i)=>lo[i]+hi[g?mod(i-1):i])}
}
function pal(q){let ans=[];for(let p=0;p<10;p++){let row=[],v=p;for(let a of q){v=a-v;row.push(v)}if(v===p&&row.every(x=>0<=x&&x<=9))ans.push(row)}assert.equal(ans.length,1);return ans[0]}
let q=[9,0,9],G=0,rows=[];
for(let t=0;t<56;t++){let g=macro[t%7],x=body(q,g),p=([0,3,5].includes(t%7)?pal(q):null);
 for(let L0 of [60,63]){let width=L0+G,i=width>>1,odd=width%2;
  for(let j=0;j<3;j++)assert.equal(q[j],q[mod(width-1-j)]);
  if(p){for(let j=0;j<3;j++)assert.equal(p[j],p[mod(width-2-j)]);if(odd)assert.equal(q[mod(i)],2*p[mod(i-1)])}
  let l=x.L[mod(i)],h=x.H[mod(i-1)],d=x.hi[mod(i-1)],local=odd?[q[mod(i)]]:[],norm=[];
  if(odd)assert.equal(local[0]%2,0);
  for(let a of local){let z=a+l;norm.push(z%10);l=z>=10?1:0}assert.equal(l,h);
  if(g)norm.push(d);
  let got=norm.map((a,j)=>a+norm.at(-1-j)),want=Array.from({length:norm.length},(_,j)=>x.next[mod(i+j)]);
  assert.deepEqual(got,want);
  for(let j=0;j<3;j++)assert.equal(x.next[j],x.next[mod(width+g-1-j)]);
 }
 rows.push({t,g,q,p,L:x.L,H:x.H,lo:x.lo,hi:x.hi});q=x.next;G+=g
}
assert.deepEqual(q,[9,0,9]);assert.equal(G,24);assert.deepEqual(pal(q),[0,0,9]);
console.log(JSON.stringify({period:56,growth:G,roles:24,centerChecks:112,rows,scope:"exact centered conditional body; actual exterior not established"}));
