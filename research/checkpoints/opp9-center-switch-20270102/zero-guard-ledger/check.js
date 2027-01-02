'use strict';
const assert=require('node:assert/strict');
const H=[15,2,1,18,11,1,12,8,18,10,13,14,1,16,7,8,2,4,9,10,9,1,8,1,12,9,17,15,10,14,1,8,17,16,4,1,9,9,9,7,18],T=[1,7,6,3,13,7,16,2,18,2,0,17,14,12,7,4],W='GFGFFGFGFFFGFGFFGFFGF';
const rev=n=>BigInt([...String(n)].reverse().join(''));
const want=[0,1,2,3,3,3,4,4,5,5,5,7,8,8,9,9,9];
for(const [L,M] of [[64,64],[80,71]]){
 let q=[...H,...Array(L).fill(0),...T,...Array(M).fill(9)],v=q.map(x=>Math.max(0,x-9)),u=q.map((x,i)=>x-v[i]),n=BigInt(v.join('')+'8438'+u.reverse().join(''));
 let j=H.length-1,a=H.length+L,G=0,E=0;
 for(let t=0;t<=16;t++){
  assert.notEqual(n,rev(n));
  let d=[...String(n)].map(Number),N=d.length,p=d.map((x,i)=>x+d[N-1-i]),l=[0];for(let x of p)l.push(Math.floor((x+l.at(-1))/10));
  let h=i=>l[N-i];
  assert.ok(a<Math.floor(N/2));assert.ok(p[j]>0&&p[a]>0&&p.slice(j+1,a).every(x=>!x));
  assert.equal(a-j-1+G+E,L);assert.equal(G+E,want[t]);
  if(t===16){assert.equal(G,6);assert.equal(E,3);assert.equal(p[0],8);break;}
  const next=n+rev(n),g=W[t]==='G';assert.equal(String(next).length-N,+g);
  if(g){j++;G++;}else{let c=l[j+1],b=h(a);j+=c;a-=b;E+=c+b;}
  n=next;
 }
}
console.log('PASS 34 previous safe rows; 32 previous literal transitions; exact 9-cell depletion at t16 (6 G,3 flat-edge carries), no new chronology');
